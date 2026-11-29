import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R2_H3_R1
import Mathlib

-- Step Erdos101.erdos_101.R2.H1.R2.H2.R2.H2.R2.H3.R1.H2: hypothesis H2 of reduction Erdos101.erdos_101.R2.H1.R2.H2.R2.H2.R2.H3.R1
-- Credit: @khaledyusuf44

namespace OMAH2

open EuclideanGeometry
open scoped Classical

/-- Minimum-degree core: delete points of degree below `d` together with their lines. -/
lemma core {α β : Type*} (inc : α → β → Prop) (d : ℝ) (hd : 0 ≤ d) :
    ∀ (k : ℕ) (U : Finset α) (A : Finset β), U.card = k →
      ∃ U' : Finset α, U' ⊆ U ∧ ∃ A2 : Finset β, A2 ⊆ A ∧
        (∀ L ∈ A2, ∀ p ∈ U, inc p L → p ∈ U') ∧
        (∀ p ∈ U', d ≤ ((A2.filter (fun L => inc p L)).card : ℝ)) ∧
        (A.card : ℝ) - d * U.card ≤ A2.card := by
  intro k
  induction k with
  | zero =>
    intro U A hU
    have hU0 : U = ∅ := Finset.card_eq_zero.mp hU
    subst hU0
    refine ⟨∅, Finset.Subset.refl _, A, Finset.Subset.refl _, ?_, ?_, ?_⟩
    · intro L _ p hp
      simp at hp
    · intro p hp
      simp at hp
    · simp
  | succ k ih =>
    intro U A hU
    by_cases hall : ∀ p ∈ U, d ≤ ((A.filter (fun L => inc p L)).card : ℝ)
    · refine ⟨U, Finset.Subset.refl _, A, Finset.Subset.refl _, ?_, hall, ?_⟩
      · intro L _ p hp _
        exact hp
      · have : 0 ≤ d * (U.card : ℝ) := mul_nonneg hd (Nat.cast_nonneg _)
        linarith
    · push Not at hall
      obtain ⟨p, hpU, hpd⟩ := hall
      have hcard : (U.erase p).card = k := by
        rw [Finset.card_erase_of_mem hpU, hU]
        rfl
      obtain ⟨U', hU', A2, hA2, hclosed, hdeg, hcnt⟩ :=
        ih (U.erase p) (A.filter (fun L => ¬ inc p L)) hcard
      refine ⟨U', hU'.trans (Finset.erase_subset _ _), A2,
        hA2.trans (Finset.filter_subset _ _), ?_, hdeg, ?_⟩
      · intro L hL q hq hqL
        have hLn : ¬ inc p L := (Finset.mem_filter.mp (hA2 hL)).2
        have hqp : q ≠ p := by
          rintro rfl
          exact hLn hqL
        exact hclosed L hL q (Finset.mem_erase.mpr ⟨hqp, hq⟩) hqL
      · have hsplit : (A.filter (fun L => inc p L)).card +
            (A.filter (fun L => ¬ inc p L)).card = A.card :=
          Finset.card_filter_add_card_filter_not (s := A) (fun L => inc p L)
        have hsplitR : ((A.filter (fun L => inc p L)).card : ℝ) +
            ((A.filter (fun L => ¬ inc p L)).card : ℝ) = (A.card : ℝ) := by
          exact_mod_cast hsplit
        have hUk : (U.card : ℝ) = ((U.erase p).card : ℝ) + 1 := by
          rw [hcard, hU]
          push_cast
          ring
        rw [hUk]
        nlinarith [hcnt, hsplitR, hpd]

/-- Restricting a part to a subset that keeps every incident point keeps the filter size. -/
lemma filter_card_one {α : Type*} (W W' : Finset α) (P : α → Prop)
    (hsub : W' ⊆ W) (h1 : (W.filter P).card = 1) (h : ∀ x ∈ W, P x → x ∈ W') :
    (W'.filter P).card = 1 := by
  have heq : W'.filter P = W.filter P := by
    ext x
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hx, hP⟩
      exact ⟨hsub hx, hP⟩
    · rintro ⟨hx, hP⟩
      exact ⟨h x hx hP, hP⟩
  rw [heq, h1]

/-- Two distinct points of a spanned line span the same line. -/
lemma line_eq (p q x y : ℝ²) (hxy : x ≠ y)
    (hx : x ∈ affineSpan ℝ ({p, q} : Set ℝ²)) (hy : y ∈ affineSpan ℝ ({p, q} : Set ℝ²)) :
    affineSpan ℝ ({p, q} : Set ℝ²) = affineSpan ℝ ({x, y} : Set ℝ²) := by
  apply le_antisymm
  · obtain ⟨a, rfl⟩ := (mem_affineSpan_pair_iff_exists_lineMap_eq).1 hx
    obtain ⟨b, rfl⟩ := (mem_affineSpan_pair_iff_exists_lineMap_eq).1 hy
    have hab : a ≠ b := by
      rintro rfl
      exact hxy rfl
    have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
    apply affineSpan_pair_le_of_mem_of_mem
    · rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
      refine ⟨-a / (b - a), ?_⟩
      simp only [AffineMap.lineMap_apply_module]
      match_scalars <;> field_simp <;> ring
    · rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
      refine ⟨(1 - a) / (b - a), ?_⟩
      simp only [AffineMap.lineMap_apply_module]
      match_scalars <;> field_simp <;> ring
  · exact affineSpan_pair_le_of_mem_of_mem hx hy

/-- A family of lines each meeting two disjoint parts in one point is at most a product. -/
lemma card_le_mul (S : Set ℝ²) (X Y : Finset ℝ²) (hXY : Disjoint X Y)
    (A : Finset (AffineSubspace ℝ ℝ²))
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 S ∧
      (X.filter (fun p => p ∈ L)).card = 1 ∧ (Y.filter (fun p => p ∈ L)).card = 1) :
    A.card ≤ X.card * Y.card := by
  have hsub : A ⊆ (X ×ˢ Y).image (fun e : ℝ² × ℝ² => affineSpan ℝ ({e.1, e.2} : Set ℝ²)) := by
    intro L hL
    obtain ⟨hline, hX1, hY1⟩ := hA L hL
    obtain ⟨⟨p, hp, q, hq, hpq, rfl⟩, -⟩ := hline
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hX1]; exact Nat.one_pos)
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (by rw [hY1]; exact Nat.one_pos)
    rw [Finset.mem_filter] at hx hy
    have hxy : x ≠ y := by
      rintro rfl
      exact Finset.disjoint_left.mp hXY hx.1 hy.1
    rw [Finset.mem_image]
    exact ⟨(x, y), Finset.mem_product.mpr ⟨hx.1, hy.1⟩, (line_eq p q x y hxy hx.2 hy.2).symm⟩
  calc A.card ≤ ((X ×ˢ Y).image
        (fun e : ℝ² × ℝ² => affineSpan ℝ ({e.1, e.2} : Set ℝ²))).card := Finset.card_le_card hsub
    _ ≤ (X ×ˢ Y).card := Finset.card_image_le
    _ = X.card * Y.card := Finset.card_product X Y

/-- Size of a part from the product bound. -/
lemma part_large (ρ N a x y : ℝ) (hN : 0 < N) (ha : ρ / 6 * N ^ 2 ≤ a) (hxy : a ≤ x * y)
    (hx : 0 ≤ x) (hy : y ≤ N) : ρ / 6 * N ≤ x := by
  have h1 : x * y ≤ x * N := mul_le_mul_of_nonneg_left hy hx
  have h2 : (ρ / 6 * N) * N ≤ x * N := by nlinarith
  exact le_of_mul_le_mul_right h2 hN

/-- The order type of a line with respect to its points in three parts. -/
def OT (W0 W1 W2 : Finset ℝ²) (s : Fin 3) (L : AffineSubspace ℝ ℝ²) : Prop :=
  ∀ x ∈ W0, ∀ y ∈ W1, ∀ z ∈ W2, x ∈ L → y ∈ L → z ∈ L → ∀ t : ℝ, z = (1 - t) • x + t • y →
    (s = 0 ∧ t < 0) ∨ (s = 1 ∧ 0 < t ∧ t < 1) ∨ (s = 2 ∧ 1 < t)

lemma exists_OT (W0 W1 W2 : Finset ℝ²) (h01 : Disjoint W0 W1) (h02 : Disjoint W0 W2)
    (h12 : Disjoint W1 W2) (L : AffineSubspace ℝ ℝ²)
    (h0 : (W0.filter (fun p => p ∈ L)).card = 1)
    (h1 : (W1.filter (fun p => p ∈ L)).card = 1)
    (h2 : (W2.filter (fun p => p ∈ L)).card = 1) :
    ∃ s : Fin 3, OT W0 W1 W2 s L := by
  obtain ⟨x0, hx0⟩ := Finset.card_eq_one.mp h0
  obtain ⟨y0, hy0⟩ := Finset.card_eq_one.mp h1
  obtain ⟨z0, hz0⟩ := Finset.card_eq_one.mp h2
  have hx0m : x0 ∈ W0 ∧ x0 ∈ L := by
    have : x0 ∈ W0.filter (fun p => p ∈ L) := by rw [hx0]; exact Finset.mem_singleton_self _
    exact Finset.mem_filter.mp this
  have hy0m : y0 ∈ W1 ∧ y0 ∈ L := by
    have : y0 ∈ W1.filter (fun p => p ∈ L) := by rw [hy0]; exact Finset.mem_singleton_self _
    exact Finset.mem_filter.mp this
  have hz0m : z0 ∈ W2 ∧ z0 ∈ L := by
    have : z0 ∈ W2.filter (fun p => p ∈ L) := by rw [hz0]; exact Finset.mem_singleton_self _
    exact Finset.mem_filter.mp this
  have hxy : x0 ≠ y0 := by
    rintro rfl
    exact Finset.disjoint_left.mp h01 hx0m.1 hy0m.1
  have hxz : z0 ≠ x0 := by
    rintro rfl
    exact Finset.disjoint_left.mp h02 hx0m.1 hz0m.1
  have hyz : z0 ≠ y0 := by
    rintro rfl
    exact Finset.disjoint_left.mp h12 hy0m.1 hz0m.1
  have key : ∀ x ∈ W0, ∀ y ∈ W1, ∀ z ∈ W2, x ∈ L → y ∈ L → z ∈ L →
      x = x0 ∧ y = y0 ∧ z = z0 := by
    intro x hx y hy z hz hxL hyL hzL
    refine ⟨?_, ?_, ?_⟩
    · have : x ∈ W0.filter (fun p => p ∈ L) := Finset.mem_filter.mpr ⟨hx, hxL⟩
      rw [hx0] at this
      exact Finset.mem_singleton.mp this
    · have : y ∈ W1.filter (fun p => p ∈ L) := Finset.mem_filter.mpr ⟨hy, hyL⟩
      rw [hy0] at this
      exact Finset.mem_singleton.mp this
    · have : z ∈ W2.filter (fun p => p ∈ L) := Finset.mem_filter.mpr ⟨hz, hzL⟩
      rw [hz0] at this
      exact Finset.mem_singleton.mp this
  by_cases hex : ∃ t0 : ℝ, z0 = (1 - t0) • x0 + t0 • y0
  · obtain ⟨t0, ht0⟩ := hex
    have ht00 : t0 ≠ 0 := by
      rintro rfl
      apply hxz
      rw [ht0]
      simp
    have ht01 : t0 ≠ 1 := by
      rintro rfl
      apply hyz
      rw [ht0]
      simp
    have huniq : ∀ t : ℝ, z0 = (1 - t) • x0 + t • y0 → t = t0 := by
      intro t ht
      have hsm : (t - t0) • (y0 - x0) = 0 := by
        have e : (1 - t) • x0 + t • y0 = (1 - t0) • x0 + t0 • y0 := ht.symm.trans ht0
        have e2 : (t - t0) • (y0 - x0) =
            ((1 - t) • x0 + t • y0) - ((1 - t0) • x0 + t0 • y0) := by
          module
        rw [e2, e, sub_self]
      rcases smul_eq_zero.mp hsm with h | h
      · exact sub_eq_zero.mp h
      · exact absurd (sub_eq_zero.mp h).symm hxy
    rcases lt_trichotomy t0 0 with hlt | heq | hgt
    · refine ⟨0, ?_⟩
      intro x hx y hy z hz hxL hyL hzL t ht
      obtain ⟨rfl, rfl, rfl⟩ := key x hx y hy z hz hxL hyL hzL
      rw [huniq t ht]
      exact Or.inl ⟨rfl, hlt⟩
    · exact absurd heq ht00
    · rcases lt_trichotomy t0 1 with hlt1 | heq1 | hgt1
      · refine ⟨1, ?_⟩
        intro x hx y hy z hz hxL hyL hzL t ht
        obtain ⟨rfl, rfl, rfl⟩ := key x hx y hy z hz hxL hyL hzL
        rw [huniq t ht]
        exact Or.inr (Or.inl ⟨rfl, hgt, hlt1⟩)
      · exact absurd heq1 ht01
      · refine ⟨2, ?_⟩
        intro x hx y hy z hz hxL hyL hzL t ht
        obtain ⟨rfl, rfl, rfl⟩ := key x hx y hy z hz hxL hyL hzL
        rw [huniq t ht]
        exact Or.inr (Or.inr ⟨rfl, hgt1⟩)
  · refine ⟨0, ?_⟩
    intro x hx y hy z hz hxL hyL hzL t ht
    obtain ⟨rfl, rfl, rfl⟩ := key x hx y hy z hz hxL hyL hzL
    exact absurd ⟨t, ht⟩ hex

/-- Pigeonhole over the three order types. -/
lemma pigeon {β : Type*} (A : Finset β) (P : Fin 3 → β → Prop)
    (h : ∀ L ∈ A, ∃ s, P s L) :
    ∃ s : Fin 3, (A.card : ℝ) ≤ 3 * ((A.filter (fun L => P s L)).card : ℝ) := by
  by_contra hcon
  push Not at hcon
  have hsub : A ⊆ A.filter (fun L => P 0 L) ∪ A.filter (fun L => P 1 L) ∪
      A.filter (fun L => P 2 L) := by
    intro L hL
    obtain ⟨s, hs⟩ := h L hL
    simp only [Finset.mem_union, Finset.mem_filter]
    fin_cases s
    · exact Or.inl (Or.inl ⟨hL, hs⟩)
    · exact Or.inl (Or.inr ⟨hL, hs⟩)
    · exact Or.inr ⟨hL, hs⟩
  have hc : A.card ≤ (A.filter (fun L => P 0 L)).card + (A.filter (fun L => P 1 L)).card +
      (A.filter (fun L => P 2 L)).card :=
    (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hcR : (A.card : ℝ) ≤ ((A.filter (fun L => P 0 L)).card : ℝ) +
      ((A.filter (fun L => P 1 L)).card : ℝ) + ((A.filter (fun L => P 2 L)).card : ℝ) := by
    exact_mod_cast hc
  have h0 := hcon 0
  have h1 := hcon 1
  have h2 := hcon 2
  linarith

end OMAH2

open EuclideanGeometry in
open scoped Classical in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R2_H3_R1.H2 := by
  intro ρ hρ S hS _ W0 W1 W2 W3 hW0 hW1 hW2 hW3 h01 h02 h03 h12 h13 h23 A' hA' hlines
  have hN : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS
  -- order types
  obtain ⟨s, hs⟩ := OMAH2.pigeon A' (OMAH2.OT W0 W1 W2) (fun L hL =>
    OMAH2.exists_OT W0 W1 W2 h01 h02 h12 L (hlines L hL).2.1 (hlines L hL).2.2.1
      (hlines L hL).2.2.2.1)
  -- core
  have hd : (0 : ℝ) ≤ ρ / 6 * (S.card : ℝ) := by positivity
  obtain ⟨U', hU', A2, hA2, hclosed, hdeg, hcnt⟩ :=
    OMAH2.core (fun (p : ℝ²) (L : AffineSubspace ℝ ℝ²) => p ∈ L) (ρ / 6 * (S.card : ℝ)) hd
      (W0 ∪ W1 ∪ W2 ∪ W3).card (W0 ∪ W1 ∪ W2 ∪ W3) (A'.filter (fun L => OMAH2.OT W0 W1 W2 s L)) rfl
  have hA2A' : A2 ⊆ A' := hA2.trans (Finset.filter_subset _ _)
  have hUS : W0 ∪ W1 ∪ W2 ∪ W3 ⊆ S :=
    Finset.union_subset (Finset.union_subset (Finset.union_subset hW0 hW1) hW2) hW3
  have hUcard : ((W0 ∪ W1 ∪ W2 ∪ W3).card : ℝ) ≤ (S.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hUS
  have hA2big : ρ / 6 * (S.card : ℝ) ^ 2 ≤ (A2.card : ℝ) := by
    have hmul : ρ / 6 * (S.card : ℝ) * ((W0 ∪ W1 ∪ W2 ∪ W3).card : ℝ) ≤
        ρ / 6 * (S.card : ℝ) * (S.card : ℝ) := mul_le_mul_of_nonneg_left hUcard hd
    nlinarith
  have m0 : W0 ⊆ W0 ∪ W1 ∪ W2 ∪ W3 := fun x hx => by simp [hx]
  have m1 : W1 ⊆ W0 ∪ W1 ∪ W2 ∪ W3 := fun x hx => by simp [hx]
  have m2 : W2 ⊆ W0 ∪ W1 ∪ W2 ∪ W3 := fun x hx => by simp [hx]
  have m3 : W3 ⊆ W0 ∪ W1 ∪ W2 ∪ W3 := fun x hx => by simp [hx]
  have s0 : W0 ∩ U' ⊆ W0 := Finset.inter_subset_left
  have s1 : W1 ∩ U' ⊆ W1 := Finset.inter_subset_left
  have s2 : W2 ∩ U' ⊆ W2 := Finset.inter_subset_left
  have s3 : W3 ∩ U' ⊆ W3 := Finset.inter_subset_left
  have c0 : ∀ L ∈ A2, ((W0 ∩ U').filter (fun p => p ∈ L)).card = 1 := fun L hL =>
    OMAH2.filter_card_one W0 (W0 ∩ U') (fun p => p ∈ L) s0 (hlines L (hA2A' hL)).2.1
      (fun x hx hxL => Finset.mem_inter.mpr ⟨hx, hclosed L hL x (m0 hx) hxL⟩)
  have c1 : ∀ L ∈ A2, ((W1 ∩ U').filter (fun p => p ∈ L)).card = 1 := fun L hL =>
    OMAH2.filter_card_one W1 (W1 ∩ U') (fun p => p ∈ L) s1 (hlines L (hA2A' hL)).2.2.1
      (fun x hx hxL => Finset.mem_inter.mpr ⟨hx, hclosed L hL x (m1 hx) hxL⟩)
  have c2 : ∀ L ∈ A2, ((W2 ∩ U').filter (fun p => p ∈ L)).card = 1 := fun L hL =>
    OMAH2.filter_card_one W2 (W2 ∩ U') (fun p => p ∈ L) s2 (hlines L (hA2A' hL)).2.2.2.1
      (fun x hx hxL => Finset.mem_inter.mpr ⟨hx, hclosed L hL x (m2 hx) hxL⟩)
  have c3 : ∀ L ∈ A2, ((W3 ∩ U').filter (fun p => p ∈ L)).card = 1 := fun L hL =>
    OMAH2.filter_card_one W3 (W3 ∩ U') (fun p => p ∈ L) s3 (hlines L (hA2A' hL)).2.2.2.2
      (fun x hx hxL => Finset.mem_inter.mpr ⟨hx, hclosed L hL x (m3 hx) hxL⟩)
  have hl : ∀ L ∈ A2, L ∈ linesWithPointsFor 4 (S : Set ℝ²) := fun L hL =>
    (hlines L (hA2A' hL)).1
  -- product bounds
  have p01 : (A2.card : ℝ) ≤ ((W0 ∩ U').card : ℝ) * ((W1 ∩ U').card : ℝ) := by
    exact_mod_cast OMAH2.card_le_mul (S : Set ℝ²) (W0 ∩ U') (W1 ∩ U')
      (Finset.disjoint_of_subset_left s0 (Finset.disjoint_of_subset_right s1 h01)) A2
      (fun L hL => ⟨hl L hL, c0 L hL, c1 L hL⟩)
  have p10 : (A2.card : ℝ) ≤ ((W1 ∩ U').card : ℝ) * ((W0 ∩ U').card : ℝ) := by
    rw [mul_comm]
    exact p01
  have p20 : (A2.card : ℝ) ≤ ((W2 ∩ U').card : ℝ) * ((W0 ∩ U').card : ℝ) := by
    exact_mod_cast OMAH2.card_le_mul (S : Set ℝ²) (W2 ∩ U') (W0 ∩ U')
      (Finset.disjoint_of_subset_left s2 (Finset.disjoint_of_subset_right s0 h02.symm)) A2
      (fun L hL => ⟨hl L hL, c2 L hL, c0 L hL⟩)
  have p30 : (A2.card : ℝ) ≤ ((W3 ∩ U').card : ℝ) * ((W0 ∩ U').card : ℝ) := by
    exact_mod_cast OMAH2.card_le_mul (S : Set ℝ²) (W3 ∩ U') (W0 ∩ U')
      (Finset.disjoint_of_subset_left s3 (Finset.disjoint_of_subset_right s0 h03.symm)) A2
      (fun L hL => ⟨hl L hL, c3 L hL, c0 L hL⟩)
  have b0 : ((W0 ∩ U').card : ℝ) ≤ (S.card : ℝ) := by
    exact_mod_cast Finset.card_le_card (s0.trans hW0)
  have b1 : ((W1 ∩ U').card : ℝ) ≤ (S.card : ℝ) := by
    exact_mod_cast Finset.card_le_card (s1.trans hW1)
  refine ⟨W0 ∩ U', W1 ∩ U', W2 ∩ U', W3 ∩ U', s0, s1, s2, s3, ?_, ?_, ?_, ?_, A2, hA2A',
    hA2big, ?_, ?_, s, ?_⟩
  · exact OMAH2.part_large ρ _ _ _ _ hN hA2big p01 (Nat.cast_nonneg _) b1
  · exact OMAH2.part_large ρ _ _ _ _ hN hA2big p10 (Nat.cast_nonneg _) b0
  · exact OMAH2.part_large ρ _ _ _ _ hN hA2big p20 (Nat.cast_nonneg _) b0
  · exact OMAH2.part_large ρ _ _ _ _ hN hA2big p30 (Nat.cast_nonneg _) b0
  · intro L hL
    exact ⟨hl L hL, c0 L hL, c1 L hL, c2 L hL, c3 L hL⟩
  · intro p hp
    apply hdeg p
    simp only [Finset.mem_union, Finset.mem_inter] at hp
    rcases hp with ((h | h) | h) | h <;> exact h.2
  · intro L hL x hx y hy z hz hxL hyL hzL t ht
    exact (Finset.mem_filter.mp (hA2 hL)).2 x (s0 hx) y (s1 hy) z (s2 hz) hxL hyL hzL t ht
