import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R1_H2_R3
import Mathlib

-- Step Erdos396.erdos_396.R3.H2.R1.H2.R3.H3.R1.H2.R3.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R1.H2.R3.H3.R1.H2.R3
-- Credit: @khaledyusuf44

namespace OMAH1b

lemma sum_val (p : ℕ) [Fact p.Prime] (m : ℕ) :
    ∑ j ∈ Finset.range m, padicValNat p (j + 1) = padicValNat p (m.factorial) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.factorial_succ,
      padicValNat.mul (Nat.succ_ne_zero m) (Nat.factorial_ne_zero m), add_comm]

lemma val_fact_le (p : ℕ) [Fact p.Prime] (m : ℕ) : padicValNat p m.factorial ≤ m := by
  have h := sub_one_mul_padicValNat_factorial (p := p) m
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have h1 : (p - 1) * padicValNat p m.factorial ≤ m := by
    rw [h]
    exact Nat.sub_le _ _
  have h2 : 1 * padicValNat p m.factorial ≤ (p - 1) * padicValNat p m.factorial :=
    Nat.mul_le_mul_right _ (by omega)
  rw [one_mul] at h2
  exact le_trans h2 h1

lemma val_le (p k n i : ℕ) [Fact p.Prime] (hkn : k < n) (hik : i ≤ k)
    (hdvd : p ^ (k + 1) ∣ n + 1) : padicValNat p (n - i) ≤ padicValNat p (i + 1) := by
  have hp : p.Prime := Fact.out
  have hi : i + 1 = (n + 1) - (n - i) := by omega
  have hd : p ^ padicValNat p (n - i) ∣ n - i := pow_padicValNat_dvd
  by_cases he : padicValNat p (n - i) ≤ k + 1
  · have h1 : p ^ padicValNat p (n - i) ∣ n + 1 := (pow_dvd_pow p he).trans hdvd
    have h2 : p ^ padicValNat p (n - i) ∣ i + 1 := by
      rw [hi]
      exact Nat.dvd_sub h1 hd
    exact (padicValNat_dvd_iff_le (Nat.succ_ne_zero i)).mp h2
  · exfalso
    have h0 : p ^ (k + 1) ∣ n - i := (pow_dvd_pow p (by omega)).trans hd
    have h2 : p ^ (k + 1) ∣ i + 1 := by
      rw [hi]
      exact Nat.dvd_sub hdvd h0
    have h3 : p ^ (k + 1) ≤ i + 1 := Nat.le_of_dvd (Nat.succ_pos i) h2
    have h4 : k + 1 < p ^ (k + 1) := Nat.lt_pow_self hp.one_lt
    omega

end OMAH1b

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R1_H2_R3.H1 := by
  intro p k n hp hkn hdvd
  haveI : Fact p.Prime := ⟨hp⟩
  calc ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i)
      ≤ ∑ i ∈ Finset.range (k + 1), padicValNat p (i + 1) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [Finset.mem_range] at hi
        exact OMAH1b.val_le p k n i hkn (by omega) hdvd
    _ = padicValNat p (k + 1).factorial := OMAH1b.sum_val p (k + 1)
    _ ≤ k + 1 := OMAH1b.val_fact_le p (k + 1)
