import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R1_H2_R3
import Mathlib

-- Step Erdos396.erdos_396.R3.H2.R2.H2.R2.H3.R1.H2.R3.H2: hypothesis H2 of reduction Erdos396.erdos_396.R3.H2.R2.H2.R2.H3.R1.H2.R3
-- Credit: @khaledyusuf44

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R1_H2_R3.H2 := by
  intro p a n hp hn hdvd
  have hcard : a = (Finset.Icc 1 a).card := by simp
  rw [hcard]
  apply Finset.card_le_card
  intro j hj
  rw [Finset.mem_Icc] at hj
  have hpj : p ^ j ∣ n + 1 := (pow_dvd_pow p hj.2).trans hdvd
  have hle : p ^ j ≤ n + 1 := Nat.le_of_dvd (Nat.succ_pos n) hpj
  have h2 : 2 ≤ p ^ j :=
    calc 2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj.1
  have hlog : j ≤ Nat.log p (2 * n) := Nat.le_log_of_pow_le hp.one_lt (by omega)
  have hmod : n % p ^ j = p ^ j - 1 := by
    obtain ⟨c, hc⟩ := hpj
    generalize p ^ j = q at hc h2 hle ⊢
    have hcpos : c ≠ 0 := by
      rintro rfl
      simp at hc
    obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    have hn' : n = (q - 1) + q * c' := by
      rw [Nat.mul_succ] at hc
      omega
    rw [hn', Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  rw [Finset.mem_filter, Finset.mem_Icc]
  refine ⟨⟨hj.1, hlog⟩, ?_⟩
  rw [hmod]
  omega
