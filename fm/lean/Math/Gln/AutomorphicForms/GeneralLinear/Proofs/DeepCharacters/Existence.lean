import Gln.AutomorphicForms.GeneralLinear.Proofs.DeepCharacters.Coprimality

open Complex
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.DeepCharacterExistence

theorem isDeepCharacter_of_value_eq_exp {M j : ℕ} (hM : 2 ≤ M) (hj : 2 ≤ j)
    (hP : ((M ^ j : ℕ) : ZMod (M ^ (2 * j))) * ((M ^ j : ℕ) : ZMod (M ^ (2 * j))) = 0)
    (hQ : ((M ^ (2 * j - 1) : ℕ) : ZMod (M ^ (2 * j))) * ((M ^ (2 * j - 1) : ℕ) : ZMod (M ^ (2 * j))) = 0)
    (χ : DirichletCharacter ℂ (M ^ (2 * j))) (hev : χ (-1) = 1)
    (hg : χ ((E ((M ^ (2 * j - 1) : ℕ) : ZMod (M ^ (2 * j))) hQ 1 : (ZMod (M ^ (2 * j)))ˣ) : ZMod (M ^ (2 * j)))
      = exp (2 * Real.pi * I / M)) :
    GeneralLinearForms.DeepCharacters.Dch M j χ := by
  set w : ℂˣ := χ.toUnitHom (E ((M ^ j : ℕ) : ZMod (M ^ (2 * j))) hP 1) with hwdef
  have hval : ∀ y : ℤ, χ ((E ((M ^ j : ℕ) : ZMod (M ^ (2 * j))) hP y : (ZMod (M ^ (2 * j)))ˣ) : ZMod (M ^ (2 * j)))
      = (w : ℂ) ^ y := by
    intro y
    rw [E_zpow, ← MulChar.coe_toUnitHom, map_zpow, Units.val_zpow_eq_zpow_val]
  have hE1 : E ((M ^ j : ℕ) : ZMod (M ^ (2 * j))) hP ((M ^ j : ℕ) : ℤ) = 1 := by
    rw [E_eq_one, Int.cast_natCast]
    exact hP
  have hE1' : (E ((M ^ j : ℕ) : ZMod (M ^ (2 * j))) hP 1) ^ (M ^ j) = 1 := by
    have := E_zpow ((M ^ j : ℕ) : ZMod (M ^ (2 * j))) hP ((M ^ j : ℕ) : ℤ)
    rw [zpow_natCast, hE1] at this
    exact this.symm
  have hwr : w ∈ rootsOfUnity (M ^ j) ℂ := by
    rw [_root_.mem_rootsOfUnity, hwdef, ← map_pow, hE1', map_one]
  have : NeZero (M ^ j) := ⟨pow_ne_zero _ (by omega)⟩
  obtain ⟨i, -, hi⟩ := (Complex.mem_rootsOfUnity (M ^ j) w).mp hwr
  have hEE : E ((M ^ j : ℕ) : ZMod (M ^ (2 * j))) hP ((M ^ (j - 1) : ℕ) : ℤ)
      = E ((M ^ (2 * j - 1) : ℕ) : ZMod (M ^ (2 * j))) hQ 1 := by
    ext
    simp only [E_val]
    push_cast
    rw [← pow_add, show j + (j - 1) = 2 * j - 1 by omega]
    ring
  have h1 := hval ((M ^ (j - 1) : ℕ) : ℤ)
  rw [hEE, hg, ← hi, ← exp_int_mul, exp_eq_exp_iff_exists_int] at h1
  obtain ⟨n, hn⟩ := h1
  refine ⟨hev, i, coprime_of n hM hj hn, fun y => ?_⟩
  have := hval y
  rw [← hi, ← exp_int_mul] at this
  convert this using 2
  · rw [E_val]
    push_cast
    ring
  · push_cast
    ring

theorem main : GeneralLinearForms.DeepCharacters.HighlyRamifiedCharacterFamily := by
  intro M j hM hj
  have h2j : 2 * j = (2 * j - 1) + 1 := by omega
  have hN : M ^ (2 * j) = M ^ (2 * j - 1) * M := by rw [← pow_succ, ← h2j]
  have hqq : M ^ (2 * j) ∣ M ^ (2 * j - 1) * M ^ (2 * j - 1) := by
    rw [← pow_add]
    exact pow_dvd_pow M (by omega)
  have hPP : M ^ (2 * j) ∣ M ^ j * M ^ j := by
    rw [← pow_add]
    exact pow_dvd_pow M (by omega)
  have hqN : M ^ (2 * j - 1) ∣ M ^ (2 * j) := pow_dvd_pow M (by omega)
  have hq2 : 2 < M ^ (2 * j - 1) := by
    have h3 : 2 ≤ 2 * j - 1 := by omega
    calc 2 < 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (2 * j - 1) := Nat.pow_le_pow_right (by norm_num) h3
      _ ≤ M ^ (2 * j - 1) := Nat.pow_le_pow_left hM _
  have : NeZero (M ^ (2 * j)) := ⟨pow_ne_zero _ (by omega)⟩
  have : Fintype (DirichletCharacter ℂ (M ^ (2 * j))) := Fintype.ofFinite _
  have hQ := sq_zero hqq
  have hP := sq_zero hPP
  obtain ⟨χ₀, hχ₀1, hχ₀g⟩ := exists_even_dirichletCharacter_eq_exp hN hq2 (by omega) hQ
  refine ⟨Finset.univ.filter (fun χ : DirichletCharacter ℂ (M ^ (2 * j)) => ∀ v ∈ B hqN, χ v = χ₀ v),
    ⟨χ₀, by simp⟩, ?_, ?_⟩
  · intro χ hχ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hχ
    apply isDeepCharacter_of_value_eq_exp hM hj hP hQ χ
    · have := hχ (-1) (neg_one_mem_B hqN)
      rw [Units.val_neg, Units.val_one] at this
      rw [this, hχ₀1]
    · rw [hχ (E _ hQ 1) (E_mem_B hqN hQ 1), hχ₀g]
  · intro x hx1 hx2
    apply sum_zero
    intro u hu hux
    rcases mem_B hqN u hu x hux with h | h
    · exact hx1 (by exact_mod_cast h)
    · exact hx2 (by exact_mod_cast h)

end GeneralLinearForms.Proofs₂.DeepCharacterExistence
