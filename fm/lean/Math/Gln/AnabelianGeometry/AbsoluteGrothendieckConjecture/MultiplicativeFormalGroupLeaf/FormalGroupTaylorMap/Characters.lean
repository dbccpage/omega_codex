import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.FormalGroupTaylorMap.Part01
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.BinomialSeries.Properties

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.De

noncomputable section

open MvPowerSeries

section Ring

variable (R : Type*) [CommRing R]

theorem coeffInSecondVar_eq (n : ℕ) (F : MvPowerSeries (Option (Fin 1)) R) :
    coeffInSecondVar R n F = PowerSeries.coeff n (optionEquivLeft (Fin 1) R F) := by
  rw [coeffInSecondVar, coeff_renameUnitToFinOne]
  rfl

theorem coeffInSecondVar_add (n : ℕ) (F H : MvPowerSeries (Option (Fin 1)) R) :
    coeffInSecondVar R n (F + H) = coeffInSecondVar R n F + coeffInSecondVar R n H := by
  rw [coeffInSecondVar_eq, coeffInSecondVar_eq, coeffInSecondVar_eq, map_add, map_add]

theorem coeffInSecondVar_C_mul (n : ℕ) (c : R) (F : MvPowerSeries (Option (Fin 1)) R) :
    coeffInSecondVar R n (C c * F) = C c * coeffInSecondVar R n F := by
  rw [coeffInSecondVar_eq, coeffInSecondVar_eq, map_mul, optionEquivLeft_C, PowerSeries.coeff_C_mul]

theorem coeffInSecondVar_Y_succ (m : ℕ) (F : MvPowerSeries (Option (Fin 1)) R) :
    coeffInSecondVar R (m + 1) (X none * F) = coeffInSecondVar R m F := by
  rw [coeffInSecondVar_eq, coeffInSecondVar_eq, map_mul, optionEquivLeft_X_none, PowerSeries.coeff_succ_X_mul]

theorem coeffInSecondVar_Y_zero (F : MvPowerSeries (Option (Fin 1)) R) :
    coeffInSecondVar R 0 (X none * F) = 0 := by
  rw [coeffInSecondVar_eq, map_mul, optionEquivLeft_X_none, PowerSeries.coeff_zero_X_mul]

theorem coeffInSecondVar_pderiv_none (m : ℕ) (F : MvPowerSeries (Option (Fin 1)) R) :
    coeffInSecondVar R m (pderiv (R := R) none F) = C ((m + 1 : ℕ) : R) * coeffInSecondVar R (m + 1) F := by
  ext K
  obtain ⟨k, rfl⟩ : ∃ k, K = Finsupp.single 0 k := ⟨K 0, finOne_eq_single_apply_zero K⟩
  rw [coeffInSecondVar_coeff, coeff_pderiv, coeff_C_mul, coeffInSecondVar_coeff]
  have e : (Finsupp.single (0 : Fin 1) k).optionElim m + Finsupp.single none 1 =
      (Finsupp.single (0 : Fin 1) k).optionElim (m + 1) := by
    ext i
    rcases i with _ | i
    · simp
    · rw [Subsingleton.elim i 0]
      simp
  rw [e, Finsupp.optionElim_apply_none]
  push_cast
  ring

theorem coeffInSecondVar_one_add_X_mul_pderiv (m : ℕ) (F : MvPowerSeries (Option (Fin 1)) R) :
    coeffInSecondVar R m ((1 + X none) * pderiv (R := R) none F) =
      C ((m + 1 : ℕ) : R) * coeffInSecondVar R (m + 1) F + C (m : R) * coeffInSecondVar R m F := by
  rw [add_mul, one_mul, coeffInSecondVar_add, coeffInSecondVar_pderiv_none]
  congr 1
  cases m with
  | zero => rw [coeffInSecondVar_Y_zero]; simp
  | succ m => rw [coeffInSecondVar_Y_succ, coeffInSecondVar_pderiv_none]

theorem mulTaylorMap_map {A B : Type*} [CommRing A] [CommRing B] (h : A →+* B)
    (f : MvPowerSeries (Fin 1) A) :
    map (map h) (mulTaylorMap A f) = mulTaylorMap B (map h f) := by
  ext J K
  obtain ⟨n, rfl⟩ : ∃ n, J = Finsupp.single 0 n := ⟨J 0, finOne_eq_single_apply_zero J⟩
  rw [coeff_map, coeff_map, coeff_coeff, coeff_coeff]
  have hm : (mulGroupLawSeries A).map h = mulGroupLawSeries B := by
    simp [mulGroupLawSeries, map_X]
  have key := map_subst (hasSubst_mulGroupLawSeries A) (h := h) f
  simp only [hm] at key
  rw [← key, coeff_map]

end Ring

section Field

variable {K : Type*} [Field K] [CharZero K]

theorem mulTaylorMap_character (c : K) (g : MvPowerSeries (Fin 1) K)
    (hg : (1 + X 0) * pderiv (R := K) 0 g = C c * g) (cs : ℕ → K) (hc0 : cs 0 = 1)
    (hcs : ∀ n : ℕ, ((n + 1 : ℕ) : K) * cs (n + 1) = (c - n) * cs n) (n : ℕ) :
    coeff (Finsupp.single 0 n) (mulTaylorMap K g) = C (cs n) * g := by
  have hY := one_add_X_mul_pderiv_chain_rule K none (mulGroupLawSeries_none K) g
  rw [hg, map_mul, mulGroupLawSubst_C] at hY
  have hrec : ∀ m : ℕ, C ((m + 1 : ℕ) : K) * coeffInSecondVar K (m + 1) (mulGroupLawSubst K g) =
      C (c - m) * coeffInSecondVar K m (mulGroupLawSubst K g) := by
    intro m
    have := congrArg (coeffInSecondVar K m) hY
    rw [coeffInSecondVar_one_add_X_mul_pderiv, coeffInSecondVar_C_mul] at this
    rw [map_sub, sub_mul, ← this, map_natCast]
    ring
  induction n with
  | zero =>
    rw [← coeffInSecondVar_taylor, hc0, map_one, one_mul, coeffInSecondVar_taylor, Finsupp.single_zero,
      coeff_zero_eq_constantCoeff_apply, constantCoeff_mulTaylorMap]
  | succ n ih =>
    rw [← coeffInSecondVar_taylor] at ih ⊢
    have hn : ((n + 1 : ℕ) : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have h2 := hrec n
    rw [ih, ← mul_assoc, ← map_mul, ← hcs n, map_mul, mul_assoc] at h2
    have h3 := congrArg (fun z => C (((n + 1 : ℕ) : K)⁻¹) * z) h2
    simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ hn, map_one, one_mul] at h3
    exact h3

end Field

end

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.De
