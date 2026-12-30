import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.BruhatCellSections
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.BolIdentity.TorusCharacters

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.SortingReducibleStep
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals
open GeneralLinearForms.Proofs₂.BolIdentity (dd2 adjustedList_getD complexChar_ne_zero)

theorem gd0 (A B : List CharacterEntry) (u u' : CharacterEntry) : (A ++ u :: u' :: B).getD A.length 0 = u := by
  rw [List.getD_append_right _ _ _ _ le_rfl]; simp
theorem gd1 (A B : List CharacterEntry) (u u' : CharacterEntry) : (A ++ u :: u' :: B).getD (A.length + 1) 0 = u' := by
  rw [List.getD_append_right _ _ _ _ (by omega)]; simp
theorem gd2 (A B : List CharacterEntry) (u u' w w' : CharacterEntry) (i : ℕ) (h0 : i ≠ A.length) (h1 : i ≠ A.length + 1) :
    (A ++ u :: u' :: B).getD i 0 = (A ++ w :: w' :: B).getD i 0 := by
  by_cases h : i < A.length
  · rw [List.getD_append _ _ _ _ h, List.getD_append _ _ _ _ h]
  · rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega)]
    obtain ⟨j, hj⟩ : ∃ j, i - A.length = j + 2 := ⟨i - A.length - 2, by omega⟩
    rw [hj]; simp

theorem swapExponents_getD {n : ℕ} (p q : Fin n) (M : List CharacterEntry) (i : Fin n) : (swL n p q M).getD i 0 = M.getD (Equiv.swap p q i) 0 := by
  unfold swL
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

theorem exists_nat_exponent_sub_eq_and_re_pos (x x' : CharacterEntry) (h : IsLinkedBelow ℂ x x') : ∃ k : ℕ, 0 < k ∧ rB ℂ x' - rB ℂ x = k ∧ 0 < (rA ℂ x' - rA ℂ x).re := by
  unfold IsLinkedBelow iL at h
  rw [dd2, if_neg (by norm_num), inv_eq_zero, Complex.Gammaℂ_def] at h
  have h2 : ((2 : ℂ) * (2 * (Real.pi : ℂ)) ^ (-((x - x' + (0, 1)).2 + ((wt ℂ (x - x' + (0, 1)).1 : ℕ) : ℂ) / 2))) ≠ 0 := by
    refine mul_ne_zero two_ne_zero ?_
    rw [Ne, Complex.cpow_eq_zero_iff]
    intro hc
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    exact (mul_ne_zero two_ne_zero this) hc.1
  obtain ⟨m, hm⟩ := (Complex.Gamma_eq_zero_iff _).1 ((mul_eq_zero.1 h).resolve_left h2)
  have hw : wt ℂ (x - x' + (0, 1)).1 = (x.1 - x'.1).natAbs := by
    unfold wt; rw [dd2, if_neg (by norm_num)]; simp
  rw [hw] at hm
  simp only [Prod.snd_add, Prod.snd_sub] at hm
  set d := x.1 - x'.1 with hd
  have hdc : (x.1 : ℂ) - x'.1 = (d : ℂ) := by rw [hd]; push_cast; ring
  have ha : ((d.natAbs : ℕ) : ℂ) = ((|d| : ℤ) : ℂ) := by
    exact Nat.cast_natAbs d
  rcases le_total 0 d with h0 | h0
  · have e : ((d.natAbs : ℕ) : ℂ) = (d : ℂ) := by rw [ha, abs_of_nonneg h0]
    refine ⟨m + 1 + d.natAbs, by omega, ?_, ?_⟩
    · unfold rB; rw [dd2]; push_cast; rw [e]
      rw [e] at hm
      linear_combination -hm + (1 / 2 : ℂ) * hdc
    · have : rA ℂ x' - rA ℂ x = ((m + 1 : ℕ) : ℂ) := by
        unfold rA; rw [dd2]; push_cast
        rw [e] at hm
        linear_combination -hm - (1 / 2 : ℂ) * hdc
      rw [this, Complex.natCast_re]; positivity
  · have e : ((d.natAbs : ℕ) : ℂ) = -(d : ℂ) := by rw [ha, abs_of_nonpos h0]; push_cast; ring
    refine ⟨m + 1, by omega, ?_, ?_⟩
    · unfold rB; rw [dd2]; push_cast
      rw [e] at hm
      linear_combination -hm + (1 / 2 : ℂ) * hdc
    · have : rA ℂ x' - rA ℂ x = ((m + 1 + d.natAbs : ℕ) : ℂ) := by
        unfold rA; rw [dd2]; push_cast; rw [e]
        rw [e] at hm
        linear_combination -hm - (1 / 2 : ℂ) * hdc
      rw [this, Complex.natCast_re]; positivity

theorem num2 (u w : CharacterEntry) (k : ℕ) (hA : rA ℂ u = rA ℂ w) (hB : rB ℂ w - rB ℂ u = k) : u + (-(k : ℤ), (k : ℂ) / 2) = w := by
  unfold rA at hA; unfold rB at hB; rw [dd2] at hA hB
  push_cast at hA hB
  refine Prod.ext ?_ ?_
  · have : ((u.1 - k : ℤ) : ℂ) = (w.1 : ℂ) := by push_cast; linear_combination hA + hB
    have := Int.cast_injective this
    simp only [Prod.fst_add]; omega
  · simp only [Prod.snd_add]; linear_combination (1 / 2 : ℂ) * hA - (1 / 2 : ℂ) * hB

theorem num3 (u w : CharacterEntry) (k : ℕ) (hA : rA ℂ u = rA ℂ w) (hB : rB ℂ u - rB ℂ w = k) : u + ((k : ℤ), -(k : ℂ) / 2) = w := by
  unfold rA at hA; unfold rB at hB; rw [dd2] at hA hB
  push_cast at hA hB
  refine Prod.ext ?_ ?_
  · have : ((u.1 + k : ℤ) : ℂ) = (w.1 : ℂ) := by push_cast; linear_combination hA - hB
    have := Int.cast_injective this
    simp only [Prod.fst_add]; omega
  · simp only [Prod.snd_add]; linear_combination (1 / 2 : ℂ) * hA + (1 / 2 : ℂ) * hB

theorem num4 (x x' : CharacterEntry) (h : IsLinkedBelow ℂ x x') : iR ℂ (x' - x) = 0 := by
  unfold iR
  have : ((-(x' - x).1, 1 - (x' - x).2) : CharacterEntry) = x - x' + (0, 1) := by
    refine Prod.ext ?_ ?_ <;> simp <;> ring
  rw [this, show iL ℂ (x - x' + (0, 1)) = 0 from h, mul_zero]

end GeneralLinearForms.Proofs₂.SortingReducibleStep
