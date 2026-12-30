import Gln.AnabelianGeometry.Foundations.Algebra.PolynomialModel.LongWords

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open Polynomial HE KummerReductionSourceData

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem baseWittLevelRing_zero_eq_zero (X : Src K) (om : TeichmullerMapData X.k p) (c : BaseWittLevelRing X om 0) : c = 0 := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  rw [pow_zero, Ideal.span_singleton_one]
  trivial

theorem polynomial_level_zero_eq_zero (X : Src K) (om : TeichmullerMapData X.k p) (P : (BaseWittLevelRing X om 0)[X]) : P = 0 :=
  Polynomial.ext fun n => by rw [coeff_zero]; exact baseWittLevelRing_zero_eq_zero X om _

theorem reduction_mk_p_pow_eq_zero (X : Src K) (om : TeichmullerMapData X.k p) (κ : ℕ) :
    TruncatedWittModel.red (W0 X om) (p : W0 X om) κ
      (Ideal.Quotient.mk (Ideal.span {(p : W0 X om) ^ (κ + 1)}) ((p : W0 X om) ^ κ)) = 0 := by
  simp only [TruncatedWittModel.red, Ideal.Quotient.factor_mk]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)

theorem baseWitt_red_surjective (X : Src K) (om : TeichmullerMapData X.k p) (κ : ℕ) :
    Function.Surjective (TruncatedWittModel.red (W0 X om) (p : W0 X om) κ) := by
  intro b
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
  exact ⟨Ideal.Quotient.mk _ a, by simp only [TruncatedWittModel.red, Ideal.Quotient.factor_mk]⟩

theorem transition_smul (X : Src K) (om : TeichmullerMapData X.k p) :
    ∀ κ (c : BaseWittLevelRing X om (κ + 1)) (x : (TargetPolynomialModel X om).A (κ + 1)),
      (TargetPolynomialModel X om).ps κ (c • x) = TruncatedWittModel.red (W0 X om) (p : W0 X om) κ c • (TargetPolynomialModel X om).ps κ x := by
  intro κ c
  show ∀ x : (BaseWittLevelRing X om (κ + 1))[X], (contract (positiveFieldSize X) (c • x)).map (TruncatedWittModel.red (W0 X om) (p : W0 X om) κ) =
    TruncatedWittModel.red (W0 X om) (p : W0 X om) κ c • (contract (positiveFieldSize X) x).map (TruncatedWittModel.red (W0 X om) (p : W0 X om) κ)
  intro x
  rw [smul_eq_C_mul, smul_eq_C_mul, contract_C_mul _ (positiveFieldSize_ne_zero X), Polynomial.map_mul, map_C]

theorem polyModel_psi_mem_lattice (X : Src K) (hX : SrcAx p X) (om : TeichmullerMapData X.k p) :
    ∀ κ, ∀ x ∈ (TargetPolynomialModel X om).L (κ + 1), (TargetPolynomialModel X om).ps κ x ∈ (TargetPolynomialModel X om).L κ := by
  intro κ x hx
  have hq := two_le_baseField_card X hX
  rw [mem_lattice_iff_natDegree_le] at hx ⊢
  rw [Nat.add_sub_cancel] at hx
  show (Polynomial.map _ (contract (positiveFieldSize X) x)).natDegree ≤ _
  rw [qv_eq_qq X hX]
  refine le_trans (natDegree_map_le) (le_trans (natDegree_contract _ (by omega) _ _ hx) ?_)
  cases κ with
  | zero => simpa using Nat.div_le_self 3 (qq X)
  | succ m =>
    rw [pow_succ, ← mul_assoc, Nat.mul_div_cancel _ (by omega), Nat.add_sub_cancel]

end Hzk
end G
end PadicSections

namespace PadicSections
namespace G
namespace Hzk

open Polynomial HE KummerReductionSourceData

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem polyModel_psi_lattice_surjective (X : Src K) (hX : SrcAx p X) (om : TeichmullerMapData X.k p) :
    ∀ κ, ∀ y ∈ (TargetPolynomialModel X om).L κ, ∃ x ∈ (TargetPolynomialModel X om).L (κ + 1), (TargetPolynomialModel X om).ps κ x = y := by
  intro κ
  cases κ with
  | zero =>
    intro y _
    exact ⟨0, Submodule.zero_mem _, (polynomial_level_zero_eq_zero X om _).trans (polynomial_level_zero_eq_zero X om _).symm⟩
  | succ m =>
    show ∀ y : (BaseWittLevelRing X om (m + 1))[X], y ∈ (TargetPolynomialModel X om).L (m + 1) →
      ∃ x : (BaseWittLevelRing X om (m + 2))[X], x ∈ (TargetPolynomialModel X om).L (m + 2) ∧
        (contract (positiveFieldSize X) x).map (TruncatedWittModel.red (W0 X om) (p : W0 X om) (m + 1)) = y
    intro y hy
    have hq := two_le_baseField_card X hX
    have hy' := (mem_lattice_iff_natDegree_le X om (m + 1) y).mp hy
    rw [Nat.add_sub_cancel] at hy'
    have hred := baseWitt_red_surjective X om (m + 1)
    set s := Function.surjInv hred
    set D := 3 * qq X ^ m
    set x0 : (BaseWittLevelRing X om (m + 2))[X] := ∑ i ∈ Finset.range (D + 1), monomial i (s (y.coeff i))
    have hx0 : x0.natDegree ≤ D := by
      apply natDegree_sum_le_of_forall_le
      intro i hi
      exact le_trans (natDegree_monomial_le _) (by simpa [Nat.lt_succ_iff] using hi)
    refine ⟨expand _ (positiveFieldSize X) x0, (mem_lattice_iff_natDegree_le X om (m + 2) _).mpr ?_, ?_⟩
    · rw [show m + 2 - 1 = m + 1 by omega, natDegree_expand, qv_eq_qq X hX]
      calc x0.natDegree * qq X ≤ D * qq X := Nat.mul_le_mul_right _ hx0
        _ = 3 * qq X ^ (m + 1) := by rw [pow_succ]; ring
    · rw [contract_expand _ (positiveFieldSize_ne_zero X)]
      simp only [x0, Polynomial.map_sum, Polynomial.map_monomial]
      simp only [s, Function.surjInv_eq hred]
      exact (as_sum_range' y (D + 1) (by omega)).symm

end Hzk
end G
end PadicSections
