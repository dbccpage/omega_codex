import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FiniteFibres.PowerEigenvalueRatio

noncomputable section

namespace PadicSections
namespace G

theorem mem_range_of_root_of_monic {E : Type} [Field E] (ι : AlgebraicClosure ℚ →+* AlgebraicClosure E)
    (z : AlgebraicClosure E) (Q : Polynomial (AlgebraicClosure ℚ)) (hQ : Q.Monic)
    (h : Q.eval₂ ι z = 0) : ∃ r, ι r = z := by
  letI : Algebra (AlgebraicClosure ℚ) (AlgebraicClosure E) := ι.toAlgebra
  have hz : IsIntegral (AlgebraicClosure ℚ) z := ⟨Q, hQ, h⟩
  obtain ⟨r, hr⟩ := minpoly.mem_range_of_degree_eq_one (AlgebraicClosure ℚ) z
    (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible hz))
  exact ⟨r, hr⟩

theorem mem_valuationSubring_of_monic_root (PP : ValuationSubring (AlgebraicClosure ℚ)) (r : AlgebraicClosure ℚ)
    (Q : Polynomial PP) (hQ : Q.Monic) (h : Q.eval₂ (algebraMap PP (AlgebraicClosure ℚ)) r = 0) :
    r ∈ PP := by
  have hv := Valuation.valuationSubring.integers PP.valuation
  let f : PP →+* PP.valuation.valuationSubring :=
    { toFun := fun y => ⟨y, PP.valuation_le_one y⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hi : IsIntegral PP.valuation.valuationSubring r := by
    refine ⟨Q.map f, hQ.map f, ?_⟩
    rw [Polynomial.eval₂_map]
    exact h
  exact (PP.valuation_le_one_iff r).1 (hv.mem_of_integral hi)

theorem ppInt_iff_isIntegralElem {E : Type} [Field E] (ι : AlgebraicClosure ℚ →+* AlgebraicClosure E)
    (PP : ValuationSubring (AlgebraicClosure ℚ)) (τ : E) :
    HE.IsAlgebraicIntegralAt ι PP τ ↔
      (ι.comp (algebraMap PP (AlgebraicClosure ℚ))).IsIntegralElem (algebraMap E (AlgebraicClosure E) τ) := by
  constructor
  · rintro ⟨y, hy, hyτ⟩
    refine ⟨Polynomial.X - Polynomial.C ⟨y, hy⟩, Polynomial.monic_X_sub_C _, ?_⟩
    simp [← hyτ]
  · rintro ⟨Q, hQ, h⟩
    obtain ⟨r, hr⟩ := mem_range_of_root_of_monic ι _ (Q.map (algebraMap PP (AlgebraicClosure ℚ))) (hQ.map _)
      (by rw [Polynomial.eval₂_map]; exact h)
    refine ⟨r, mem_valuationSubring_of_monic_root PP r Q hQ ?_, hr⟩
    apply ι.injective
    rw [map_zero, Polynomial.hom_eval₂, hr]
    exact h

end G
end PadicSections
