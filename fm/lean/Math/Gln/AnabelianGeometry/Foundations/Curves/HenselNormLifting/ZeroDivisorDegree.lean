import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.HenselNormLifting.NormDivisor
import Gln.AnabelianGeometry.Foundations.WildCovers.ZeroDivisorDegree.ExistenceOfZero
import Gln.AnabelianGeometry.Foundations.WildCovers.ZeroDivisorDegree.PlaceBelowZero

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.H

theorem sum_zeros_eq_finrank_adjoin {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    (hF : IsFunField K F) {x : F} (hx : Transcendental K x)
    [FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F]
    [Algebra.IsSeparable (IntermediateField.adjoin K ({x} : Set F)) F]
    (D : HDiv K F) (hD : IsDivOf K F x D) :
    ∑ V ∈ D.support.filter (fun V => V.1.valuation x < 1), D V =
      Module.finrank (IntermediateField.adjoin K ({x} : Set F)) F := by
  classical
  set L := IntermediateField.adjoin K ({x} : Set F)
  set y : L := ⟨x, IntermediateField.mem_adjoin_simple_self K x⟩ with hy
  have hx0 : x ≠ 0 := fun h => hx (h ▸ isAlgebraic_zero)
  obtain ⟨Q0, hQ0⟩ := PadicSections.Y.exists_zero_of_transcendental₂ hx
  set P := LNormA_res (F' := L) Q0 with hP
  letI : Algebra P.1 F := ((algebraMap L F).comp (algebraMap P.1 L)).toAlgebra
  haveI : IsScalarTower P.1 L F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI := place_isDiscreteValuationRing₂ (PadicSections.Y.isFunField_adjoin_transcendental₃ hF hx) P
  have hu := PadicSections.Y.isUnif_restrictPlace_generator hx0 Q0 hQ0
  have hN := valuation_norm_eq_pow_divisor_norm P hF hu x hx0 D hD
  have hxy : Algebra.norm L x = y ^ Module.finrank L F := by
    change Algebra.norm L (algebraMap L F y) = _
    exact Algebra.norm_algebraMap y
  rw [hxy, map_pow, ← zpow_natCast] at hN
  have hv0 := Voc_unif_ne_zero P hu
  have e := zpow_right_injective₀ (zero_lt_iff.2 hv0) (ne_of_lt hu.1) hN
  rw [divisor_norm_apply P D] at e
  rw [e]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  exact Finset.filter_congr fun Q _ => (PadicSections.Y.restrictPlace_eq_iff_zero hx0 Q0 hQ0 Q).symm

end G
end PadicSections
