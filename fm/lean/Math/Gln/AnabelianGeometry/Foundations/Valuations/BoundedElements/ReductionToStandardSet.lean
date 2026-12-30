import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.BoundedElements.BoundedOfIntegral

noncomputable section

namespace PadicSections.G.ReductionToStandardSet

open PadicSections.G.NorthcottReduction PadicSections.G.BoundedPolynomialFiniteness PadicSections.G.StandardBoundingSetNorthcott PadicSections.G.ValuationBoundedElements PadicSections.G.ValuationBoundOfIntegral

theorem scalingToStandardBoundingSet_holds : ScalingToStandardBoundingSet := by
  intro p _ d k _ _ _ S
  classical
  letI : Algebra (Ap p d) k := (mvPolynomialToExtensionField p d k).toAlgebra
  haveI : IsScalarTower (Ap p d) (MvRatFuncZMod p d) k := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Algebra.IsAlgebraic (MvRatFuncZMod p d) k := IsAlgClosure.isAlgebraic
  haveI : Algebra.IsAlgebraic (Ap p d) (MvRatFuncZMod p d) :=
    IsLocalization.isAlgebraic (MvRatFuncZMod p d) (nonZeroDivisors (Ap p d))
  haveI : Algebra.IsAlgebraic (Ap p d) k := Algebra.IsAlgebraic.trans (Ap p d) (MvRatFuncZMod p d) k
  obtain ⟨c, hc0, hc⟩ := Algebra.IsAlgebraic.exists_integral_multiples (R := Ap p d) S
  have hE : ∀ γ ∈ S, ∃ E, Bd p d k E (mvPolynomialToExtensionField p d k c * γ) := by
    intro γ hγ
    exact exists_bounded_of_isIntegralElem p d k _ (hc γ hγ)
  choose E hE using hE
  refine ⟨c, hc0, S.attach.sup (fun γ => E γ.1 γ.2), ?_⟩
  intro y hy
  show Bd p d k _ _
  rw [bounded_iff_valuation_le_pow]
  intro w
  obtain ⟨γ, hγ, hle⟩ := hy w
  have h1 := (bounded_iff_valuation_le_pow _ _).mp (hE γ hγ) w
  have h2 : E γ hγ ≤ S.attach.sup (fun γ => E γ.1 γ.2) :=
    Finset.le_sup (f := fun γ : S => E γ.1 γ.2) (Finset.mem_attach S ⟨γ, hγ⟩)
  calc w.valuation (mvPolynomialToExtensionField p d k c * y)
      = w.valuation (mvPolynomialToExtensionField p d k c) * w.valuation y := map_mul _ _ _
    _ ≤ w.valuation (mvPolynomialToExtensionField p d k c) * w.valuation γ := mul_le_mul' le_rfl hle
    _ = w.valuation (mvPolynomialToExtensionField p d k c * γ) := (map_mul _ _ _).symm
    _ ≤ mu p d k w ^ E γ hγ := h1
    _ ≤ _ := pow_le_pow_right₀ (one_le_boundingValue w) h2

end PadicSections.G.ReductionToStandardSet
