import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.NonHyperelliptic.RiemannRochBound
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.RiemannRochResidueMaps

namespace PadicSections
namespace O
open PadicSections.B PadicSections.V

def RiemannRochLargeDegreeFbar : Prop :=
  ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F], IsAlgebraicOverFiniteField k → IsFunField k F →
    ∀ g : ℤ, IsGenus k F g → ∀ D : HDiv k F, 2 * g - 1 ≤ D.deg →
      (Module.finrank k (LSp D) : ℤ) ≤ D.deg + 1 - g

theorem riemannRochLargeDegree_of_canonical (hB : CurveBasicProperties.{0}) (hR : RiemannRochCanonicalFiniteClosure) : RiemannRochLargeDegreeFbar := by
  intro k F _ _ _ _ hk hF g hg D hD
  obtain ⟨⟨g0, hg0⟩, -⟩ := hB k F hF
  have he : g = (g0 : ℤ) := isGenus_unique₁₅ hg hg0
  subst he
  obtain ⟨K, -, -, -, hKdeg, hK⟩ := hR k F hk hF g0 hg0
  have hneg : HDiv.deg (K - D) < 0 := by
    rw [CPMove_deg_sub, hKdeg]; omega
  have hbot : LSp (K - D) = ⊥ := (Submodule.eq_bot_iff _).2 fun f hf =>
    CPMove_vanish hg0 hK hneg ((CPMove_mem _ _).1 hf)
  have e := hK D
  rw [hbot, finrank_bot] at e
  push_cast at e
  omega

end O
end PadicSections
