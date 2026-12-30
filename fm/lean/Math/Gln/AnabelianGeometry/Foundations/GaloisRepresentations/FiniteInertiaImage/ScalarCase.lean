import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FiniteInertiaImage.PlaceExistence
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FiniteInertiaImage.Frobenius
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FiniteInertiaImage.FrobeniusOnConstants
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FiniteInertiaImage.ScalarSubgroup

namespace PadicSections
namespace G

theorem wildInertiaInfty_scal (l p : ℕ) [Fact l.Prime] (hp : p.Prime) (F : Type) [Field F] [Finite F]
    [CharP F p] (E : Type) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E]
    [TopologicalSpace E] [IsModuleTopology ℚ_[l] E]
    (V : HE.GK (RatFunc F) →* Matrix.GeneralLinearGroup (Fin 2) E) (hV : IsIntegralUnramifiedOffInfty l V)
    (htau : ∀ (w₀ w₁ : ValuationSubring (HE.Cl (RatFunc F))) (g₀ g₁ : HE.GK (RatFunc F)),
      w₀ ≠ ⊤ → w₁ ≠ ⊤ → w₀.valuation (HE.ratFuncVariableInClosure (F := F)) < 1 →
      w₁.valuation (HE.ratFuncVariableInClosure (F := F) - 1) < 1 → HE.FrobAt g₀ w₀ → HE.FrobAt g₁ w₁ →
      HE.tau V g₀ ≠ HE.tau V g₁)
    (hH : HurwitzAffineLineTameCoversTrivial) (w : ValuationSubring (HE.Cl (RatFunc F))) (hw : w ≠ ⊤)
    (hwi : 1 < w.valuation (HE.ratFuncVariableInClosure (F := F)))
    (hsc : ∀ π, IsWildInertia π w → ∃ c : E, (V π : Matrix (Fin 2) (Fin 2) E) = c • 1) : False := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI := t2Space_of_padic_moduleTopology l E
  haveI : CharP (HE.Cl (RatFunc F)) p :=
    charP_of_injective_algebraMap (algebraMap F (HE.Cl (RatFunc F))).injective p
  have hgeo := hH p hp F (scalarActingSubgroup V) (scalarActingSubgroup_closed V hV.1) (scalarActingSubgroup_normal V)
    (fun w' hw' hwi' g hg => ⟨1, by rw [hV.2.2 w' hw' hwi' g hg]; simp⟩) ⟨w, hw, hwi, hsc⟩
  obtain ⟨w₀, hw₀, hv₀⟩ := exists_valuationSubring_ne_top_over_point (F := F) 0
  obtain ⟨w₁, hw₁, hv₁⟩ := exists_valuationSubring_ne_top_over_point (F := F) 1
  obtain ⟨g₀, hg₀⟩ := rationalPlaceResidue_frob w₀ 0 hv₀
  obtain ⟨g₁, hg₁⟩ := rationalPlaceResidue_frob w₁ 1 hv₁
  have hq₀ := (rationalPlaceResidue_res w₀ 0 hv₀).2
  have hq₁ := (rationalPlaceResidue_res w₁ 1 hv₁).2
  have hk : ∀ x ∈ HE.kSet (K := RatFunc F) p, (g₀⁻¹ * g₁) x = x := by
    intro x hx
    have e₀ := frobenius_apply_const p w₀ g₀ hg₀ x hx
    have e₁ := frobenius_apply_const p w₁ g₁ hg₁ x hx
    rw [hq₀] at e₀; rw [hq₁] at e₁
    rw [AlgEquiv.mul_apply, e₁, ← e₀]
    exact g₀.symm_apply_apply x
  obtain ⟨c, hc⟩ := hgeo _ hk
  apply htau w₀ w₁ g₀ g₁ hw₀ hw₁ (by simpa using hv₀) (by simpa using hv₁) hg₀ hg₁
  rw [← tau_mul_eq_of_scalar V g₀ (g₀⁻¹ * g₁) c hc, mul_inv_cancel_left]

end G
end PadicSections
