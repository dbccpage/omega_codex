import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaPoleCount.TranslateBound
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.WhittakerGauge.Product
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.WhittakerGauge.RealPlaces
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.WhittakerGauge.CentralGrowth
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.RealComponents.Continuity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.GammaPoleCount_gwY
open GeneralLinearForms.Proofs₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries
open GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.Proofs₂.WhittakerGaugeEstimate
open GeneralLinearForms.GodementJacquet.WhittakerCharacterFactorisation (gr_eq)

theorem main : ConverseTheoremPreliminaries.St_base → ConverseTheoremPreliminaries.St_sim → ConverseTheoremPreliminaries.ExistsLocalLevelsAndUniformisers → ConverseTheoremPreliminaries.St_f1 → SymmetricFunctions.LocalIwasawaDecomposition₃ → SymmetricFunctions.ShintaniFormula₂ → ConverseTheoremPreliminaries.PieriSolutionBound → SymmetricFunctions.PieriFunctionUniqueness → ArchimedeanConverse.SphericalWhittakerFactorisation → ArchimedeanConverse.FiniteAdelicTranslateGauge := by
  intro hB hsim hl h1' hiwa hshin hpb huq hshP k _ _ _ n S a sh w y hU hsh hw hy
  obtain ⟨b, hb, hs⟩ := hshP k n S a sh hU hsh
  obtain ⟨rR, hR⟩ := real_places_gauge_bound k n 1 w (fun τ => (hw τ).1)
  obtain ⟨rF, M, BF, hF⟩ := GammaPoleCount_gwY.finitePart_translate_bound hB hsim hl h1' hiwa hshin hpb huq k n S a b (fun v hv => ⟨(hsh.sat v hv).1.1, (hsh.sat v hv).2⟩) hb y
  obtain ⟨r, hr⟩ := glue hB k n S (fun g => ∏ τ, w τ (gr τ g)) (fun g => ∏ᶠ v : {v // v ∉ S}, b v.1 (gv v.1 (g * y))) rR rF M BF hR hF
  have e : ∀ g, ArchimedeanConverse.WhittakerProduct₂ w sh (g * y) = (∏ τ, w τ (gr τ g)) * ∏ᶠ v : {v // v ∉ S}, b v.1 (gv v.1 (g * y)) := fun g => by
    unfold ArchimedeanConverse.WhittakerProduct₂
    rw [hs]
    congr 1
    exact Finset.prod_congr rfl fun τ _ => by rw [gr_eq τ (show glInfiniteComponent (g * y) = glInfiniteComponent g by rw [map_mul, hy, mul_one])]
  have hc : Continuous (ArchimedeanConverse.WhittakerProduct₂ w sh) :=
    (continuous_finset_prod _ fun τ _ => (hw τ).1.1.comp (GeneralLinearForms.GodementJacquet.RealComponentContinuity.gr_cont (hB.cmp k n) τ)).mul hsh.cont
  obtain ⟨e', he'⟩ := cen_wd hB S 1 a sh w hsh hw
  refine ⟨⟨hc.comp (continuous_mul_const y), r, fun C N => ?_⟩,
    fam_right S 1 _ (fam_wd hB S a sh w b hb hs fun τ => (hw τ).1) y, e', fun z g => by rw [mul_assoc]; exact he' z (g * y)⟩
  obtain ⟨M', B, h⟩ := hr C N
  exact ⟨M', B, fun y0 t o h1 h2 h3 h4 => by
    show ‖ArchimedeanConverse.WhittakerProduct₂ w sh (y0 * dg t * o * y)‖ ≤ _
    rw [e]; exact h y0 t o h1 h2 h3 h4⟩

end GeneralLinearForms.Proofs₂.GammaPoleCount_gwY
