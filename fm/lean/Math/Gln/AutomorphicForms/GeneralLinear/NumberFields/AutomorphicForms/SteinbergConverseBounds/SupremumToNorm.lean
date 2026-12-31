import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverseBounds.Totality

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Topology
open scoped Classical ComplexConjugate Pointwise ENNReal NNReal ContDiff

noncomputable section
namespace GeneralLinearForms.Steinberg
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Main.Top Base
open RamanujanBound.Cusp.Spectrum (principal mem_principal)
open scoped Matrix.Norms.Operator
open Total

theorem s_norm (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] : St_norm k := fun m hm S κ h1 h2 h3 _ => by
  have : NeZero m := ⟨by omega⟩
  refine ⟨cvL (j := fun y => (off S y)⁻¹) (h1.integrable_of_hasCompactSupport (μ := .haar) h2) (cont_off S).inv.measurable,
    fun w f hf hw => represents_convolutionL2_convolution _ _ hf hw, fun M R A B hM hR hA hB h w hw => ?_⟩
  obtain ⟨N, H⟩ := setup hM hR
  exact norm_convolutionL2_le_on_levelSubspace H h1 h2 (fun y hy x => h3 y x (near_weak hy)) hA hB (fun α f hf => h α f (iff_levelRelationCondition_near.2 hf)) w hw

end GeneralLinearForms.Steinberg
