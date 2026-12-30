import Gln.AutomorphicForms.GeneralLinear.SelbergClass.Statement
import Gln.AutomorphicForms.GeneralLinear.TemperedCorollaries.TotallyRealFields
import Gln.AutomorphicForms.GeneralLinear.Proofs.ExactTransfers.Conclusions

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SelbergMembership_Sel
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.Proofs₂.TemperedEverywhere_ends

theorem main : SatakeUniqueness.SatakeParametersUnique₂ → WhittakerExponentBound.St_t10 → SaturatedPlaceSets.St_sat → SphericalVectors.St_hI1 → TemperedEverywhere.St_EvI → LiftsWithoutProducts.St_Thm → SelbergMembership.St_all → SelbergMembership.St_Sel := by
  intro sU t10 sat i1 evI thm all h0 hT
  have one : ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] (K : Type) [Field K] [NumberField K] [Algebra k K], WPr K → WeakInduction k K → ProductLFunctionInSelbergClass k K :=
    fun k _ _ _ K _ _ _ hw hi => all k K (fun v f δ α => t10 h0 k v f δ α) (hT k) hw (evI h0 hT k K hw hi).1 hi
  refine ⟨fun k _ _ h => ⟨one k k (wpr fun S => ?_) (ExactTransfers_ends.wi sU (i1 k k (Module.finrank_self k))), one k⟩, fun hW K _ _ => one ℚ K ((thm h0 hW).1 K).1 (hW ℚ K).1⟩
  obtain ⟨S', h1, h2⟩ := sat k S
  exact ⟨S', h1, (h0 k).2 (fun _ h1 _ => h1 k (Or.inl h)) S' h2⟩

end GeneralLinearForms.Proofs₂.SelbergMembership_Sel
