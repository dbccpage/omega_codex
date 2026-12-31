import Gln.Functoriality.TensorProducts.Transport.FieldIsomorphismForms
import Gln.Functoriality.TensorProducts.Transport.FieldIsomorphismLocalComponents
open NumberField Matrix
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FontaineMazurTheory.FieldIsomorphismLocalComponents
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands WBC
open AutomorphicRepComparison (ExtendsToCompletion MatchI)

theorem ext_loc {k : CharactersWithLocalConditions.Fld} [NumberField k] {F : Type} [Field F] [NumberField F] (σ : k ≃+* F) (v : RamanujanSelberg.Pl F)
    {c : (WeilDeligneDictionary.ptOf σ v).K ≃+* (LocalCorrespondence.lf v).K} (hc : ExtendsToCompletion σ v c) : c = completionTransportEquiv σ v := by
  refine RingEquiv.ext (congrFun ((SymplecticTransfer.denseRange_toCompletion₃ (plE σ v)).equalizer hc.1.cont (continuous_completionTransportEquiv v)
    (funext fun a => ?_)))
  exact (hc.2 a a rfl).trans (completionTransportEquiv_toV v a).symm

theorem matchI_tr {k : CharactersWithLocalConditions.Fld} [NumberField k] {F : Type} [Field F] [NumberField F] (σ : k ≃+* F) (ψ : TotallyRealAndCMFunctoriality.Fam k) :
    MatchI σ ψ (reT σ ψ.re) (coT σ ψ.co) := by
  refine ⟨fun w w' hw => ?_, fun τ => parameterAtEmbedding_comp σ ψ.re ψ.co τ⟩
  obtain rfl : w' = rpE σ w := Subtype.ext hw.symm
  rfl
end FontaineMazurTheory.FieldIsomorphismLocalComponents
namespace FontaineMazurTheory
theorem trPar : TrPar := by
  intro k _ F _ _ σ N W V ψ hO
  obtain ⟨hF, hI⟩ := hO
  refine ⟨fun v c hc => ?_, FieldIsomorphismLocalComponents.reT σ ψ.re, FieldIsomorphismLocalComponents.coT σ ψ.co, FieldIsomorphismLocalComponents.matchI_tr σ ψ, FieldIsomorphismLocalComponents.stdAt_tr σ hI⟩
  have tp := hc.1
  obtain rfl := FieldIsomorphismLocalComponents.ext_loc σ v hc
  obtain ⟨ρ, g, l, r⟩ := hF (AutomorphicRepresentationsGL.plE σ v) (by simp)
  exact ⟨AutomorphicRepresentationsGL.Ld.pull (AutomorphicRepresentationsGL.completionTransportEquiv σ v).symm ρ, tp.symm.good g, FieldIsomorphismLocalComponents.localComponent_transportSubmodule σ l, by rw [FieldIsomorphismLocalComponents.pull_pull]; exact r⟩
end FontaineMazurTheory
end
