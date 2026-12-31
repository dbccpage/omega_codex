import Gln.Functoriality.Statements.Statements.Cuspidality.RepresentationStatements
import Gln.Functoriality.Statements.AutomorphicForms.ModelComparison.FormalSumsMain
import Gln.Functoriality.Statements.AutomorphicForms.ModelComparison.Archimedean
import Gln.Functoriality.Statements.NumberFields.AdmissibleFields.Models
import Gln.Functoriality.Statements.AutomorphicRepresentations.ParameterExponents
open NumberField Complex
open scoped Classical
noncomputable section
namespace TransferCuspidality.R
namespace ParameterInfinitesimalCharacter
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands
open AutomorphicRepresentation hiding rt HasVanishingConstantTerms
theorem atEmbedding_eq_embeddingParameter {F : Type} [Field F] [NumberField F] {n : ℕ} (π : AutomorphicRepresentationsGL.Cusp F (Fin n)) (τ : F →+* ℂ) :
    AutomorphicRepComparison.atK π.parR π.parC τ = π.parameterAtEmbedding τ := by
  unfold AutomorphicRepComparison.atK Cusp.parameterAtEmbedding
  split_ifs <;> rfl
theorem infinitesimalCharacter_map {n : ℕ} (l : Fin n → ℤ) (s : Fin n → ℂ) :
    pz (Finset.univ.val.map fun i => (l i, s i)) = Finset.univ.val.map fun i => s i + l i / 2 := by
  unfold pz
  rw [Multiset.map_map]
  rfl
end ParameterInfinitesimalCharacter
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands
open AutomorphicRepresentation hiding rt HasVanishingConstantTerms
theorem infl (kit : AutomorphicRepComparison.AutomorphicHypotheses) : INFL := by
  intro a ε rec hL F _ _ n π φ τ b l s hU hR hW
  obtain ⟨k, hk, ⟨σ⟩⟩ := AutomorphicRepComparison.models.1 F
  obtain ⟨π', hl⟩ := (AutomorphicRepComparison.cuspidalModelLifting_holds kit a ε rec hL k F σ n).1 π hU.1
  obtain ⟨e, π₀, he, hof, hc⟩ := hl.of
  have hn : 0 < n := hl.cusp.1
  have o := AutomorphicRepComparison.ofR F n e he hn π π₀ hof
  have hu : π₀.Unitary := o.2.2.1.1 hU.2
  have hF := (hl.rc φ).1 hR
  have e1 := ((kit.di.ex k F τ (τ.comp σ.toRingHom) n (AutomorphicRepComparison.famC π') (AutomorphicRepComparison.ParameterExponents.real_comp σ τ)).2 (φ.inf τ) (hF.2 τ)).2.2 b l s hW
  have e2 := (kit.di.tr k F σ n π' π₀ hc).1.2 τ
  rw [e2, ParameterInfinitesimalCharacter.atEmbedding_eq_embeddingParameter] at e1
  obtain ⟨f, hfn, hfs, hfi⟩ := RamanujanSelberg.up F ⟨⟨n, π₀⟩, hn, hu⟩
  refine ⟨f, τ, hfn, fun v a h => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := (o.2.2.2.2.2.1 v a).1 h
    rw [← h2]
    exact hfs v h1
  · have := hfi τ
    rwa [AutomorphicRepresentationsGL.GaloisRepresentationBasics.inf_eq, e1, ParameterInfinitesimalCharacter.infinitesimalCharacter_map] at this
end TransferCuspidality.R
end
