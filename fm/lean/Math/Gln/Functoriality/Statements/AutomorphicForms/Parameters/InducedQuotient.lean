import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.TemperednessStatements
import Gln.Functoriality.Statements.AutomorphicForms.ModelComparison.FormalSumsMain
import Gln.Functoriality.Statements.AutomorphicForms.IrreducibleQuotient.Main
open NumberField IsDedekindDomain Matrix Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands
open AutomorphicRepresentation hiding rt HasVanishingConstantTerms
open RamanujanSelberg (GK GLFin Pl IsAdelicModelComparison satR)

namespace InducedQuotientParameter
theorem submodule_eq_of_pullback_iff {K : Type} [Field K] [NumberField K] {n : ℕ} (e : RamanujanSelberg.G K n ≃ₜ* GK K n) {U A : Submodule ℂ (Fa K n)}
    (h : ∀ f, f ∈ pl e U ↔ f ∈ pl e A) : U = A := by
  have key : ∀ {B C : Submodule ℂ (Fa K n)}, (∀ f, f ∈ pl e B ↔ f ∈ pl e C) → B ≤ C := by
    intro B C hBC f hf
    obtain ⟨φ, hφ, he⟩ := Up.mem_pullbackSubmodule_iff.1 ((hBC _).1 (Up.mem_pullbackSubmodule_iff.2 ⟨f, hf, rfl⟩))
    have : φ = f := by
      funext g
      exact (by simpa using congrFun he (e.symm g) : f g = φ g).symm
    exact this ▸ hφ
  exact le_antisymm (key h) (key fun f => (h f).symm)
end InducedQuotientParameter

theorem tQr : TQr := by
  intro hK a ε rec hL F _ _ r m σ x ψ P hψ hx hq
  obtain ⟨k, hk, s, e, π', π, C⟩ := Iso.exists_ctx₂ models (cuspidalModelLifting_holds hK) (formalSumModelLifting_holds hK) hL hψ.1
  have hm : ∀ i, 0 < m i := fun i => (C.lk i).cusp.1
  have hOf := fun i => hK.of F (m i) (e _) (C.isE _) (hm i) (σ i) (π i) (C.of i)
  have hex : ∀ i, HasDeterminantExponent (π i) (x i) := fun i => ((hOf i).2.2.2.1 (x i)).1 (hψ.2 i)
  have hind := hK.e3 hK.e0 hK.e1 F r m e C.isE σ π fun i => (hOf i).2.1
  have H2 := hK.e2 hK.e0 F (∑ i, m i) (e _) (C.isE _)
  obtain ⟨X₀, X₁, hJ, hf, hiso⟩ := hq
  obtain ⟨U₀, rfl⟩ := H2.1 X₀
  obtain ⟨U₁, rfl⟩ := H2.1 X₁
  obtain ⟨W, hW⟩ := H2.1 P.W
  obtain ⟨V, hV⟩ := H2.1 P.V
  have HP := (H2.2 W V).2.2 P hW hV
  have hI := (H2.2 U₀ U₁).2.1.1 hJ
  have hIso := (HP.2.2.2.1 U₀ U₁).1 hiso
  have hA := fun f => (InducedModule.ind0 F r m hm π).1 f
  have hU : U₁ = InducedModule.globalInducedModule π := by
    refine InducedQuotientParameter.submodule_eq_of_pullback_iff (e _) fun f => ⟨fun h => ?_, fun h => ?_⟩
    · have h' := (hf f).1 h
      have hf' : f = (f ∘ (e _).symm) ∘ e _ := by
        funext g
        simp
      rw [hf'] at h' ⊢
      exact Up.mem_pullbackSubmodule_iff.2 ⟨_, (hA _).2 ((hind _).1 h'), rfl⟩
    · obtain ⟨φ, hφ, rfl⟩ := Up.mem_pullbackSubmodule_iff.1 h
      exact (hf _).2 ((hind φ).2 ((hA φ).1 hφ))
  subst hU
  refine ⟨Iso.rec_fin hK isoP hL C hI hIso P hW hV
    (InducedModule.InducedIrreducibleQuotient.finite_component_quotient InducedModule.finSp InducedModule.locFin InducedModule.locQ hK.sch hm π x hex hx hI), fun τ => ?_⟩
  exact Iso.rec_at hK isoP C hI hIso P hW hV τ (InducedModule.InducedIrreducibleQuotient.infinite_component_quotient InducedModule.infA InducedModule.quotientMapComposition_holds InducedModule.t5C hm π x hex hx hI
    (fun β a ε hc hv hn N hN gN => InducedModule.t5R _ β a ε hc hv N hN gN) _)
end AutomorphicRepComparison
end
