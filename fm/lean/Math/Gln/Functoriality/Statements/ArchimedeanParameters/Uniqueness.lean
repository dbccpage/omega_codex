import Gln.Functoriality.Statements.ArchimedeanParameters.StandardModules
import Gln.Functoriality.Statements.ArchimedeanWeilGroups.ClassDeterminesRepresentation
import Gln.Functoriality.Statements.Statements.LanglandsQuotients.ParameterUniqueness
import Gln.Functoriality.Statements.AutomorphicForms.ModelComparison.Archimedean
open NumberField Matrix Complex
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace ArchimedeanWeilGroup.ArchWeilRepUniqueness
open RamanujanSelberg (cj)
theorem eq_of_conj_complexParameter_eq {φ ψ : ComplexParameter₄} (h : cjC φ = cjC ψ) : φ = ψ := by
  have c : ∀ x : ComplexParameter₄, cjC (cjC x) = x := fun x => by simp [cjC, Multiset.map_map]
  rw [← c φ, ← c ψ, h]
end ArchimedeanWeilGroup.ArchWeilRepUniqueness
namespace ArchimedeanWeilGroup
open ArchWeilRepUniqueness ArchStandardModuleDictionary
open RamanujanSelberg (cj)
theorem recAtUnique (hU : InducedModule.InfinitePlaceParameterUnique) (K : Type) [Field K] [NumberField K] (n : ℕ) (ρ : AutomorphicRepresentation.Rep K n) (τ : K →+* ℂ)
    (a b : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin n → ℂ)) : ρ.RecAt τ a → ρ.RecAt τ b → Nonempty (a.Equiv b) := by
  intro ha hb
  have h := ArchimedeanWeilGroup.wAll
  obtain ⟨e, he⟩ := RamanujanSelberg.exists_adelicModelComparison K n
  have h2 := AutomorphicRepComparison.e2 AutomorphicRepComparison.e0 K n e he
  obtain ⟨W, hW⟩ := h2.1 ρ.W
  obtain ⟨V, hV⟩ := h2.1 ρ.V
  have hI : AutomorphicRepComparison.IsIrreducibleAdelicSubquotient W V := ((h2.2 W V).2.1).1 (hW ▸ hV ▸ ρ.irr)
  have hF : ∀ φ ∈ V, AutomorphicRepComparison.Fin' φ := fun φ hφ => ((AutomorphicRepComparison.e1 AutomorphicRepComparison.e0 K n e he φ).1).1
    (ρ.aut (φ ∘ e) (hV ▸ Submodule.mem_map_of_mem hφ)).toSmFin
  have hr := ((h2.2 W V).2.2 ρ hW hV).2.1
  have hu := hU K n W V hI hF
  by_cases hR : (InfinitePlace.mk τ).IsReal
  · rw [recAt_re _ _ _ hR, rv hr _ (AutomorphicRepresentationsGL.jR ⟨_, hR⟩) (RamanujanSelberg.AdelicModelIsomorphism.e_re he ⟨_, hR⟩)] at ha hb
    obtain ⟨φ, s, c⟩ := ((h.w3 K τ _ a n).1 (InfinitePlace.isReal_mk_iff.1 hR) _).1 ha
    obtain ⟨φ', s', c'⟩ := ((h.w3 K τ _ b n).1 (InfinitePlace.isReal_mk_iff.1 hR) _).1 hb
    have q : φ = φ' := hu.1 ⟨_, hR⟩ φ φ' s s'
    subst q
    exact h.w2 K τ _ a _ b _ c c'
  · have nr : ¬ IsRealEmbedding τ := fun q => hR (InfinitePlace.isReal_mk_iff.2 q)
    have cc := InfinitePlace.not_isReal_iff_isComplex.1 hR
    obtain ⟨E, cE, hE, q⟩ := ex_co (n := n) he τ hR
    rw [recAt_co _ _ _ E cE hE] at ha hb
    obtain ⟨φ, s, c⟩ := ((h.w3 K τ _ a n).2 nr _).1 ha
    obtain ⟨φ', s', c'⟩ := ((h.w3 K τ _ b n).2 nr _).1 hb
    have q' : φ = φ' := by
      obtain ⟨t, hj⟩ | ⟨t, hj⟩ := q
      · rw [rv hr _ _ hj] at s s'
        exact hu.2 ⟨_, cc⟩ φ φ' s s'
      · rw [rv hr _ _ hj] at s s'
        have z : ((AutomorphicRepresentationsGL.jC ⟨_, cc⟩).comp (cj n)).comp (cj n) = AutomorphicRepresentationsGL.jC (⟨_, cc⟩ : AutomorphicRepresentationsGL.CP K) :=
          MonoidHom.ext fun g => congrArg (AutomorphicRepresentationsGL.jC ⟨_, cc⟩) (AutomorphicRepresentationsGL.Loc.conjGL_conjGL₃ g)
        have s2 := standardComplex_comp_conj _ s
        have s2' := standardComplex_comp_conj _ s'
        rw [z] at s2 s2'
        exact eq_of_conj_complexParameter_eq (hu.2 ⟨_, cc⟩ _ _ s2 s2')
    subst q'
    exact h.w2 K τ _ a _ b _ c c'
end ArchimedeanWeilGroup
end
