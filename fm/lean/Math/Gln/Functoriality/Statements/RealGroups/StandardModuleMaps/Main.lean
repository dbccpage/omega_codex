import Gln.Functoriality.Statements.RealGroups.StandardModuleMaps.Quotient
open Matrix MeasureTheory Complex
set_option linter.unusedSectionVars false
noncomputable section
namespace InducedModule
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.D InducedModule.StandardModuleInvariants
theorem realStandardMapExists_holds : RealQuotientExponentReduction := by
  intro n e u N hN gN
  have gk : IsGK (PrincipalSeriesSubmodule₂ (ch e u)) := isGK_PR
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective (PrincipalSeriesSubmodule₂ (ch e u)).subtype (Submodule.ker_subtype _)
  have pe (f) (hf : f ∈ PrincipalSeriesSubmodule₂ (ch e u)) : π f = ⟨f, hf⟩ := LinearMap.congr_fun hπ ⟨f, hf⟩
  have H : AMs (quotientCompactAction _ N gk gN) (dQ _ N gk gN) (PrincipalSeriesSubmodule₂ (ch e u)) := by
    obtain ⟨f, hf, hfN⟩ := SetLike.exists_of_lt hN
    refine ⟨(N.comap (PrincipalSeriesSubmodule₂ (ch e u)).subtype).mkQ ∘ₗ π, fun f hf => ⟨fun k hk => ?_, fun Y => ?_⟩, f, hf, ?_⟩
    · rw [LinearMap.comp_apply, LinearMap.comp_apply, pe f hf, pe _ ((gk f hf).2.2.1 k hk), quotientCompactAction_mk _ _ _ _ hk]; rfl
    · rw [LinearMap.comp_apply, LinearMap.comp_apply, pe f hf, pe _ ((gk f hf).2.2.2 Y), dQ_mkQ]; rfl
    · rw [LinearMap.comp_apply, pe f hf, ne_eq, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact hfN
  obtain ⟨β, a, ε, c0, an, iv, T', t', f', hf', f0⟩ := finalA LocalHarmonicAnalysis.Lr.ext H
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective (N.comap (PrincipalSeriesSubmodule₂ (ch e u)).subtype).mkQ
    (Submodule.range_mkQ _)
  have sm (x) : (N.comap (PrincipalSeriesSubmodule₂ (ch e u)).subtype).mkQ (s x) = x := LinearMap.congr_fun hs x
  refine ⟨_, iv, β, a, ε, c0, an, rfl, (PrincipalSeriesSubmodule₂ (ch e u)).subtype ∘ₗ s ∘ₗ T', ⟨f', hf', fun h => f0 ?_⟩,
    fun f hf => ⟨(s (T' f)).2, fun k hk => ?_, fun Y => ?_⟩⟩
  · rw [← sm (T' f')]; exact (Submodule.Quotient.mk_eq_zero _).2 h
  · exact mk_eq _ N (x := s (T' (rt k f))) (y := rightTranslationOn _ gk k hk (s (T' f))) (by
      rw [sm, ← quotientCompactAction_mk _ N gk gN hk, sm]; exact (t' f hf).1 k hk)
  · exact mk_eq _ N (x := s (T' (lD Y f))) (y := lieDerivativeOn _ gk Y (s (T' f))) (by
      rw [sm, ← dQ_mkQ _ N gk gN, sm]; exact (t' f hf).2 Y)
end InducedModule
