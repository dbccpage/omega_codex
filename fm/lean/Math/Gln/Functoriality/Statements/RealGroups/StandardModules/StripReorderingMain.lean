import Gln.Functoriality.Statements.RealGroups.StandardModules.StripReordering
open Matrix MeasureTheory
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule
namespace StripReordering
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification
open LocalHarmonicAnalysis.Lr (IsQuasiCharacter₂ pr)

variable {n : ℕ}

theorem lie_map {P V : Submodule ℂ (GLFunction n ℝ)} {A : GLFunction n ℝ →ₗ[ℂ] GLFunction n ℝ}
    (hA : IsGKModuleMap (.id _) P V A) {f : GLFunction n ℝ} (hf : f ∈ P) (X : Matrix (Fin n) (Fin n) ℝ) :
    A (lieDerivativeAlong (.id _) X f) = lieDerivativeAlong (.id _) X (A f) :=
  funext fun g => ((hA f hf).2.2 X g).deriv.symm

theorem isGK_inf_comap₃ {P V N : Submodule ℂ (GLFunction n ℝ)} {A : GLFunction n ℝ →ₗ[ℂ] GLFunction n ℝ}
    (gP : IsGK P) (gN : IsGK N) (hA : IsGKModuleMap (.id _) P V A) : IsGK (P ⊓ N.comap A) := by
  rintro f ⟨h1, h2⟩
  obtain ⟨s, fu, rk, lx⟩ := gP f h1
  have h2' : A f ∈ N := h2
  refine ⟨s, fu, fun k hk => ⟨rk k hk, ?_⟩, fun X => ⟨lx X, ?_⟩⟩
  · show A (rt k f) ∈ N
    rw [(hA f h1).2.1 k hk]
    exact (gN _ h2').2.2.1 k hk
  · show A (lieDerivativeAlong _ X f) ∈ N
    rw [lie_map hA h1]
    exact (gN _ h2').2.2.2 X

theorem quotientMap_comp {P V N : Submodule ℂ (GLFunction n ℝ)} {A : GLFunction n ℝ →ₗ[ℂ] GLFunction n ℝ}
    (hA : IsGKModuleMap (.id _) P V A) {M : Set (GLFunction n ℝ)}
    (h : HasNonzeroMapToQuotient (P ⊓ N.comap A) P M) : HasNonzeroMapToQuotient N V M := by
  obtain ⟨T, ⟨f, hf, hT⟩, h⟩ := h
  refine ⟨A ∘ₗ T, ⟨f, hf, fun hn => hT ⟨(h f hf).1, hn⟩⟩, fun f hf => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h f hf
  refine ⟨(hA _ h1).1, fun k hk => ?_, fun X => ?_⟩
  · have : A (T (rt k f) - rt k (T f)) ∈ N := (h2 k hk).2
    rw [map_sub, (hA _ h1).2.1 k hk] at this
    exact this
  · have : A (T (lieDerivativeAlong (.id _) X f) - lieDerivativeAlong (.id _) X (T f)) ∈ N := (h3 X).2
    rw [map_sub, lie_map hA h1] at this
    exact this

theorem isGK_standardModule (β : SymplecticTransfer.Blocks n) (a ε) : IsGK (realStandardModule β a ε) := by
  rw [AutomorphicRepresentationsGL.Loc.realStandardModule_eq_span]; exact AutomorphicRepresentationsGL.Loc.isLieKModule_span_standard

theorem no_blk {β : SymplecticTransfer.Blocks n} (h : β.r = 0) : n = 0 := by
  by_contra hn
  exact (h ▸ β.blk ⟨0, Nat.pos_of_ne_zero hn⟩ : Fin 0).elim0

end StripReordering

open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification

theorem strip_reordering : T4ROfExponentReduction := by
  intro aex flat lnk langlandsExponentBounds_holds comb n β a ε c ca hc N hN gN
  obtain ⟨e, u, A, iv, gm, su⟩ := flat n β a ε ca
  set R := PrincipalSeriesSubmodule₂ fun i => chR (e i) (u i) with hR
  have gR : IsGK R := LocalHarmonicAnalysis.Lr.D.isGK_PR
  set N' := R ⊓ N.comap A with hN'
  have gN' : IsGK N' := StripReordering.isGK_inf_comap₃ gR gN gm
  have lt' : N' < R := by
    refine lt_of_le_of_ne inf_le_left fun E => ?_
    obtain ⟨f, hf, hn⟩ := SetLike.exists_of_lt hN
    obtain ⟨f', h1, rfl⟩ := su f hf
    exact hn (E.symm ▸ h1 : f' ∈ N').2
  obtain ⟨φ, iv', β', a', ε', ca', an', rfl, rq⟩ := aex n e u N' lt' gN'
  have rq' : HasNonzeroMapToQuotient N (realStandardModule β a ε) (realStandardModule β' a' ε' : Set _) := StripReordering.quotientMap_comp gm rq
  have l1 : SharesMatrixCoefficients (realStandardModule β a ε) (realStandardModule β' a' ε') := lnk ℝ n _ _ (fun i => ⟨LocalHarmonicAnalysis.Lr.P.qcR _ _, LocalHarmonicAnalysis.Lr.P.qcR _ _⟩) _
    (LocalHarmonicAnalysis.Lr.P.std_le β a ε) _ (LocalHarmonicAnalysis.Lr.P.std_le β' a' ε') (StripReordering.isGK_standardModule _ _ _) (StripReordering.isGK_standardModule _ _ _) N hN gN rq'
  have pe : pz (restrictRealParameterToComplex (Finset.univ.val.map a)) = pz (restrictRealParameterToComplex (Finset.univ.val.map a')) := iv.1.symm.trans iv'.1
  have sm : ∑ x, (a (β.blk x)).2 = ∑ x, (a' (β'.blk x)).2 := by rw [StripReordering.sum_blk ca, StripReordering.sum_blk ca', pe]
  have bd : ∀ i, |(a' i).2 - c| < 1 / 2 := by
    by_cases h0 : β.r = 0
    · have hn := StripReordering.no_blk h0
      subst hn
      intro i
      obtain ⟨x, -⟩ := β'.surj i
      exact x.elim0
    · have : Nonempty (Fin β.r) := ⟨⟨0, Nat.pos_of_ne_zero h0⟩⟩
      obtain ⟨i₀, -, m₀⟩ := Finset.exists_min_image Finset.univ (fun i => (a i).2) Finset.univ_nonempty
      obtain ⟨i₁, -, m₁⟩ := Finset.exists_max_image Finset.univ (fun i => (a i).2) Finset.univ_nonempty
      have := langlandsExponentBounds_holds n β β' a ε a' ε' ca ca' an' l1 sm (a i₀).2 (a i₁).2
        fun i => ⟨m₀ i (Finset.mem_univ _), m₁ i (Finset.mem_univ _)⟩
      intro i
      have b0 := abs_lt.1 (hc i₀)
      have b1 := abs_lt.1 (hc i₁)
      exact abs_lt.2 ⟨by linarith [(this i).1], by linarith [(this i).2]⟩
  have eq := comb c _ _ (fun b hb => by
    rcases Multiset.mem_add.1 hb with hb | hb <;> obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hb
    exacts [hc i, bd i]) pe fun z => (iv.2 z).symm.trans (iv'.2 z)
  exact ⟨β', a', ε', ca', an', eq, rq'⟩

end InducedModule
