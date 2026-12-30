import Gln.Functoriality.SmallRank.AutomorphicForms.TemperednessGL2.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.MeromorphicStrip
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Main
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanTemperedness.HeckeInfinityType
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanWhittaker.Defs
section
open NumberField Filter Complex
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace GT.H
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction BaseChangeAndInduction.QuadraticBaseChangeDatum
open TotallyRealFunctoriality.Ba (InducedArchimedeanData ArchimedeanContinuousParameter ArchimedeanDiscreteParameter gN gD qj pj gammaPair_eq_prod_gammaNum_div_gammaDen)
section
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem arch_factor_identity_at_infinity_type (hx : TotallyRealFunctoriality.MbX) (nm : InfinityTypeNormComparison) {s' : G} {σ : k' ≃+* k'} {η : Hecke k} (C : CycExt k k' 2 s' σ η) (tc : IsTotallyComplex k')
    (τ : Hecke k') (Sg : Cusp k (Fin 2)) (c : AutomorphicTensorProduct.Pl k → ℂ) (dS : InducedArchimedeanData k 2) e' t' l r (uτ : UH τ) (uS : Sg.Unitary)
    (aτ : AtInf τ e' t' l r) (iS : RankinSelbergTheory.Ind Sg dS.e dS.u dS.l dS.z) (cI : AutomorphicInductionAtInfinity C.le τ Sg c) (q : ArchimedeanDiscreteParameter k) (p : ArchimedeanContinuousParameter k)
    (χ : Hecke k) (uχ : UH χ) (iχ : HasInfinityType₄ χ q p) :
    MeromorphicEq (fun s => gN dS q p s / gD dS q p s) fun s => (∏ᶠ v, c v) * ∏ w, gC (l w + upL C.le q w) (r w * I + baseChangeComplexParameter C.le p w) s := by
  haveI : IsEmpty (RP k') := ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1) w.2⟩
  obtain ⟨uc, ic⟩ := ArchimedeanWhittakerTheory.CuspWhittakerInjectivity.hInd k χ _ _ _ _ uχ ((nm.1 k χ q p).1 iχ)
  have uN : UH (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C.le χ) := BaseChangeAndInduction.SupportCharacterSeparation.isUnitaryHeckeCharacter_heckeCharCompNorm C.le uχ
  have hN : HasInfinityType₄ (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C.le χ) (fun _ => 0, upL C.le q) (fun _ => 0, baseChangeComplexParameter C.le p) :=
    ⟨fun w => isEmptyElim w, nm.2 k k' s' σ η C tc χ q p iχ⟩
  obtain ⟨ucN, icN⟩ := ArchimedeanWhittakerTheory.CuspWhittakerInjectivity.hInd k' _ _ _ _ _ uN ((nm.1 k' _ _ _).1 hN)
  have hT : HasInfinityType₄ τ (e', l) (fun w => t' w * I, fun w => r w * I) := aτ
  obtain ⟨ucT, icT⟩ := ArchimedeanWhittakerTheory.CuspWhittakerInjectivity.hInd k' τ _ _ _ _ uτ ((nm.1 k' _ _ _).1 hT)
  have uk : ((Hecke.one k').cusp.tw (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C.le χ)).Unitary := by rw [Hecke.one_tw]; exact ucN
  have uk2 : ((Hecke.one k).cusp.tw χ).Unitary := by rw [Hecke.one_tw]; exact uc
  obtain ⟨x, y, H⟩ := RankinSelbergTheory.Main.fe k' 1 1 τ.cusp _ one_pos one_pos ucT uk
  obtain ⟨x', y', H'⟩ := RankinSelbergTheory.Main.fe k 2 1 Sg _ two_pos one_pos uS uk2
  have g1 := H τ.cusp _ ucT uk (RankinSelbergTheory.WhittakerModels.same_self _) (RankinSelbergTheory.WhittakerModels.same_self _)
  have g2 := H' Sg _ uS uk2 (RankinSelbergTheory.WhittakerModels.same_self _) (RankinSelbergTheory.WhittakerModels.same_self _)
  have L := cI χ x y (fun _ => x') (fun _ => y') uχ g1 (fun π' hπ => by
    rw [Multiset.mem_singleton] at hπ
    subst hπ
    exact g2)
  simp only [Multiset.map_singleton, Multiset.prod_singleton] at L
  have g1' := g1
  have g2' := g2
  rw [Hecke.one_tw] at g1' g2'
  have M1 := hx k' 1 1 τ.cusp _ _ _ _ _ _ _ _ _ _ _ one_pos one_pos ucT ucN icT icN g1'
  have M2 := hx k 2 1 Sg χ.cusp _ _ _ _ _ _ _ _ _ _ two_pos one_pos uS uc iS ic g2'
  filter_upwards [M1, M2, AutomorphicTensorProduct.Ar.gam_ne g1, AutomorphicTensorProduct.Ar.gam_ne g2] with s a b n n'
  have E : TotallyRealFunctoriality.gP dS.e dS.u dS.l dS.z (fun w _ => q.1 w) (fun w _ => p.1 w) (fun w _ => q.2 w) (fun w _ => p.2 w) s =
      gN dS q p s / gD dS q p s :=
    (gammaPair_eq_prod_gammaNum_div_gammaDen dS (⟨fun w _ => q.1 w, fun w _ => p.1 w, fun w _ => q.2 w, fun w _ => p.2 w⟩ : InducedArchimedeanData k 1) s).trans (Fin.prod_univ_one _)
  have E2 : (x / y) s = ∏ w, gC (l w + upL C.le q w) (r w * I + baseChangeComplexParameter C.le p w) s := by
    refine a.trans ?_
    rw [TotallyRealFunctoriality.InductionCentralCharacter.gP_eq_prod_gC]
    simp only [Fin.prod_univ_one]
  rw [← E2, ← E, ← b]
  simp only [Pi.div_apply]
  have := L s
  field_simp
  linear_combination -this
end
end GT.H
end
end
section
open NumberField Filter Complex
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace GT.H
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction BaseChangeAndInduction.QuadraticBaseChangeDatum
open TotallyRealFunctoriality.Ba (InducedArchimedeanData ArchimedeanContinuousParameter ArchimedeanDiscreteParameter gN gD qj pj ip nC dC mprod_d)
section
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem differentiable_baseChangeComplexParameter (h : k ≤ k') (w : CP k') : Differentiable ℂ fun x : ArchimedeanContinuousParameter k × ℂ => baseChangeComplexParameter h x.1 w := by
  by_cases c : (InfinitePlace.mk (φb h w)).IsComplex
  · simp only [baseChangeComplexParameter, dif_pos c]
    fun_prop
  · simp only [baseChangeComplexParameter, dif_neg c]
    fun_prop
theorem nCz_d (h : k ≤ k') (e : ℤ) (a : ℂ) (w : CP k') : Differentiable ℂ fun x : ArchimedeanContinuousParameter k × ℂ => nC e (a + baseChangeComplexParameter h x.1 w) x.2 :=
  ((RankinSelbergTheory.GodementJacquetArchimedean.differentiable_iC_int e).comp (f := fun x : ArchimedeanContinuousParameter k × ℂ => x.2 + (a + baseChangeComplexParameter h x.1 w))
    (differentiable_snd.add ((differentiable_const _).add (differentiable_baseChangeComplexParameter h w)))).const_mul _
theorem dCz_d (h : k ≤ k') (e : ℤ) (a : ℂ) (w : CP k') : Differentiable ℂ fun x : ArchimedeanContinuousParameter k × ℂ => dC e (a + baseChangeComplexParameter h x.1 w) x.2 :=
  (RankinSelbergTheory.GodementJacquetArchimedean.differentiable_iC_int e).comp (f := fun x : ArchimedeanContinuousParameter k × ℂ => 1 - x.2 - (a + baseChangeComplexParameter h x.1 w))
    (((differentiable_const _).sub differentiable_snd).sub ((differentiable_const _).add (differentiable_baseChangeComplexParameter h w)))
end
theorem asmKey : AsmKey := by
  intro hx nm k k' _ _ s' σ η C tc τ Sg c dS e' t' l r uτ uS aτ iS cI q p
  set K := ∏ᶠ v, c v with hK
  let NG : ArchimedeanContinuousParameter k × ℂ → ℂ := fun x => ∏ w, nC (l w + upL C.le q w) (r w * I + baseChangeComplexParameter C.le x.1 w) x.2
  let DG : ArchimedeanContinuousParameter k × ℂ → ℂ := fun x => ∏ w, dC (l w + upL C.le q w) (r w * I + baseChangeComplexParameter C.le x.1 w) x.2
  have NGd : Differentiable ℂ NG := mprod_d Finset.univ.val fun w => nCz_d C.le _ _ w
  have DGd : Differentiable ℂ DG := mprod_d Finset.univ.val fun w => dCz_d C.le _ _ w
  have DGne : ∀ p : ArchimedeanContinuousParameter k, ∀ᶠ s in codiscrete ℂ, DG (p, s) ≠ 0 := fun p => by
    have a : ∀ᶠ s in codiscrete ℂ, ∀ w, dC (l w + upL C.le q w) (r w * I + baseChangeComplexParameter C.le p w) s ≠ 0 :=
      eventually_all.2 fun w => TotallyRealFunctoriality.Ba.eventually_codiscrete_dC_ne_zero _ _
    filter_upwards [a] with s a
    exact Finset.prod_ne_zero_iff.2 fun w _ => a w
  have qt : ∀ (p : ArchimedeanContinuousParameter k) s, ∏ w, gC (l w + upL C.le q w) (r w * I + baseChangeComplexParameter C.le p w) s = NG (p, s) / DG (p, s) := fun p s => by
    simp only [NG, DG, ← Finset.prod_div_distrib]
    rfl
  let T : ArchimedeanContinuousParameter k × ℂ → ℂ := fun x => gN dS q x.1 x.2 * DG x - K * NG x * gD dS q x.1 x.2
  have Td : Differentiable ℂ T := ((TotallyRealFunctoriality.Ba.differentiable_gN dS q).fun_mul DGd).fun_sub
    (((differentiable_const _).fun_mul NGd).fun_mul (TotallyRealFunctoriality.Ba.differentiable_gD dS q))
  have h1 : ∀ t ∈ {t : (RP k → ℝ) × (CP k → ℝ) | ∃ χ : Hecke k, ArchimedeanWhittakerTheory.UHe χ ∧
      ArchimedeanWhittakerTheory.HasHeckeInfinityType χ q.1 (fun w => t.1 w * Complex.I) q.2 fun w => t.2 w * Complex.I}, ∀ s, T (ip t, s) = 0 := fun t ht s => by
    obtain ⟨χ, uχ, iχ⟩ := ht
    have H := arch_factor_identity_at_infinity_type hx nm C tc τ Sg c dS e' t' l r uτ uS aτ iS cI q (ip t) χ uχ ((nm.1 k χ q (ip t)).2 iχ)
    have E : MeromorphicEq (fun s => T (ip t, s)) fun _ => 0 := by
      filter_upwards [H, TotallyRealFunctoriality.Ba.eventually_gammaDen_ne_zero dS q (ip t), DGne (ip t)] with s h a b
      rw [qt] at h
      field_simp at h
      show gN dS q (ip t) s * DG (ip t, s) - K * NG (ip t, s) * gD dS q (ip t) s = 0
      linear_combination h
    exact congrFun (E.eq_of_cont (Td.continuous.comp (by fun_prop)) continuous_const) s
  have h2 : ∀ s, T (p, s) = 0 := fun s =>
    TotallyRealFunctoriality.Ba.van (fun p => T (p, s)) (Td.comp (by fun_prop)) _ (ArchimedeanWhittakerTheory.HeckeCharacterDensity.heckeInfinityTypeDensity_holds k q.1 q.2) (fun t ht => h1 t ht s) p
  filter_upwards [TotallyRealFunctoriality.Ba.eventually_gammaDen_ne_zero dS q p, DGne p] with s a b
  rw [qt]
  have := h2 s
  simp only [T] at this
  field_simp
  linear_combination this
end GT.H
end
end
