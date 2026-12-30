import Gln.Functoriality.Icosahedral.InfinitePlaces.Defs
open NumberField Complex Filter
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace IcosahedralArtin.ArtinArchimedeanExactness.TwistedArchGammaFactor
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicTensorProduct BaseChangeAndInduction
open TotallyRealFunctoriality CM TotallyRealFunctoriality.RealPlaceInduction
open TotallyRealFunctoriality.Rx (G tn gW)
theorem shift {f g : ℂ → ℂ} (h : Rx.IsProportional₂ f g) (c : ℂ) : Rx.IsProportional₂ (fun s => f (s + c)) fun s => g (s + c) :=
  let ⟨a, a0, e⟩ := h; ⟨a, a0, e.shift c⟩
theorem complexFactor_neg_conj (P : ComplexParameter₃) (l : ℤ) : Rx.IsProportional₂ (H P (-l)) (H (cjC P) l) := by
  refine (Rx.IsProportional₂.mprod P fun a _ => (isProportional_complexGamma_Kc (a.1 + -l) a.2).trans
    ((Rx.IsProportional₂.of_eq fun s => ?_).trans (IsProportional.symm (isProportional_complexGamma_Kc (-a.1 + l) a.2)))).trans (Rx.IsProportional₂.of_eq fun s => ?_)
  · rw [show (a.1 + -l).natAbs = (-a.1 + l).natAbs by omega]
  · simp only [H, cjC, Multiset.map_map, Function.comp_def]
theorem H_sum {ι : Type} (T : Finset ι) (f : ι → ComplexParameter₃) (l s) : H (∑ i ∈ T, f i) l s = ∏ i ∈ T, H (f i) l s :=
  H_bind T.val f l s
section
variable {K : Type} [Field K] [NumberField K] {n m : ℕ}
def twistDatum (e : Ba.InducedArchimedeanData K m) (q : RP K → ℕ) (p : RP K → ℂ) (l : CP K → ℤ) (z : CP K → ℂ) : Ba.InducedArchimedeanData K m :=
  ⟨fun w i => e.e w i + q w, fun w i => e.u w i + p w, fun w i => e.l w i + l w, fun w i => e.z w i + z w⟩
theorem gammaFactor_twistDatum_eq_prod (d : Ba.InducedArchimedeanData K n) (e : Ba.InducedArchimedeanData K m) (q p l z) (s : ℂ) : gD d (twistDatum e q p l z) s =
    (∏ w, G (tn (Rx.chM d w) (Rx.chM e w)) (q w) (s + p w)) * ∏ w, H (tensorComplexParameter (chK d w) (chK e w)) (l w) (s + z w) := by
  simp only [gD, gP, twistDatum, tn, tensorComplexParameter, Rx.G_bind, H_bind, Rx.chM, chK, Multiset.map_map, Function.comp_def]
  simp only [Rx.G, H, Multiset.map_map, Function.comp_def, ← add_assoc, realGamma_add_shift, complexGamma_add_shift, Prod.mk_add_mk]
  simp only [← realGamma_add_shift, ← complexGamma_add_shift]
  rfl
end
variable {F K : Fld} [NumberField F] [NumberField K] (h : F ≤ K)
def vReal (w : RP K) : RP F := ⟨w.1.comap (incl h), w.2.comap _⟩
def embeddingBelowComplexPlace (w : CP K) : F →+* ℂ := w.1.embedding.comp (incl h)
theorem mk_emb (w : CP K) : InfinitePlace.mk (embeddingBelowComplexPlace h w) = w.1.comap (incl h) := by
  rw [embeddingBelowComplexPlace, ← InfinitePlace.comap_mk, InfinitePlace.mk_embedding]
theorem emb_re {w : CP K} {v : RP F} (e : w.1.comap (incl h) = v.1) : embeddingBelowComplexPlace h w = v.1.embedding := by
  have := (mk_emb h w).trans e
  rw [← this]
  exact (InfinitePlace.embedding_mk_eq_of_isReal (InfinitePlace.isReal_mk_iff.1 (this ▸ v.2))).symm
theorem emb_co {w : CP K} {v : CP F} (e : w.1.comap (incl h) = v.1) :
    embeddingBelowComplexPlace h w = v.1.embedding ∨ embeddingBelowComplexPlace h w = conjugation₂ v.1.embedding := by
  have := (mk_emb h w).trans e
  rcases InfinitePlace.mk_eq_iff.1 (this.trans v.1.mk_embedding.symm) with a | a
  · exact .inl a
  · exact .inr (by rw [← a]; exact (embeddingConj_embeddingConj _).symm)
def pullbackWeight (l : CP F → ℤ) (w : CP K) : ℤ := embeddingCases (fun _ => 0) l (fun v => -l v) (embeddingBelowComplexPlace h w)
def pullbackExponent (p : RP F → ℂ) (p' : CP F → ℂ) (w : CP K) : ℂ := embeddingCases p p' p' (embeddingBelowComplexPlace h w)
theorem induced_heckeCharCompNorm₂ (χ : Hecke F) (q : RP F → ℕ) (p : RP F → ℂ) (l : CP F → ℤ) (p' : CP F → ℂ) (i : ArchimedeanWhittakerTheory.HasHeckeInfinityType χ q p l p') :
    RankinSelbergTheory.Ind (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h χ).cusp (fun w _ => q (vReal h w)) (fun w _ => p (vReal h w)) (fun w _ => pullbackWeight h l w)
      fun w _ => pullbackExponent h p p' w := by
  let _ := (incl h).toAlgebra
  refine ind_of _ _ _ _ _ (fun w y => ?_) fun w y => ?_
  · exact (congrArg (fun z => (χ.χ z : ℂ)) (AutomorphicRepresentationsGL.relativeIdeleNorm_realInclusion w (vReal h w) rfl y)).trans (ArchimedeanWhittakerTheory.CuspWhittakerInjectivity.re_eq i _ y)
  · rw [LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm_complex_component₂, pullbackWeight, pullbackExponent, embeddingBelowComplexPlace]
    rcases emb_tri (w.1.embedding.comp (incl h)) with ⟨v, e⟩ | ⟨v, e⟩ | ⟨v, e⟩ <;> rw [e, AutomorphicRepresentationsGL.iE]
    · rw [embeddingCases_real, embeddingCases_real, embeddingCases_real, ← AutomorphicRepresentationsGL.re_eq, ArchimedeanWhittakerTheory.CuspWhittakerInjectivity.re_eq i]
      exact LocalCoefficients.BaseChangeRankOne.chR_normSq_eq_chC _ _ y
    · rw [embeddingCases_complex, embeddingCases_complex, embeddingCases_complex, ← AutomorphicRepresentationsGL.co_eq, ArchimedeanWhittakerTheory.CuspWhittakerInjectivity.co_eq i]
    · rw [embeddingCases_conj, embeddingCases_conj, embeddingCases_conj, ← AutomorphicRepresentationsGL.co_eq, ArchimedeanWhittakerTheory.CuspWhittakerInjectivity.co_eq i, unitsConj_val, Loc.chC_conj _ _ y.ne_zero]
theorem prod_complexPlaces_fiberwise (f : CP K → ℂ) : ∏ w, f w = (∏ v : RP F, ∏ w : CP K with w.1.comap (incl h) = v.1, f w) *
    ∏ v : CP F, ∏ w : CP K with w.1.comap (incl h) = v.1, f w := by
  rw [← Finset.prod_fiberwise Finset.univ (fun w : CP K => w.1.comap (incl h)), InfinitePlace.prod_eq_prod_mul_prod]
  congr 1 <;> exact Finset.prod_congr (Finset.ext fun _ => by simp) fun v _ => by congr
theorem prod_realPlaces_fiberwise (f : RP F → RP K → ℂ) : ∏ w, f (vReal h w) w = ∏ v : RP F, ∏ w : RP K with w.1.comap (incl h) = v.1, f v w := by
  rw [← Finset.prod_fiberwise Finset.univ (vReal h)]
  refine Finset.prod_congr rfl fun v _ => Finset.prod_congr (Finset.filter_congr fun w _ => Subtype.ext_iff) fun w m => ?_
  rw [show vReal h w = v from Subtype.ext (Finset.mem_filter.1 m).2]
def topE (v : CP F) (w : CP K) : K →+* ℂ := if embeddingBelowComplexPlace h w = v.1.embedding then w.1.embedding else conjugation₂ w.1.embedding
theorem mk_top (v : CP F) (w : CP K) : InfinitePlace.mk (topE h v w) = w.1 := by
  unfold topE
  split_ifs
  · exact w.1.mk_embedding
  · rw [mk_embeddingConj, w.1.mk_embedding]
theorem top_comp {v : CP F} {w : CP K} (e : w.1.comap (incl h) = v.1) : (topE h v w).comp (incl h) = v.1.embedding := by
  unfold topE
  split_ifs with a
  · exact a
  · show conjugation₂ (embeddingBelowComplexPlace h w) = _
    rw [(emb_co h e).resolve_left a, embeddingConj_embeddingConj]
theorem reidx (v : CP F) (f : (K →+* ℂ) → ℂ) : ∏ w : CP K with w.1.comap (incl h) = v.1, f (topE h v w) =
    ∏ t : K →+* ℂ with t.comp (incl h) = v.1.embedding, f t := by
  refine Finset.prod_bij (fun w _ => topE h v w) (fun w m => ?_) (fun w _ w' _ e => ?_) (fun t m => ?_) fun _ _ => rfl
  · simpa using top_comp h (Finset.mem_filter.1 m).2
  · exact Subtype.ext (by rw [← mk_top h v w, e, mk_top])
  · have e := (Finset.mem_filter.1 m).2
    have c : (InfinitePlace.mk t).comap (incl h) = v.1 := by rw [InfinitePlace.comap_mk, e, v.1.mk_embedding]
    rcases emb_tri t with ⟨w, a⟩ | ⟨w, a⟩ | ⟨w, a⟩
    · rw [a, w.1.mk_embedding] at c
      exact absurd c (rc_ne (vReal h w) v)
    · rw [a, w.1.mk_embedding] at c
      refine ⟨w, by simpa using c, ?_⟩
      rw [topE, if_pos (by rw [embeddingBelowComplexPlace, ← a, e]), a]
    · rw [a, mk_embeddingConj, w.1.mk_embedding] at c
      refine ⟨w, by simpa using c, ?_⟩
      rw [topE, if_neg, a]
      intro b
      rw [a] at e
      exact embeddingConj_complex_ne v (by rw [← b]; exact e.trans b.symm)
theorem loc_co (h5 : W5) {n m : ℕ} (π : Cusp K (Fin n)) (σ : Cusp K (Fin m)) (l : CP F → ℤ) (p : RP F → ℂ) (p' : CP F → ℂ)
    {v : CP F} {w : CP K} (e : w.1.comap (incl h) = v.1) :
    Rx.IsProportional₂ (fun s => H (tensorComplexParameter (π.parC w) (σ.parC w)) (pullbackWeight h l w) (s + pullbackExponent h p p' w))
      fun s => H (tensorComplexParameter (π.parameterAtEmbedding (topE h v w)) (σ.parameterAtEmbedding (topE h v w))) (l v) (s + p' v) := by
  by_cases a : embeddingBelowComplexPlace h w = v.1.embedding
  · rw [topE, if_pos a, pullbackWeight, pullbackExponent, a, embeddingParam_eq_embeddingCases, embeddingParam_eq_embeddingCases]
    simp only [embeddingCases_complex]
    exact Rx.IsProportional₂.of_eq fun _ => rfl
  · rw [topE, if_neg a, pullbackWeight, pullbackExponent, (emb_co h e).resolve_left a, embeddingParam_eq_embeddingCases, embeddingParam_eq_embeddingCases]
    simp only [embeddingCases_conj]
    have := shift (complexFactor_neg_conj (tensorComplexParameter (π.parC w) (σ.parC w)) (l v)) (p' v)
    rw [h5.2] at this
    exact this
end IcosahedralArtin.ArtinArchimedeanExactness.TwistedArchGammaFactor
namespace IcosahedralArtin.ArtinArchimedeanExactness
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicTensorProduct BaseChangeAndInduction
open TotallyRealFunctoriality CM TotallyRealFunctoriality.RealPlaceInduction TwistedArchGammaFactor
theorem gLoc (h5 : W5) : ArchimedeanGammaRegrouping := by
  intro k _ r χ q p l p' i
  obtain ⟨d, hd, dM, dC⟩ := ind_all r.a.f
  obtain ⟨e, he, eM, eC⟩ := ind_all r.b.f
  refine ⟨d, twistDatum e _ _ _ _, hd, RankinSelbergTheory.CuspFormTwists.ind_tw he (TwistedArchGammaFactor.induced_heckeCharCompNorm₂ r.le χ _ p l p' i), ?_⟩
  have A : Rx.IsProportional₂ (fun s => ∏ w, Rx.G (Rx.tn (Rx.chM d w) (Rx.chM e w)) (q (vReal r.le w)).toNat (s + p (vReal r.le w)))
      fun s => ∏ w, Rx.gW (tensorRealParameter (r.a.f.parR w) (r.b.f.parR w)) (q (vReal r.le w)) (s + p (vReal r.le w)) :=
    IsProportional.finprod _ fun w _ => by
      obtain ⟨M, m1, m2⟩ := dM w
      obtain ⟨M', m1', m2'⟩ := eM w
      rw [m2, m2', ← m1, ← m1']
      exact shift (Rx.isProportional_tensor_signedBlocks M M' _) _
  have B : Rx.IsProportional₂ (fun s => ∏ v : RP k, ∏ w : CP r.K with w.1.comap (incl r.le) = v.1,
        H (tensorComplexParameter (r.a.f.parC w) (r.b.f.parC w)) (pullbackWeight r.le l w) (s + pullbackExponent r.le p p' w))
      fun s => ∏ v : RP k, ∏ w : CP r.K with w.1.comap (incl r.le) = v.1,
        Rx.gW (weilInductionComplexReal (tensorComplexParameter (r.a.f.parC w) (r.b.f.parC w))) (q v) (s + p v) :=
    IsProportional.finprod _ fun v _ => IsProportional.finprod _ fun w m => by
      rw [pullbackWeight, pullbackExponent, emb_re r.le (Finset.mem_filter.1 m).2, embeddingCases_real, embeddingCases_real]
      have := H_ind (tensorComplexParameter (r.a.f.parC w) (r.b.f.parC w)) 0 (q v)
      rw [shift_param_zero] at this
      exact shift this _
  have C := IsProportional.finprod (Finset.univ : Finset (CP k)) fun v _ =>
    IsProportional.finprod (Finset.univ.filter fun w : CP r.K => w.1.comap (incl r.le) = v.1) fun w m =>
      loc_co r.le h5 r.a.f r.b.f l p p' (Finset.mem_filter.1 m).2
  refine (Rx.IsProportional₂.of_eq fun s => ?_).trans ((A.mul (B.mul C)).trans (Rx.IsProportional₂.of_eq fun s => ?_))
  · rw [gammaFactor_twistDatum_eq_prod, prod_complexPlaces_fiberwise r.le]
    simp only [dC, eC]
  · rw [prod_realPlaces_fiberwise r.le fun v w => Rx.gW (tensorRealParameter (r.a.f.parR w) (r.b.f.parR w)) (q v) (s + p v), ← mul_assoc, ← Finset.prod_mul_distrib]
    simp only [PhR, ComplexParameterAt, Rx.gW_add_eq_mul, gW_sum_eq_prod, H_sum]
    congr 1
    exact Finset.prod_congr rfl fun v _ => reidx r.le v fun t => H (tensorComplexParameter (r.a.f.parameterAtEmbedding t) (r.b.f.parameterAtEmbedding t)) (l v) (s + p' v)
end IcosahedralArtin.ArtinArchimedeanExactness
end
