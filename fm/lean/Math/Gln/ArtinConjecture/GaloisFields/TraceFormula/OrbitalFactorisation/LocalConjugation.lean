import Gln.ArtinConjecture.GaloisFields.Statements.Orbits.IdentityOrbitFactorization
import Gln.ArtinConjecture.GaloisFields.Statements.ThetaSystems.StandardConjugation
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
open NumberField MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LocalOrbitalIntegrals
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicHeckeAnalysis.Fg ArtinGalois.PW DworkFamily.St
variable {k : Fld} [NumberField k] [IsCMField k]

theorem fst_mul' (x y : RamanujanSelberg.Ad k) : (x * y).1 = x.1 * y.1 := rfl
theorem snd_mul' (x y : RamanujanSelberg.Ad k) : (x * y).2 = x.2 * y.2 := rfl
theorem fst_sub' (x y : RamanujanSelberg.Ad k) : (x - y).1 = x.1 - y.1 := rfl
theorem snd_sub' (x y : RamanujanSelberg.Ad k) : (x - y).2 = x.2 - y.2 := rfl
theorem fst_add' (x y : RamanujanSelberg.Ad k) : (x + y).1 = x.1 + y.1 := rfl
theorem snd_add' (x y : RamanujanSelberg.Ad k) : (x + y).2 = x.2 + y.2 := rfl
theorem fst_one' : (1 : RamanujanSelberg.Ad k).1 = 1 := rfl
theorem snd_one' : (1 : RamanujanSelberg.Ad k).2 = 1 := rfl
theorem fst_zero' : (0 : RamanujanSelberg.Ad k).1 = 0 := rfl
theorem snd_zero' : (0 : RamanujanSelberg.Ad k).2 = 0 := rfl
theorem ad_ext {x y : RamanujanSelberg.Ad k} (h1 : x.1 = y.1) (h2 : x.2 = y.2) : x = y := Prod.ext h1 h2

theorem cc (hC : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (g : GlobalChoices k) (x : RamanujanSelberg.Ad k) : g.c (g.c x) = x := (hC k g.c g.hc).1 x
theorem cnorm (hC : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (g : GlobalChoices k) (x : RamanujanSelberg.Ad k) (w : RamanujanSelberg.Pl k) :
    ‖(g.c x).2 w‖ = ‖x.2 (conjOf w)‖ := (hC k g.c g.hc).2 x w

theorem fin_zero (hC : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (g : GlobalChoices k) (x : RamanujanSelberg.Ad k) (hx : x.2 = 0) : (g.c x).2 = 0 := by
  apply RestrictedProduct.ext
  intro w
  have := cnorm hC g x w
  rw [hx] at this
  have h0 : ‖(g.c x).2 w‖ = 0 := this.trans norm_zero
  exact norm_eq_zero.mp h0

theorem dep (hC : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (g : GlobalChoices k) (w : RamanujanSelberg.Pl k) (x x' : RamanujanSelberg.Ad k) (h : x.2 (conjOf w) = x'.2 (conjOf w)) :
    (g.c x).2 w = (g.c x').2 w := by
  have := cnorm hC g (x - x') w
  rw [map_sub] at this
  have h2 : (x - x').2 (conjOf w) = 0 := by
    show x.2 (conjOf w) - x'.2 (conjOf w) = 0
    rw [h, sub_self]
  rw [h2, norm_zero] at this
  have h3 : (g.c x - g.c x').2 w = 0 := norm_eq_zero.mp this
  have h4 : (g.c x - g.c x').2 w = (g.c x).2 w - (g.c x').2 w := rfl
  rw [h4] at h3
  exact sub_eq_zero.mp h3

def archimedeanIdempotent : RamanujanSelberg.Ad k := (1, 0)

theorem c_einf_eq_einf (hC : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (g : GlobalChoices k) : g.c (archimedeanIdempotent : RamanujanSelberg.Ad k) = archimedeanIdempotent := by
  set e : RamanujanSelberg.Ad k := archimedeanIdempotent
  have he : (g.c e).2 = 0 := fin_zero hC g e rfl
  have h2 : e * g.c e = g.c e := ad_ext (by rw [fst_mul']; exact one_mul _) (by rw [snd_mul', he]; exact mul_zero _)
  have h1 : g.c e * e = g.c e := by rw [mul_comm]; exact h2
  have h3 := congrArg g.c h1
  rw [map_mul, cc hC g, h2] at h3
  exact h3

theorem inf_zero (hC : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (g : GlobalChoices k) (x : RamanujanSelberg.Ad k) (hx : x.1 = 0) : (g.c x).1 = 0 := by
  set e' : RamanujanSelberg.Ad k := (0, 1)
  have h1 : x * e' = x := ad_ext (by rw [fst_mul', hx]; exact zero_mul _) (by rw [snd_mul']; exact mul_one _)
  have h0 : e' = (1 : RamanujanSelberg.Ad k) - archimedeanIdempotent := ad_ext (by rw [fst_sub']; exact (sub_self _).symm) (by rw [snd_sub']; exact (sub_zero _).symm)
  have h2 : g.c e' = e' := by rw [h0, map_sub, map_one, c_einf_eq_einf hC g]
  have h3 := congrArg g.c h1
  rw [map_mul, h2] at h3
  rw [← h3, fst_mul']
  exact mul_zero _

theorem psi_c (g : GlobalChoices k) (hC : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (x : RamanujanSelberg.Ad k) : g.ψ (g.c x) = (g.ψ x)⁻¹ := by
  have h : g.ψ (x + g.c x) = 1 := g.hψ.2 _ (by rw [map_add, cc hC g, add_comm])
  rw [AddChar.map_add_eq_mul] at h
  exact eq_inv_of_mul_eq_one_right h

theorem singleAdele_snd_self (w : RamanujanSelberg.Pl k) (y : w.adicCompletion k) : (singleTerm₂ w y).2 w = y :=
  RestrictedProduct.single_eq_same _ _ _
theorem singleAdele_snd_of_ne {w w' : RamanujanSelberg.Pl k} (y : w.adicCompletion k) (h : w' ≠ w) : (singleTerm₂ w y).2 w' = 0 :=
  RestrictedProduct.single_eq_of_ne _ y h
theorem singleAdele_fst (w : RamanujanSelberg.Pl k) (y : w.adicCompletion k) : (singleTerm₂ w y).1 = 0 := rfl

def tau (hC : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (g : GlobalChoices k) (w : RamanujanSelberg.Pl k) : (conjOf w).adicCompletion k →+* w.adicCompletion k where
  toFun y := (g.c (singleTerm₂ (conjOf w) y)).2 w
  map_one' := by
    rw [dep hC g w (singleTerm₂ (conjOf w) 1) 1 (by rw [singleAdele_snd_self]; rfl), map_one]; rfl
  map_mul' y y' := by
    show (g.c (singleTerm₂ (conjOf w) (y * y'))).2 w = (g.c (singleTerm₂ (conjOf w) y)).2 w * (g.c (singleTerm₂ (conjOf w) y')).2 w
    rw [dep hC g w (singleTerm₂ (conjOf w) (y * y')) (singleTerm₂ (conjOf w) y * singleTerm₂ (conjOf w) y')
      (by rw [singleAdele_snd_self, snd_mul']; show _ = (singleTerm₂ (conjOf w) y).2 (conjOf w) * (singleTerm₂ (conjOf w) y').2 (conjOf w); rw [singleAdele_snd_self, singleAdele_snd_self]),
      map_mul]; rfl
  map_zero' := by
    show (g.c (singleTerm₂ (conjOf w) 0)).2 w = 0
    rw [dep hC g w (singleTerm₂ (conjOf w) 0) 0 (by rw [singleAdele_snd_self]; rfl), map_zero]; rfl
  map_add' y y' := by
    show (g.c (singleTerm₂ (conjOf w) (y + y'))).2 w = (g.c (singleTerm₂ (conjOf w) y)).2 w + (g.c (singleTerm₂ (conjOf w) y')).2 w
    rw [dep hC g w (singleTerm₂ (conjOf w) (y + y')) (singleTerm₂ (conjOf w) y + singleTerm₂ (conjOf w) y')
      (by rw [singleAdele_snd_self, snd_add']; show _ = (singleTerm₂ (conjOf w) y).2 (conjOf w) + (singleTerm₂ (conjOf w) y').2 (conjOf w); rw [singleAdele_snd_self, singleAdele_snd_self]),
      map_add]; rfl

theorem tau_spec (hC : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (g : GlobalChoices k) (w : RamanujanSelberg.Pl k) (x : RamanujanSelberg.Ad k) :
    (g.c x).2 w = tau hC g w (x.2 (conjOf w)) :=
  dep hC g w x _ (by rw [singleAdele_snd_self])

theorem norm_tau (hC : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (g : GlobalChoices k) (w : RamanujanSelberg.Pl k) (y : (conjOf w).adicCompletion k) :
    ‖tau hC g w y‖ = ‖y‖ := by
  show ‖(g.c (singleTerm₂ (conjOf w) y)).2 w‖ = ‖y‖
  rw [cnorm hC g, singleAdele_snd_self]

theorem cont_tau (hC : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (g : GlobalChoices k) (w : RamanujanSelberg.Pl k) : Continuous (tau hC g w) :=
  (AddMonoidHomClass.isometry_of_norm (tau hC g w) (norm_tau hC g w)).continuous

theorem tau_alg (hC : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (g : GlobalChoices k) (w : RamanujanSelberg.Pl k) (a : k) :
    tau hC g w (algebraMap k _ a) = algebraMap k _ (IsCMField.complexConj k a) := by
  show (g.c (singleTerm₂ (conjOf w) (algebraMap k _ a))).2 w = _
  rw [dep hC g w _ (algebraMap k (RamanujanSelberg.Ad k) a) (by rw [singleAdele_snd_self]; rfl), g.hc.2 a]
  rfl

open NumberField.InfinitePlace.Completion in
abbrev ew (w : InfinitePlace k) : w.Completion ≃+* ℂ := ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)

theorem infinitePlaceEmbedding_continuous (w : InfinitePlace k) : Continuous (ew w) :=
  (NumberField.InfinitePlace.Completion.isometry_extensionEmbedding w).continuous

theorem ew_algebraMap_eq_embedding (w : InfinitePlace k) (a : k) : ew w (algebraMap k (InfiniteAdeleRing k) a w) = w.embedding a := by
  simp [ew]

def adeleOfInfinite (y : InfiniteAdeleRing k) : RamanujanSelberg.Ad k := (y, 0)

theorem adeleOfInfinite_algebraMap (a : k) : adeleOfInfinite (algebraMap k (InfiniteAdeleRing k) a) = algebraMap k (RamanujanSelberg.Ad k) a * archimedeanIdempotent := by
  refine ad_ext ?_ ?_
  · rw [fst_mul']
    show _ = _ * 1
    rw [mul_one]; funext v; simp [adeleOfInfinite]
  · rw [snd_mul']; show (0 : IsDedekindDomain.FiniteAdeleRing (𝓞 k) k) = _ * 0; rw [mul_zero]

theorem c_inf (hC : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (g : GlobalChoices k) (y : InfiniteAdeleRing k) :
    g.c (adeleOfInfinite y) = adeleOfInfinite (fun w => (ew w).symm ((starRingEnd ℂ) (ew w (y w)))) := by
  refine ad_ext ?_ (fin_zero hC g _ rfl)
  funext w
  apply (ew w).injective
  show _ = ew w ((ew w).symm ((starRingEnd ℂ) (ew w (y w))))
  rw [RingEquiv.apply_symm_apply]
  let F : InfiniteAdeleRing k → ℂ := fun y => ew w ((g.c (adeleOfInfinite y)).1 w)
  let G : InfiniteAdeleRing k → ℂ := fun y => (starRingEnd ℂ) (ew w (y w))
  have hF : Continuous F := (infinitePlaceEmbedding_continuous w).comp ((continuous_apply w).comp
    (continuous_fst.comp (g.hc.1.comp (show Continuous (adeleOfInfinite : InfiniteAdeleRing k → RamanujanSelberg.Ad k) from
      Continuous.prodMk continuous_id continuous_const))))
  have hG : Continuous G := Complex.continuous_conj.comp ((infinitePlaceEmbedding_continuous w).comp (continuous_apply w))
  have hFG : F ∘ algebraMap k (InfiniteAdeleRing k) = G ∘ algebraMap k (InfiniteAdeleRing k) := by
    funext a
    simp only [Function.comp, F, G]
    rw [adeleOfInfinite_algebraMap, map_mul, c_einf_eq_einf hC g, g.hc.2 a, ew_algebraMap_eq_embedding]
    show ew w ((algebraMap k (RamanujanSelberg.Ad k) (IsCMField.complexConj k a)).1 w * 1) = _
    rw [mul_one]
    show ew w (algebraMap k (InfiniteAdeleRing k) (IsCMField.complexConj k a) w) = _
    rw [ew_algebraMap_eq_embedding]
    exact IsCMField.complexEmbedding_complexConj (K := k) w.embedding a
  exact congrFun ((InfiniteAdeleRing.denseRange_algebraMap (K := k)).equalizer hF hG hFG) y

theorem inert_loc (hC : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (g : GlobalChoices k) (w : RamanujanSelberg.Pl k) (hw : conjOf w = w)
    (σ : w.adicCompletion k → w.adicCompletion k) (hσ : Continuous σ)
    (hσa : ∀ a : k, σ (algebraMap k _ a) = algebraMap k _ (IsCMField.complexConj k a)) (x : RamanujanSelberg.Ad k) :
    (g.c x).2 w = σ (x.2 w) := by
  let s' : w.adicCompletion k → w.adicCompletion k := fun y => (g.c (singleTerm₂ w y)).2 w
  have hs : ∀ x : RamanujanSelberg.Ad k, (g.c x).2 w = s' (x.2 w) := fun x =>
    dep hC g w x (singleTerm₂ w (x.2 w)) (by rw [hw, singleAdele_snd_self])
  have hiso : Isometry s' := by
    refine Isometry.of_dist_eq fun y y' => ?_
    rw [dist_eq_norm, dist_eq_norm]
    have : s' y - s' y' = (g.c (singleTerm₂ w y - singleTerm₂ w y')).2 w := by
      rw [map_sub, snd_sub']; rfl
    rw [this, cnorm hC g, snd_sub', hw]
    show ‖(singleTerm₂ w y).2 w - (singleTerm₂ w y').2 w‖ = _
    rw [singleAdele_snd_self, singleAdele_snd_self]
  have ha : ∀ a : k, s' (algebraMap k _ a) = algebraMap k _ (IsCMField.complexConj k a) := fun a => by
    show (g.c (singleTerm₂ w (algebraMap k _ a))).2 w = _
    rw [dep hC g w _ (algebraMap k (RamanujanSelberg.Ad k) a) (by rw [hw, singleAdele_snd_self]; rfl), g.hc.2 a]
    rfl
  have heq : s' = σ := (IsDedekindDomain.HeightOneSpectrum.denseRange_algebraMap (K := k) (v := w)).equalizer
    hiso.continuous hσ (funext fun a => by simp only [Function.comp]; rw [ha, hσa])
  rw [hs, heq]

theorem conjLoc : ConjLoc := by
  intro hC k _ _ g
  refine ⟨fun y => c_inf hC g y, fun x hx => inf_zero hC g x hx,
    fun w => ⟨tau hC g w, cont_tau hC g w, norm_tau hC g w, tau_alg hC g w, tau_spec hC g w⟩, ?_, psi_c g hC⟩
  intro v h x
  have hw : (g.Qi v h).w = v.1 := (g.hi v h).1
  have hc : conjOf (g.Qi v h).w = (g.Qi v h).w := by
    rw [hw]; by_contra hne; exact h hne
  refine inert_loc hC g (g.Qi v h).w hc (g.Qi v h).σ (g.Qi v h).cont (fun a => ?_) x
  rw [(g.Qi v h).ext a, g.hG a]

end ArtinGaloisProofs.LocalOrbitalIntegrals
