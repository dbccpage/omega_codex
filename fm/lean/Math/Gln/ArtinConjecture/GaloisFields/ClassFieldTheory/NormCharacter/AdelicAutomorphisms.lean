import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.NormCharacter.IdeleModels
import Gln.Functoriality.SmallRank.AutomorphicForms.BaseChangeGL1.NormLift
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated

open NumberField IsDedekindDomain ArtinGalois.AutZ Filter Topology
open scoped Classical
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace ArtinGaloisProofs.CharacterNormComposite

variable {K : Type} [Field K] [NumberField K]

theorem preconnectedSpace_infiniteAdele : PreconnectedSpace (InfiniteAdeles₂ K) := by
  have : ∀ v : InfinitePlace K, PreconnectedSpace v.Completion := fun v => by
    rcases v.isReal_or_isComplex with h | h
    · exact (InfinitePlace.Completion.isometryEquivRealOfIsReal h).symm.surjective.denseRange.preconnectedSpace
        (InfinitePlace.Completion.isometryEquivRealOfIsReal h).symm.continuous
    · exact (InfinitePlace.Completion.isometryEquivComplexOfIsComplex h).symm.surjective.denseRange.preconnectedSpace
        (InfinitePlace.Completion.isometryEquivComplexOfIsComplex h).symm.continuous
  exact inferInstanceAs (PreconnectedSpace ((v : InfinitePlace K) → v.Completion))

theorem apply_eq_of_continuous_ai_af {f : InfiniteAdeles₂ K → FiniteAdeles₇ K} (hf : Continuous f) (a b : InfiniteAdeles₂ K) : f a = f b :=
  AutomorphicRepresentationsGL.ext_ev fun v => by
    have := preconnectedSpace_infiniteAdele (K := K)
    exact (isPreconnected_univ.image _ ((AutomorphicRepresentationsGL.ev_cont v).comp hf).continuousOn).subsingleton ⟨a, trivial, rfl⟩ ⟨b, trivial, rfl⟩

theorem cpt_zero {S : AddSubgroup ℂ} (h : Bornology.IsBounded (S : Set ℂ)) {z : ℂ} (hz : z ∈ S) : z = 0 := by
  obtain ⟨C, hC⟩ := h.exists_norm_le
  by_contra n
  obtain ⟨m, hm⟩ := exists_nat_gt (C / ‖z‖)
  have h2 := hC _ (S.nsmul_mem hz m)
  rw [nsmul_eq_mul, norm_mul, Complex.norm_natCast] at h2
  rw [div_lt_iff₀ (norm_pos_iff.2 n)] at hm
  linarith

theorem finiteAdele_to_complex_eq_zero {f : FiniteAdeles₇ K → ℂ} (hf : Continuous f) (ha : ∀ x y, f (x + y) = f x + f y)
    (hm : ∀ x y, f (x * y) = f x * f y) (x : FiniteAdeles₇ K) : f x = 0 := by
  have f1 : f 1 = 0 := by
    let g : FiniteAdeles₇ K →+ ℂ := AddMonoidHom.mk' f ha
    refine cpt_zero (S := (AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ K).toAddSubgroup.map g) ?_ ⟨1, one_mem (AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ K), rfl⟩
    exact (AutomorphicRepresentationsGL.isCompact_integralFiniteAdeles₄.image hf).isBounded
  rw [← mul_one x, hm, f1, mul_zero]

theorem toIdeleModel_map_adelicExtension {c : K ≃+* K} {i : RamanujanSelberg.Ad K ≃+* RamanujanSelberg.Ad K} (h : AdExt c i) (z : (RamanujanSelberg.Ad K)ˣ) :
    toI K (Units.map i.toRingHom.toMonoidHom z) = AutomorphicRepresentationsGL.cjI c (toI K z) := by
  let p1 : InfiniteAdeles₂ K × FiniteAdeles₇ K → RamanujanSelberg.Ad K := id
  have cp1 : Continuous p1 := continuous_id
  have b0 : ∀ (σ : Emb K) (b : FiniteAdeles₇ K), infiniteAdeleEmbedding σ (i (p1 (0, b))).1 = 0 := fun σ =>
    finiteAdele_to_complex_eq_zero ((continuous_infiniteAdeleEmbedding σ).comp (continuous_fst.comp (h.1.comp (cp1.comp (continuous_const.prodMk continuous_id)))))
      (fun x y => by
        rw [show p1 ((0 : InfiniteAdeles₂ K), x + y) = p1 (0, x) + p1 (0, y) from Prod.ext (add_zero (0 : InfiniteAdeles₂ K)).symm rfl, map_add]
        exact map_add (infiniteAdeleEmbedding σ) _ _)
      (fun x y => by
        rw [show p1 ((0 : InfiniteAdeles₂ K), x * y) = p1 (0, x) * p1 (0, y) from Prod.ext (mul_zero (0 : InfiniteAdeles₂ K)).symm rfl, map_mul]
        exact map_mul (infiniteAdeleEmbedding σ) _ _)
  have a0 : ∀ a : InfiniteAdeles₂ K, (i (p1 (a, 0))).2 = 0 := fun a => by
    exact (apply_eq_of_continuous_ai_af (continuous_snd.comp (h.1.comp (cp1.comp (continuous_id.prodMk continuous_const)))) a 0).trans
      (congrArg Prod.snd (map_zero i))
  have spl : ∀ w : RamanujanSelberg.Ad K, i w = i (p1 (w.1, 0)) + i (p1 (0, w.2)) := fun w => by
    rw [← map_add]
    exact congrArg i (Prod.ext (add_zero w.1).symm (zero_add w.2).symm)
  have inf : ∀ (σ : Emb K) (w : RamanujanSelberg.Ad K), infiniteAdeleEmbedding σ (i w).1 = infiniteAdeleEmbedding σ (i (p1 (w.1, 0))).1 := fun σ w => by
    rw [spl w]
    exact (map_add (infiniteAdeleEmbedding σ) _ _).trans (by rw [b0]; exact add_zero _)
  have fin : ∀ w : RamanujanSelberg.Ad K, (i w).2 = (i (p1 (0, w.2))).2 := fun w => by
    rw [spl w]
    show (i (p1 (w.1, 0))).2 + _ = _
    rw [a0, zero_add]
  refine AutomorphicRepresentationsGL.idele_ext_embeddingComponent (fun σ => Units.ext ?_) (Units.ext ?_)
  · rw [embeddingComponent_toIdeleModel, LocalCoefficients.BaseChangeRankOne.ecp_cjI_eq_ecp_comp, embeddingComponent_toIdeleModel]
    show infiniteAdeleEmbedding σ (i (z : RamanujanSelberg.Ad K)).1 = infiniteAdeleEmbedding _ (z : RamanujanSelberg.Ad K).1
    rw [inf]
    refine congrFun ((InfiniteAdeleRing.denseRange_algebraMap K).equalizer
      (g := fun a => infiniteAdeleEmbedding σ (i (p1 (a, 0))).1) (h := fun a => infiniteAdeleEmbedding (σ.comp c.toRingHom) a)
      ((continuous_infiniteAdeleEmbedding σ).comp (continuous_fst.comp (h.1.comp (cp1.comp (continuous_id.prodMk continuous_const)))))
      (continuous_infiniteAdeleEmbedding _) (funext fun x => ?_)) _
    show infiniteAdeleEmbedding σ (i (p1 (algebraMap K (InfiniteAdeles₂ K) x, 0))).1 = infiniteAdeleEmbedding _ (algebraMap K (InfiniteAdeles₂ K) x)
    rw [infiniteAdeleEmbedding_algebraMap, show algebraMap K (InfiniteAdeles₂ K) x = (algebraMap K (RamanujanSelberg.Ad K) x).1 from rfl, ← inf, h.2]
    exact infiniteAdeleEmbedding_algebraMap σ (c x)
  · show (i (z : RamanujanSelberg.Ad K)).2 = AutomorphicRepresentationsGL.afH c (z : RamanujanSelberg.Ad K).2
    rw [fin]
    refine congrFun (AutomorphicRepresentationsGL.ring_ext (f := fun b => (i (p1 (0, b))).2) (f' := fun b => AutomorphicRepresentationsGL.afH c b)
      (continuous_snd.comp (h.1.comp (cp1.comp (continuous_const.prodMk continuous_id)))) AutomorphicRepresentationsGL.continuous_finiteAdeleTransport fun x => ?_) _
    show (i (p1 (0, algebraMap K (FiniteAdeles₇ K) x))).2 = _
    rw [show algebraMap K (FiniteAdeles₇ K) x = (algebraMap K (RamanujanSelberg.Ad K) x).2 from rfl, ← fin, h.2]
    exact (AutomorphicRepresentationsGL.finiteAdeleTransport_algebraMap x).symm

def infMap (hc : ∀ v : InfinitePlace K, v.IsComplex) (c : K ≃+* K) : InfiniteAdeles₂ K →+* InfiniteAdeles₂ K :=
  RingHom.pi fun v => (InfinitePlace.Completion.ringEquivComplexOfIsComplex (hc v)).symm.toRingHom.comp
    (infiniteAdeleEmbedding (v.embedding.comp c.toRingHom))

theorem infMap_cont (hc : ∀ v : InfinitePlace K, v.IsComplex) (c : K ≃+* K) : Continuous (infMap hc c) :=
  continuous_pi fun v => (InfinitePlace.Completion.isometryEquivComplexOfIsComplex (hc v)).symm.continuous.comp
    (continuous_infiniteAdeleEmbedding _)

theorem infMap_alg (hc : ∀ v : InfinitePlace K, v.IsComplex) (c : K ≃+* K) (x : K) :
    infMap hc c (algebraMap K (InfiniteAdeles₂ K) x) = algebraMap K (InfiniteAdeles₂ K) (c x) := by
  refine funext fun v => ?_
  show (InfinitePlace.Completion.ringEquivComplexOfIsComplex (hc v)).symm (infiniteAdeleEmbedding _ _) = _
  rw [RingEquiv.symm_apply_eq, infiniteAdeleEmbedding_algebraMap]
  exact (InfinitePlace.Completion.extensionEmbedding_coe _ _).symm

theorem adExt_exists (hc : ∀ v : InfinitePlace K, v.IsComplex) (c : K ≃+* K) (c2 : ∀ x, c (c x) = x) :
    ∃ i, AdExt c i := by
  have i2 : ∀ a, infMap hc c (infMap hc c a) = a := fun a => funext fun v =>
    congrFun ((InfiniteAdeleRing.denseRange_algebraMap K).equalizer
      (g := fun a => infMap hc c (infMap hc c a) v) (h := fun a => a v)
      ((continuous_apply v).comp ((infMap_cont hc c).comp (infMap_cont hc c))) (continuous_apply v)
      (funext fun x => by simp [infMap_alg, c2])) a
  have f2 : ∀ a, AutomorphicRepresentationsGL.afH c (AutomorphicRepresentationsGL.afH c a) = a := fun a =>
    congrFun (AutomorphicRepresentationsGL.ring_ext (AutomorphicRepresentationsGL.continuous_finiteAdeleTransport.comp AutomorphicRepresentationsGL.continuous_finiteAdeleTransport) continuous_id fun x => by simp [AutomorphicRepresentationsGL.finiteAdeleTransport_algebraMap, c2]) a
  let g : RamanujanSelberg.Ad K →+* RamanujanSelberg.Ad K := RingHom.prodMap (infMap hc c) (AutomorphicRepresentationsGL.afH c)
  have g2 : g.comp g = RingHom.id _ := RingHom.ext fun a => Prod.ext (i2 a.1) (f2 a.2)
  refine ⟨RingEquiv.ofRingHom g g g2 g2, ?_, fun x => ?_⟩
  · exact ((infMap_cont hc c).comp continuous_fst).prodMk (AutomorphicRepresentationsGL.continuous_finiteAdeleTransport.comp continuous_snd)
  · exact Prod.ext (infMap_alg hc c x) (AutomorphicRepresentationsGL.finiteAdeleTransport_algebraMap x)

def ideleAbsCharacter (K : Type) [Field K] [NumberField K] : AutomorphicRepresentationsGL.IdeleGroup₃ K →* ℂˣ :=
  (Units.map Complex.ofRealHom.toMonoidHom).comp
    ({ toFun := AutomorphicRepresentationsGL.abI, map_one' := AutomorphicRepresentationsGL.ideleNorm_one₂, map_mul' := AutomorphicRepresentationsGL.ideleNorm_mul₃ } : AutomorphicRepresentationsGL.IdeleGroup₃ K →* ℝ).toHomUnits

theorem ideleAbsCharacter_val (x : AutomorphicRepresentationsGL.IdeleGroup₃ K) : (ideleAbsCharacter K x : ℂ) = (AutomorphicRepresentationsGL.abI x : ℝ) := rfl

theorem continuous_ideleAbsCharacter : Continuous (ideleAbsCharacter K) := by
  refine Units.continuous_iff.2 ⟨Complex.continuous_ofReal.comp AutomorphicRepresentationsGL.continuous_ideleNorm₃, ?_⟩
  refine ((Complex.continuous_ofReal.comp AutomorphicRepresentationsGL.continuous_ideleNorm₃).inv₀ fun x => ?_).congr fun x =>
    (Units.val_inv_eq_inv_val (ideleAbsCharacter K x)).symm
  exact Complex.ofReal_ne_zero.2 (AutomorphicRepresentationsGL.ideleNorm_pos₂ x).ne'

theorem prod_emb (hc : ∀ v : InfinitePlace K, v.IsComplex) (x : AutomorphicRepresentationsGL.IdeleGroup₃ K) (h : x.2 = 1) :
    (∏ σ : Emb K, (AutomorphicRepresentationsGL.embeddingComponent x σ : ℂ)) = (AutomorphicRepresentationsGL.abI x : ℝ) := by
  have : IsEmpty (AutomorphicRepresentationsGL.RP K) := ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.2 (hc w.1) w.2⟩
  have e : AutomorphicRepresentationsGL.abI x = ∏ w : AutomorphicRepresentationsGL.CP K, ‖(x.1.2 w : ℂ)‖ ^ 2 := by
    rw [AutomorphicRepresentationsGL.ideleNorm_eq_prod, h]
    simp [AutomorphicRepresentationsGL.finiteIdelicNorm_one]
  rw [e]
  push_cast
  have f : ∀ w : AutomorphicRepresentationsGL.CP K, ((‖(x.1.2 w : ℂ)‖ : ℂ)) ^ 2 = (x.1.2 w : ℂ) * starRingEnd ℂ (x.1.2 w : ℂ) :=
    fun w => (Complex.mul_conj' _).symm
  simp only [f]
  let m : Emb K → AutomorphicRepresentationsGL.CP K := fun σ => ⟨InfinitePlace.mk σ, hc _⟩
  rw [← Finset.prod_fiberwise Finset.univ m]
  refine Finset.prod_congr rfl fun w _ => ?_
  have hne : w.1.embedding ≠ ComplexEmbedding.conjugate w.1.embedding := fun e =>
    InfinitePlace.isComplex_iff.1 w.2 (ComplexEmbedding.isReal_iff.2 e.symm)
  have hs : Finset.filter (fun σ => m σ = w) Finset.univ
      = {w.1.embedding, ComplexEmbedding.conjugate w.1.embedding} := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    show (⟨InfinitePlace.mk σ, _⟩ : AutomorphicRepresentationsGL.CP K) = w ↔ _
    rw [Subtype.ext_iff]
    show InfinitePlace.mk σ = w.1 ↔ _
    conv_lhs => rw [← InfinitePlace.mk_embedding w.1, InfinitePlace.mk_eq_iff]
    refine or_congr Iff.rfl ⟨fun e => ?_, fun e => ?_⟩
    · rw [← e]; exact (star_star σ).symm
    · rw [e]; exact star_star _
  rw [hs, Finset.prod_insert (by simpa using hne), Finset.prod_singleton, AutomorphicRepresentationsGL.embeddingComponent_complex]
  exact congrArg (HMul.hMul (x.1.2 w : ℂ)) (congrArg Units.val (AutomorphicRepresentationsGL.embeddingComponent_complex_conj (x := x) (w := w)))

def nu0 (K : Type) [Field K] [NumberField K] : HeckeCharacter₂ K where
  χ := (ideleAbsCharacter K).comp (toI K)
  cont := continuous_ideleAbsCharacter.comp continuous_toIdeleModel
  triv x := Units.ext (by
    show (ideleAbsCharacter K (toI K _) : ℂ) = 1
    rw [toIdeleModel_algebraMap, ideleAbsCharacter_val, AutomorphicRepresentationsGL.ideleNorm_principal_eq_one, Complex.ofReal_one])

def toH (χ : HeckeCharacter₂ K) : AutomorphicRepresentationsGL.Hecke K where
  χ := χ.χ.comp (ofI K)
  cont := χ.cont.comp continuous_ofIdeleModel
  triv x := by
    show χ.χ (ofI K (AutomorphicRepresentationsGL.principalIdele₂ K x)) = 1
    rw [← toIdeleModel_algebraMap, ofIdeleModel_toIdeleModel]
    exact χ.triv x

theorem nu_abs (hc : ∀ v : InfinitePlace K, v.IsComplex) (z : (RamanujanSelberg.Ad K)ˣ) :
    ‖((nu K).χ z : ℂ)‖ = AutomorphicRepresentationsGL.abI (toI K z) := by
  have h0 : IsNu (nu0 K) := by
    refine ⟨fun e he u => ?_, fun w y => ?_⟩
    · show (ideleAbsCharacter K (toI K (ofInf u)) : ℂ) = _
      simp only [zpow_one, embeddingComponent_ofInfinite he]
      rw [ideleAbsCharacter_val, prod_emb hc _ (toIdeleModel_ofInfinite_snd u)]
    · show (ideleAbsCharacter K (toI K (locId w y)) : ℂ) = _
      rw [ideleAbsCharacter_val, toIdeleModel_localIdele, AutomorphicRepresentationsGL.ideleNorm_localIdeleInclusion]
  have h1 : IsNu (nu K) := Classical.epsilon_spec ⟨_, h0⟩
  have e : toH (nu K) = toH (nu0 K) := LocalCoefficients.BaseChangeRankOne.strong_multiplicity_one_heckeChar (Eventually.of_forall fun w => MonoidHom.ext fun y => by
    rw [AutomorphicRepresentationsGL.Hecke.loc_apply, AutomorphicRepresentationsGL.Hecke.loc_apply]
    show (nu K).χ (ofI K (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w y)) = (nu0 K).χ (ofI K (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w y))
    rw [← toIdeleModel_localIdele, ofIdeleModel_toIdeleModel]
    exact Units.ext ((h1.2 w y).trans (h0.2 w y).symm))
  have := congrArg (fun H : AutomorphicRepresentationsGL.Hecke K => H.χ (toI K z)) e
  simp only [toH, MonoidHom.comp_apply, ofIdeleModel_toIdeleModel] at this
  rw [this]
  show ‖(ideleAbsCharacter K (toI K z) : ℂ)‖ = _
  rw [ideleAbsCharacter_val, Complex.norm_real, Real.norm_of_nonneg (AutomorphicRepresentationsGL.ideleNorm_pos₂ _).le]

end ArtinGaloisProofs.CharacterNormComposite
