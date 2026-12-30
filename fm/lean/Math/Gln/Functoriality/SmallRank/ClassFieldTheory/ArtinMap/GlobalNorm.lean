import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.HeckeCharacter
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.TraceNormFormulas
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.StandardAdditiveCharacter
section
open scoped NumberField Pointwise Classical Topology Valued
open CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain NumberField WithZero Filter
noncomputable section
namespace WeilDeligneTheory.F
section abs
variable {K : Type} [Field K] [NumberField K]
lemma idele_ext₃ {a b : IdeleGroup₄ K} (h1 : a.1 = b.1) (h2 : ∀ v, evI v a = evI v b) : a = b :=
  Prod.ext h1 (Units.ext (DFunLike.ext _ _ fun v => congrArg Units.val (h2 v)))
lemma isLocalIdeleAtFinitePlace_unique {v : HeightOneSpectrum (𝓞 K)} {b a a'} (h : IsLocalIdeleAtFinitePlace v b a) (h' : IsLocalIdeleAtFinitePlace v b a') : a = a' :=
  idele_ext₃ (h.1.trans h'.1.symm) fun w => by
    by_cases e : w = v
    · rw [e, h.self, h'.self]
    · rw [h.ne e, h'.ne e]
def atI (v : HeightOneSpectrum (𝓞 K)) : (FinitePlaceCompletion v)ˣ →* IdeleGroup₄ K :=
  MonoidHom.mk' (fun b => (exists_isLocalIdeleAtFinitePlace v b).choose) fun a b => by
    have ha := (exists_isLocalIdeleAtFinitePlace v a).choose_spec
    have hb := (exists_isLocalIdeleAtFinitePlace v b).choose_spec
    refine isLocalIdeleAtFinitePlace_unique (exists_isLocalIdeleAtFinitePlace v _).choose_spec ⟨by rw [Prod.fst_mul, ha.1, hb.1, mul_one], ?_, fun w hw => ?_⟩
    · rw [← coe_ideleComponent₃, map_mul, ha.self, hb.self]
    · rw [← coe_ideleComponent₃, map_mul, ha.ne hw, hb.ne hw, mul_one, Units.val_one]
lemma isLocalIdeleAtFinitePlace_localIdele (v : HeightOneSpectrum (𝓞 K)) (b) : IsLocalIdeleAtFinitePlace v b (atI v b) := (exists_isLocalIdeleAtFinitePlace v b).choose_spec
lemma tends_ad {I : Type} {l : Filter I} {f : I → FiniteAdeleRing (𝓞 K) K}
    (h1 : ∀ᶠ i in l, ∀ v, Valued.v (f i v) ≤ 1) (h2 : ∀ v, ∀ᶠ i in l, f i v = 1) : Tendsto f l (𝓝 1) := by
  let g : I → ∀ v : HeightOneSpectrum (𝓞 K), (v.adicCompletionIntegers K : Set (FinitePlaceCompletion v)) := fun i v =>
    if h : Valued.v (f i v) ≤ 1 then ⟨f i v, h⟩ else ⟨1, one_mem (v.adicCompletionIntegers K)⟩
  have hg : Tendsto g l (𝓝 fun v => ⟨1, one_mem (v.adicCompletionIntegers K)⟩) :=
    tendsto_pi_nhds.2 fun v => tendsto_const_nhds.congr' ((h2 v).mono fun i hi => by simp [g, hi])
  refine (((RestrictedProduct.isEmbedding_structureMap (𝓕 := cofinite)).continuous.tendsto _).comp hg).congr'
    (h1.mono fun i hi => DFunLike.ext _ _ fun v => ?_)
  change (g i v : FinitePlaceCompletion v) = _
  simp [g, hi v]
lemma tendsto_idele_one₂ {I : Type} {l : Filter I} {f : I → IdeleGroup₄ K} (h0 : ∀ i, (f i).1 = 1)
    (h1 : ∀ᶠ i in l, ∀ v, Valued.v (evI v (f i) : FinitePlaceCompletion v) = 1) (h2 : ∀ v, ∀ᶠ i in l, evI v (f i) = 1) :
    Tendsto f l (𝓝 1) := by
  refine (Prod.tendsto_iff _ _).2 ⟨tendsto_const_nhds.congr fun i => (h0 i).symm, ?_⟩
  rw [Units.isInducing_embedProduct.tendsto_nhds_iff]
  refine Tendsto.prodMk_nhds (tends_ad (h1.mono fun i hi v => (hi v).le) fun v => (h2 v).mono fun i hi =>
    congrArg Units.val hi) ((MulOpposite.continuous_op.tendsto _).comp (tends_ad (f := fun i => ((f i)⁻¹).2.val)
    (h1.mono fun i hi v => ?_) fun v => (h2 v).mono fun i hi => ?_))
  · rw [← coe_ideleComponent₃, map_inv, Units.val_inv_eq_inv_val, map_inv₀, hi, inv_one]
  · rw [← coe_ideleComponent₃, map_inv, hi, inv_one, Units.val_one]
lemma ideleComponent_prod_localIdele₂ (a : IdeleGroup₄ K) (S : Finset (HeightOneSpectrum (𝓞 K))) (w) :
    evI w (∏ v ∈ S, atI v (evI v a)) = if w ∈ S then evI w a else 1 := by
  rw [map_prod]
  split_ifs with h
  · rw [Finset.prod_eq_single_of_mem w h fun v _ e => (isLocalIdeleAtFinitePlace_localIdele v _).ne e.symm, (isLocalIdeleAtFinitePlace_localIdele w _).self]
  · exact Finset.prod_eq_one fun v hv => (isLocalIdeleAtFinitePlace_localIdele v _).ne (by rintro rfl; exact h hv)
lemma tends_prod (a : IdeleGroup₄ K) : Tendsto (fun S : Finset (HeightOneSpectrum (𝓞 K)) => ∏ v ∈ S, atI v (evI v a))
    atTop (𝓝 (1, a.2)) := by
  have := tendsto_idele_one₂ (l := atTop) (f := fun S : Finset (HeightOneSpectrum (𝓞 K)) =>
    ((1, a.2) : IdeleGroup₄ K)⁻¹ * ∏ v ∈ S, atI v (evI v a)) (fun S => by
      rw [Prod.fst_mul, Prod.fst_prod, Finset.prod_eq_one fun v _ => (isLocalIdeleAtFinitePlace_localIdele v _).1]; simp)
    ((eventually_ge_atTop (eventually_cofinite.1 (FiniteAdeleRing.isUnit_iff.1 a.2.isUnit).2).toFinset).mono
      fun S hS v => ?_) fun v => (eventually_ge_atTop {v}).mono fun S hS => ?_
  · simpa only [mul_inv_cancel_left, mul_one] using this.const_mul ((1, a.2) : IdeleGroup₄ K)
  · rw [map_mul, ideleComponent_prod_localIdele₂, map_inv, show evI v (1, a.2) = evI v a from rfl]
    split_ifs with h
    · simp
    · rw [mul_one, Units.val_inv_eq_inv_val, map_inv₀, inv_eq_one]
      exact by_contra fun e => h (hS ((Set.Finite.mem_toFinset _).2 e))
  · rw [map_mul, ideleComponent_prod_localIdele₂, map_inv, show evI v (1, a.2) = evI v a from rfl, if_pos (hS (by simp)), inv_mul_cancel]
def atR (v : {w : InfinitePlace K // w.IsReal}) : ℝˣ →* IdeleGroup₄ K :=
  (MonoidHom.inl _ _).comp ((MonoidHom.inl _ _).comp (MonoidHom.mulSingle (fun _ => ℝˣ) v))
lemma idele_eq_real_mul_complex_mul_finite₂ (a : IdeleGroup₄ K) : a = (∏ v, atR v (a.1.1 v)) * ((1, a.1.2), 1) * (1, a.2) := by
  have : ∏ v, atR v (a.1.1 v) = ((a.1.1, 1), 1) := by
    simp only [atR, MonoidHom.comp_apply, ← map_prod]
    rw [show ∏ v, MonoidHom.mulSingle (fun _ => ℝˣ) v (a.1.1 v) = a.1.1 from Finset.univ_prod_mulSingle _]; rfl
  rw [this]; simp
end abs
end WeilDeligneTheory.F
namespace WeilDeligneTheory
variable {k L : Fld} [NumberField k] [NumberField L]
def reBelow (h : k ≤ L) (w : {w : InfinitePlace L // w.IsReal}) : {v : InfinitePlace k // v.IsReal} :=
  ⟨w.1.comap (IntermediateField.inclusion h).toRingHom, w.2.comap _⟩
def IsIdeleNorm₂ (h : k ≤ L) (b : IdeleGroup₄ L) (a : IdeleGroup₄ k) : Prop :=
  (∀ v, a.2.val v = ∏ w ∈ placesOver₅ h v, (ptV k v).nm (ptV L w) (b.2.val w)) ∧
  ∀ v, 0 < (a.1.1 v : ℝ) * ∏ w with reBelow h w = v, (b.1.1 w : ℝ)
namespace F
variable {h : k ≤ L} {Φ : Ab (Gal L) →* Ab (Gal k)}
lemma globalArtinMap_norm_finite (hc : CFT) (hΦ : ∀ (g : Gal L) (g' : Gal k), (g' : G) = g → Φ (toAb g) = toAb g') {v w}
    (hw : w ∈ placesOver₅ h v) (b : (FinitePlaceCompletion w)ˣ) (a : (FinitePlaceCompletion v)ˣ) (e : (a : FinitePlaceCompletion v) = (ptV k v).nm (ptV L w) b.val) :
    Φ (globalArtinMap₂ L (atI w b)) = globalArtinMap₂ k (atI v a) := by
  have ho : (ptV L w).P.under (𝓞 k) = v.asIdeal := by
    rw [← (mem_plOver h v).1 hw, ← show (ptV L w).P.under (𝓞 L) = w.asIdeal from (ptV L w).ov]; rfl
  let x := mvP (ptV k v) _ (ptV L w).max ho
  obtain ⟨g, eg⟩ := toAb_surj (localArtinMap₂ (ptV L w) b)
  have h1 := hc.ln x (ptV L w) ⟨h, rfl⟩ b a g ⟨g, loc_mono h g.2⟩ rfl e eg
  rw [(globalArtinMap_spec₂ hc.gr L).2.1 w _ (ptV L w).max (ptV L w).ov b _ g (isLocalIdeleAtFinitePlace_localIdele w b) eg,
    (globalArtinMap_spec₂ hc.gr k).2.1 v _ (ptV L w).max ho a _ _ (isLocalIdeleAtFinitePlace_localIdele v a) h1]
  exact hΦ _ _ rfl
lemma globalArtinMap_norm_real (hc : GlobRec) (hΦ : ∀ (g : Gal L) (g' : Gal k), (g' : G) = g → Φ (toAb g) = toAb g') (w) (b : ℝˣ) :
    Φ (globalArtinMap₂ L (atR w b)) = globalArtinMap₂ k (atR (reBelow h w) b) := by
  have h1 := (globalArtinMap_spec₂ hc L).2.2.1 w b
  have h2 := (globalArtinMap_spec₂ hc k).2.2.1 (reBelow h w) b
  rcases lt_or_gt_of_ne b.ne_zero with l | l
  · obtain ⟨φ, hφ⟩ := exists_ext L w.1.embedding
    obtain ⟨c, e⟩ := exists_conj φ
    have hc : c ∈ Gal L := mem_Gal.2 fun z hz => φ.injective ((e z).trans (by
      rw [hφ ⟨z, hz⟩]; exact RingHom.congr_fun (InfinitePlace.isReal_iff.1 w.2) _))
    have e1 : InfinitePlace.mk (φ.comp (algebraMap L Qb)) = w.1 := by
      rw [show φ.comp (algebraMap L Qb) = w.1.embedding from RingHom.ext hφ, InfinitePlace.mk_embedding]
    exact (congrArg Φ (h1.2 l ⟨c, hc⟩ ⟨φ, e1, e⟩)).trans ((hΦ _ _ rfl).trans (h2.2 l ⟨c, Gal_anti h hc⟩
      ⟨φ, congrArg (·.comap (IntermediateField.inclusion h).toRingHom) e1, e⟩).symm)
  · exact (congrArg Φ (h1.1 l)).trans ((map_one _).trans (h2.1 l).symm)
lemma tends_bi : Tendsto (fun S : Finset (HeightOneSpectrum (𝓞 k)) => S.biUnion (placesOver₅ h)) atTop atTop :=
  tendsto_atTop_finset_of_monotone (fun _ _ l => Finset.biUnion_subset_biUnion_of_subset_left _ l) fun w =>
    ⟨{(ptP k inferInstance (ptV L w).P (ptV L w).max).v}, 
      Finset.mem_biUnion.2 ⟨_, Finset.mem_singleton_self _,
      mem_placesOverHom.2 (liesOver_inclusion_of_le (x := ptP k inferInstance (ptV L w).P (ptV L w).max) (y := ptV L w) ⟨h, rfl⟩)⟩⟩
lemma globalArtinMap_of_isIdeleNorm (hc : CFT) (h0 : Continuous Φ)
    (hΦ : ∀ (g : Gal L) (g' : Gal k), (g' : G) = g → Φ (toAb g) = toAb g') {b a} (hn : IsIdeleNorm₂ h b a) :
    Φ (globalArtinMap₂ L b) = globalArtinMap₂ k a := by
  have pL := globalArtinMap_spec₂ hc.gr L
  have pk := globalArtinMap_spec₂ hc.gr k
  rw [idele_eq_real_mul_complex_mul_finite₂ a, idele_eq_real_mul_complex_mul_finite₂ b]
  simp only [map_mul, map_prod, pL.2.2.2, pk.2.2.2, map_one, mul_one, globalArtinMap_norm_real (h := h) hc.gr hΦ]
  congr 1
  · rw [← Finset.prod_fiberwise _ (reBelow h)]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [Finset.prod_congr rfl fun w hw => by rw [(Finset.mem_filter.1 hw).2], ← map_prod, ← map_prod,
      ← mul_inv_eq_one, ← map_inv, ← map_mul, ← map_inv, ← map_mul]
    refine (pk.2.2.1 v _).1 ?_
    have := hn.2 v
    rw [Units.val_mul, Units.val_inv_eq_inv_val, Units.coe_prod, ← div_eq_mul_inv, div_pos_iff, ← mul_pos_iff]
    rwa [mul_comm]
  refine tendsto_nhds_unique ((((h0.comp pL.1).tendsto _).comp (tends_prod b)).comp (tends_bi (h := h)))
    (((pk.1.tendsto _).comp (tends_prod a)).congr fun S => ?_)
  simp only [Function.comp, map_prod]
  rw [Finset.prod_biUnion fun v _ v' _ ne => Finset.disjoint_left.2 fun w h1 h2 => ne (HeightOneSpectrum.ext
    (((mem_plOver h v).1 h1).symm.trans ((mem_plOver h v').1 h2)))]
  refine Finset.prod_congr rfl fun v _ => ?_
  have : ∀ w ∈ placesOver₅ h v, ∃ u : (FinitePlaceCompletion v)ˣ, (u : FinitePlaceCompletion v) = (ptV k v).nm (ptV L w) (evI w b).val := fun w hw => by
    let _ := (exT ⟨w, hw⟩).toAlgebra
    exact ⟨Units.map (Algebra.norm (FinitePlaceCompletion v)) (evI w b),
      (localNorm_eq₂ (x := ptV k v) (y := ptV L w) h (isContinuousExtension_placesOverHom ⟨w, hw⟩) _).symm⟩
  choose! u hu using this
  rw [Finset.prod_congr rfl fun w hw => globalArtinMap_norm_finite hc hΦ hw _ _ (hu w hw), ← map_prod, ← map_prod]
  congr 2
  refine Units.ext ((hn.1 v).trans ?_)
  rw [Units.coe_prod]
  exact Finset.prod_congr rfl fun w hw => (hu w hw).symm
end F
theorem globalArtinMap_norm (hc : CFT) (h : k ≤ L) {b : IdeleGroup₄ L} {a : IdeleGroup₄ k} (hn : IsIdeleNorm₂ h b a) (g : Gal L) (g' : Gal k)
    (e : (g' : G) = g) (hb : globalArtinMap₂ L b = toAb g) : globalArtinMap₂ k a = toAb g' := by
  obtain ⟨Φ, h0, h1⟩ := F.exists_galoisAbelianization_conj (H := Gal L) (H' := Gal k) 1 fun g hg => by simpa using Gal_anti h hg
  simp only [one_mul, inv_one, mul_one] at h1
  rw [← F.globalArtinMap_of_isIdeleNorm hc h0 h1 hn, hb, h1 g g' e]
theorem hecke_norm (hc : CFT) (h : k ≤ L) {A : Type} [CommGroup A] [TopologicalSpace A] [T2Space A]
    {χ : Gal k →* A} (hχ : Continuous χ) {b : IdeleGroup₄ L} {a : IdeleGroup₄ k} (hn : IsIdeleNorm₂ h b a) :
    hecke L (χ.comp (Subgroup.inclusion (Gal_anti h))) b = hecke k χ a := by
  obtain ⟨g, e⟩ := F.toAb_surj (globalArtinMap₂ L b)
  have h1 : Continuous (χ.comp (Subgroup.inclusion (Gal_anti h))) :=
    hχ.comp (Continuous.subtype_mk continuous_subtype_val _)
  rw [F.hecke_spec h1 b g e,
    F.hecke_spec hχ a (Subgroup.inclusion (Gal_anti h) g) (globalArtinMap_norm hc h hn g _ rfl e)]; rfl
end WeilDeligneTheory
end
end
section
open scoped NumberField Pointwise Classical Topology Valued
open CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain NumberField WithZero Filter
noncomputable section
namespace WeilDeligneTheory.F
section abs
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable {c : K →+* L} {v : HeightOneSpectrum (𝓞 K)} {w : HeightOneSpectrum (𝓞 L)} {f : FinitePlaceCompletion v →+* FinitePlaceCompletion w}
lemma Ex.continuous_completion_norm₂ (hf : Ex c f) : letI := f.toAlgebra; Continuous (Algebra.norm (FinitePlaceCompletion v) : FinitePlaceCompletion w → FinitePlaceCompletion v) := by
  let _ := f.toAlgebra
  have := hf.smul
  have := hf.fin
  exact (Continuous.matrix_det (LinearMap.continuous_of_finiteDimensional
    (Algebra.leftMulMatrix (Module.finBasis (FinitePlaceCompletion v) (FinitePlaceCompletion w))).toLinearMap)).congr
    fun b => (Algebra.norm_eq_matrix_det _ b).symm
lemma Ex.completion_norm_integral₂ (hf : Ex c f) {b : FinitePlaceCompletion w} (hb : Valued.v b ≤ 1) :
    letI := f.toAlgebra; Valued.v (Algebra.norm (FinitePlaceCompletion v) b) ≤ 1 := by
  let _ := f.toAlgebra
  have := hf.fin
  have : CharZero (FinitePlaceCompletion v) := algebraRat.charZero _
  have : IsScalarTower ℤ (FinitePlaceCompletion v) (FinitePlaceCompletion w) := AddCommGroup.intIsScalarTower
  refine int_dense ((closed_le v 1).preimage hf.continuous_completion_norm₂) (fun a => int_le ?_) hb
  exact Algebra.isIntegral_norm _ a.isIntegral_coe.algebraMap
lemma Ex.completion_norm_unit (hf : Ex c f) {b : FinitePlaceCompletion w} (hb : Valued.v b = 1) :
    letI := f.toAlgebra; Valued.v (Algebra.norm (FinitePlaceCompletion v) b) = 1 := by
  let _ := f.toAlgebra
  have h0 : b ≠ 0 := by rintro rfl; simp at hb
  refine le_antisymm (hf.completion_norm_integral₂ hb.le) (le_trans (le_of_eq ?_)
    (mul_le_of_le_one_right' (hf.completion_norm_integral₂ (b := b⁻¹) (by simp [hb]))))
  rw [← map_mul, ← map_mul, mul_inv_cancel₀ h0, map_one, map_one]
end abs
end WeilDeligneTheory.F
namespace WeilDeligneTheory
variable {k L : Fld} [NumberField k] [NumberField L]
theorem exists_idele_norm (h : k ≤ L) (b : IdeleGroup₄ L) : ∃ a, IsIdeleNorm₂ h b a := by
  have e := fun v w (hw : w ∈ placesOver₅ h v) =>
    F.localNorm_eq₂ (x := ptV k v) (y := ptV L w) h (F.isContinuousExtension_placesOverHom ⟨w, hw⟩) (b.2.val w)
  have hb := FiniteAdeleRing.isUnit_iff.1 b.2.isUnit
  obtain ⟨y, hy⟩ := exists_unit (E := k) (fun v => ∏ w ∈ placesOver₅ h v, (ptV k v).nm (ptV L w) (b.2.val w))
    (fun v => Finset.prod_ne_zero_iff.2 fun w hw => by
      rw [e v w hw]; exact ((evI w b).isUnit.map _).ne_zero) (by
    obtain ⟨S, hS⟩ := ((F.tends_bi (h := h)).eventually_ge_atTop (eventually_cofinite.1 hb.2).toFinset).exists
    refine S.eventually_cofinite_notMem.mono fun v hv => ?_
    refine (map_prod (Valued.v : Valuation (F.FinitePlaceCompletion v) _) _ _).trans (Finset.prod_eq_one fun w hw => ?_)
    rw [e v w hw]
    refine (F.isContinuousExtension_placesOverHom ⟨w, hw⟩).completion_norm_unit (by_contra fun n => ?_)
    obtain ⟨v', h1, h2⟩ := Finset.mem_biUnion.1 (hS ((Set.Finite.mem_toFinset _).2 n))
    exact hv (HeightOneSpectrum.ext (((mem_plOver h v').1 h2).symm.trans ((mem_plOver h v).1 hw)) ▸ h1))
  refine ⟨((fun v => ∏ w with reBelow h w = v, b.1.1 w, 1), y), hy, fun v => ?_⟩
  rw [← Units.coe_prod]
  exact mul_self_pos.2 (Units.ne_zero _)
end WeilDeligneTheory
end
end
section
namespace WeilDeligneTheory
example (h : CFT) (hW : T.Weil) : T.Rec := rec' h hW
example : T.Psi := psi'
example (h : CFT) (hW : T.Weil) : T.Hecke := hecke' h hW
example : T.TrGood := trGood
theorem reciprocity_and_hecke_of_classFieldTheory (h : CFT) : T.Rec ∧ T.Psi ∧ T.Hecke ∧ T.TrGood := ⟨rec' h weil, psi', hecke' h weil, trGood⟩
end WeilDeligneTheory
end
