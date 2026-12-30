import Gln.ArtinConjecture.SolubleLayers.ClassicalTheorems.Foundations.ClassFieldTheory.Part03
namespace ComplementsTheory
section
open scoped NumberField Pointwise Classical Topology Valued
open TB9 TC9 IsDedekindDomain NumberField WithZero Filter
noncomputable section
namespace WeilGroupLocal
namespace F
variable {x y : Pt}
lemma index_Gal {k L : Fld} [FiniteDimensional ℚ k] [FiniteDimensional ℚ L] (h : k ≤ L) :
    letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
    (Gal L).relIndex (Gal k) = Module.finrank k L := by
  let _ := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have : IsScalarTower ℚ k L := .of_algebraMap_eq fun q => by simp
  refine Nat.eq_of_mul_eq_mul_right (Module.finrank_pos (R := ℚ) (M := k)) ?_
  rw [mul_comm (Module.finrank k L), Module.finrank_mul_finrank,
    IntermediateField.finrank_eq_fixingSubgroup_index, IntermediateField.finrank_eq_fixingSubgroup_index]
  exact Subgroup.relIndex_mul_index (Gal_anti h)
def conjPlace₂ (y : Pt) (g : G) : Pt := ptP y.k y.fd (g⁻¹ • y.P)
  (Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv G AlgebraicIntegers₂ g⁻¹))
lemma conjPlace_eq_iff {g g' : G} : (conjPlace₂ y g).v = (conjPlace₂ y g').v ↔ ∃ t ∈ Gal y.k, g'⁻¹ • y.P = t • g⁻¹ • y.P :=
  HeightOneSpectrum.ext_iff.trans ⟨trans_primes y.k (conjPlace₂ y g).P (conjPlace₂ y g').P, fun h => Same.under h⟩
lemma conjPlace_one (y : Pt) : (conjPlace₂ y 1).v = y.v := HeightOneSpectrum.ext (by
  rw [← y.ov]; exact congrArg (Ideal.under (𝓞 y.k)) (show (1 : G)⁻¹ • y.P = y.P by simp))
lemma conjPlace_liesOver (h : x.FieldWithPlaceLe y) {g : G} (hg : g ∈ Gal x.k) : Ov (inc h.1) x.v (conjPlace₂ y g).v :=
  liesOver_of_smul_prime (y := conjPlace₂ y g) (inc h.1) g⁻¹ (fun a => (mem_Gal.1 (inv_mem hg) _ a.2).symm) (by rw [h.2]; rfl)
lemma fib_le (h : x.FieldWithPlaceLe y) (w : PlacesAboveAlong (inc h.1) x.v) : letI := (exT w).toAlgebra;
    Nat.card {q : Gal x.k ⧸ (Gal y.k).subgroupOf (Gal x.k) // (conjPlace₂ y q.out).v = w.1} ≤
      Module.finrank x.K (AdicCompletionAt w.1) := by
  obtain ⟨M, hM, le, nm⟩ := exists_normal y.k
  let z := ptP M hM y.P y.max
  have hz : x.FieldWithPlaceLe z := ⟨h.1.trans le, h.2⟩
  obtain ⟨f, hf⟩ := (liesOver_of_le hz).ex
  let _ := (exT w).toAlgebra
  let _ := f.toAlgebra
  have := (isCompletionExtension_placesAboveAlong w).fin
  have key : ∀ q : {q : Gal x.k ⧸ (Gal y.k).subgroupOf (Gal x.k) // (conjPlace₂ y q.out).v = w.1},
      ∃ (F : AdicCompletionAt w.1 →ₐ[x.K] z.K) (τ : y.k →+* z.k), (∀ a, (τ a : Qb) = (q.1.out : G) a) ∧
        ∀ a, F (algebraMap y.k _ a) = algebraMap z.k _ (τ a) := fun q => by
    let g : G := q.1.out
    let τ : y.k →+* z.k := (g.toRingEquiv.toRingHom.comp y.k.val.toRingHom).codRestrict M fun a =>
      mem_of_fixed fun t ht => by
        have := congrArg g (mem_Gal.1 (nm g⁻¹ t ht) a (le a.2))
        simpa using this
    have o : Ov τ (conjPlace₂ y g).v z.v := liesOver_of_smul_prime (x := conjPlace₂ y g) τ g (fun _ => rfl) (smul_inv_smul g y.P).symm
    rw [q.2] at o
    obtain ⟨F, hF⟩ := o.ex
    have e := hF.comp (isCompletionExtension_placesAboveAlong w)
    rw [show τ.comp (inc h.1) = inc hz.1 from RingHom.ext fun a => Subtype.ext
      (mem_Gal.1 q.1.out.2 _ a.2)] at e
    exact ⟨⟨F, fun a => DFunLike.congr_fun (e.uniq hf) a⟩, τ, fun _ => rfl, hF.2⟩
  choose F τ h1 h2 using key
  refine (Nat.card_le_card_of_injective F fun q q' e => Subtype.ext ?_).trans (card_algHom_le_finrank _ _ _)
  rw [← q.1.out_eq', ← q'.1.out_eq', QuotientGroup.eq]
  refine mem_Gal.2 fun a ha => ?_
  have := (algebraMap z.k z.K).injective ((h2 q ⟨a, ha⟩).symm.trans (e ▸ h2 q' ⟨a, ha⟩))
  have := (h1 q _).symm.trans ((congrArg Subtype.val this).trans (h1 q' _))
  change (q.1.out : G).symm ((q'.1.out : G) a) = a
  rw [AlgEquiv.symm_apply_eq]; exact this.symm
lemma fib_eq (h : x.FieldWithPlaceLe y) (w : PlacesAboveAlong (inc h.1) x.v) : letI := (exT w).toAlgebra;
    Nat.card {q : Gal x.k ⧸ (Gal y.k).subgroupOf (Gal x.k) // (conjPlace₂ y q.out).v = w.1} =
      Module.finrank x.K (AdicCompletionAt w.1) := by
  have := finiteIndex_gal y.k
  let X := Gal x.k ⧸ (Gal y.k).subgroupOf (Gal x.k)
  let p : X → PlacesAboveAlong (inc h.1) x.v := fun q => ⟨(conjPlace₂ y q.out).v, mem_placesAboveAlong_iff.2 (conjPlace_liesOver h q.out.2)⟩
  refine (Finset.sum_eq_sum_iff_of_le fun w _ => fib_le h w).1 ?_ w (Finset.mem_univ _)
  refine Eq.trans ?_ ((finrank_sum x.v).trans (index_Gal h.1).symm).symm
  rw [Subgroup.relIndex, Subgroup.index, ← Nat.card_congr (Equiv.sigmaFiberEquiv p), Nat.card_sigma]
  exact Finset.sum_congr rfl fun w _ => Nat.card_congr (Equiv.subtypeEquivRight fun q =>
    ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩)
lemma fib_idx (h : x.FieldWithPlaceLe y) : y.D.relIndex x.D =
    Nat.card {q : Gal x.k ⧸ (Gal y.k).subgroupOf (Gal x.k) // (conjPlace₂ y q.out).v = y.v} := by
  have o : ∀ g : Gal x.k, (conjPlace₂ y ((g : Gal x.k ⧸ (Gal y.k).subgroupOf (Gal x.k)).out)).v = (conjPlace₂ y g).v :=
    fun g => by
      obtain ⟨t, e⟩ := QuotientGroup.mk_out_eq_mul ((Gal y.k).subgroupOf (Gal x.k)) g
      rw [e]; exact conjPlace_eq_iff.2 ⟨t.1, t.2, by simp [smul_smul]⟩
  refine Nat.card_eq_of_bijective (fun d => ⟨(⟨d.out, d.out.2.2⟩ : Gal x.k), by
    rw [o]
    refine Eq.trans ?_ (conjPlace_one y)
    exact conjPlace_eq_iff.2 ⟨1, one_mem _, by rw [← h.2, mem_Dec.1 (inv_mem d.out.2.1)]; simp⟩⟩)
    ⟨fun d d' e => ?_, fun ⟨q, hq⟩ => ?_⟩
  · rw [← d.out_eq', ← d'.out_eq', QuotientGroup.eq, Subgroup.mem_subgroupOf]
    have e1 := congrArg Subtype.val e
    simp only [QuotientGroup.eq, Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv] at e1
    exact (ab_D h).ge (Subgroup.mem_inf.2 ⟨(d.out⁻¹ * d'.out).2, e1⟩)
  · obtain ⟨t, ht, e⟩ := (conjPlace_eq_iff (g' := 1)).1 (hq.trans (conjPlace_one y).symm)
    have hd : (q.out : G) * t⁻¹ ∈ x.D := ⟨by
      change ((q.out : G) * t⁻¹) • x.P = x.P
      rw [h.2, mul_smul, smul_eq_iff_eq_inv_smul, inv_smul_eq_iff, ← e]; simp,
      (Gal x.k).mul_mem q.out.2 (inv_mem (Gal_anti h.1 ht))⟩
    refine ⟨(⟨_, hd⟩ : x.D), Subtype.ext ?_⟩
    obtain ⟨u, eu⟩ := QuotientGroup.mk_out_eq_mul (y.D.subgroupOf x.D) ⟨_, hd⟩
    refine Eq.trans (QuotientGroup.eq.2 ?_) q.out_eq'
    change (((Quotient.out _ : x.D) : G))⁻¹ * q.out ∈ Gal y.k
    rw [eu]
    simpa [mul_assoc] using mul_mem (inv_mem (show ((u : x.D) : G) ∈ Gal y.k from u.2.2)) ht
end F
end WeilGroupLocal
namespace WeilGroupLocal
theorem locDeg {x y : Pt} (h : x.FieldWithPlaceLe y) {f : x.K →+* y.K} (hf : x.IsExt y f) :
    (letI := f.toAlgebra; Module.finrank x.K y.K) = y.D.relIndex x.D := by
  let w : F.PlacesAboveAlong (F.inc h.1) x.v := ⟨y.v, F.mem_placesAboveAlong_iff.2 (F.liesOver_of_le h)⟩
  rw [F.fib_idx h, ((F.isExt_iff h.1).1 hf).uniq (F.isCompletionExtension_placesAboveAlong w)]
  exact (F.fib_eq h w).symm
variable {k L : Fld} [NumberField k] [NumberField L] (h : k ≤ L) (v : HeightOneSpectrum (𝓞 k))
def placesOver₂ : Finset (HeightOneSpectrum (𝓞 L)) := F.PlacesAboveAlong (IntermediateField.inclusion h).toRingHom v
theorem mem_plOver {w} : w ∈ placesOver₂ h v ↔ w.asIdeal.comap
    (RingOfIntegers.mapRingHom (IntermediateField.inclusion h).toRingHom) = v.asIdeal := F.mem_placesAboveAlong_iff
theorem norm_eq_prod_localNorm (a : L) : letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
    algebraMap k (v.adicCompletion k) (Algebra.norm k a) =
      ∏ w ∈ placesOver₂ h v, (ptV k v).nm (ptV L w) (algebraMap L (w.adicCompletion L) a) := by
  rw [← Finset.prod_coe_sort]
  exact (F.norm_prod v a).trans (Finset.prod_congr rfl fun w _ =>
    (F.localNorm_eq_of_isCompletionExtension (x := ptV k v) (y := ptV L w.1) h (F.isCompletionExtension_placesAboveAlong w) _).symm)
end WeilGroupLocal
end
end
section
open scoped NumberField Pointwise Classical Topology Valued
open TB9 TC9 IsDedekindDomain NumberField WithZero Filter
noncomputable section
namespace WeilGroupLocal
namespace F
section abs
variable {K : Type} [Field K] [NumberField K]
lemma idele_ext₂ {a b : IdeleGroup₂ K} (h1 : a.1 = b.1) (h2 : ∀ v, evI v a = evI v b) : a = b :=
  Prod.ext h1 (Units.ext (DFunLike.ext _ _ fun v => congrArg Units.val (h2 v)))
lemma isLocalIdeleAt_unique {v : HeightOneSpectrum (𝓞 K)} {b a a'} (h : IsLocalIdeleAt v b a) (h' : IsLocalIdeleAt v b a') : a = a' :=
  idele_ext₂ (h.1.trans h'.1.symm) fun w => by
    by_cases e : w = v
    · rw [e, h.self, h'.self]
    · rw [h.ne e, h'.ne e]
def atI (v : HeightOneSpectrum (𝓞 K)) : (AdicCompletionAt v)ˣ →* IdeleGroup₂ K :=
  MonoidHom.mk' (fun b => (exists_isLocalIdeleAt v b).choose) fun a b => by
    have ha := (exists_isLocalIdeleAt v a).choose_spec
    have hb := (exists_isLocalIdeleAt v b).choose_spec
    refine isLocalIdeleAt_unique (exists_isLocalIdeleAt v _).choose_spec ⟨by rw [Prod.fst_mul, ha.1, hb.1, mul_one], ?_, fun w hw => ?_⟩
    · rw [← coe_ideleComponent₂, map_mul, ha.self, hb.self]
    · rw [← coe_ideleComponent₂, map_mul, ha.ne hw, hb.ne hw, mul_one, Units.val_one]
lemma isLocalIdeleAt_localIdele (v : HeightOneSpectrum (𝓞 K)) (b) : IsLocalIdeleAt v b (atI v b) := (exists_isLocalIdeleAt v b).choose_spec
lemma tends_ad {I : Type} {l : Filter I} {f : I → FiniteAdeleRing (𝓞 K) K}
    (h1 : ∀ᶠ i in l, ∀ v, Valued.v (f i v) ≤ 1) (h2 : ∀ v, ∀ᶠ i in l, f i v = 1) : Tendsto f l (𝓝 1) := by
  let g : I → ∀ v : HeightOneSpectrum (𝓞 K), (v.adicCompletionIntegers K : Set (AdicCompletionAt v)) := fun i v =>
    if h : Valued.v (f i v) ≤ 1 then ⟨f i v, h⟩ else ⟨1, one_mem (v.adicCompletionIntegers K)⟩
  have hg : Tendsto g l (𝓝 fun v => ⟨1, one_mem (v.adicCompletionIntegers K)⟩) :=
    tendsto_pi_nhds.2 fun v => tendsto_const_nhds.congr' ((h2 v).mono fun i hi => by simp [g, hi])
  refine (((RestrictedProduct.isEmbedding_structureMap (𝓕 := cofinite)).continuous.tendsto _).comp hg).congr'
    (h1.mono fun i hi => DFunLike.ext _ _ fun v => ?_)
  change (g i v : AdicCompletionAt v) = _
  simp [g, hi v]
lemma tendsto_idele_one {I : Type} {l : Filter I} {f : I → IdeleGroup₂ K} (h0 : ∀ i, (f i).1 = 1)
    (h1 : ∀ᶠ i in l, ∀ v, Valued.v (evI v (f i) : AdicCompletionAt v) = 1) (h2 : ∀ v, ∀ᶠ i in l, evI v (f i) = 1) :
    Tendsto f l (𝓝 1) := by
  refine (Prod.tendsto_iff _ _).2 ⟨tendsto_const_nhds.congr fun i => (h0 i).symm, ?_⟩
  rw [Units.isInducing_embedProduct.tendsto_nhds_iff]
  refine Tendsto.prodMk_nhds (tends_ad (h1.mono fun i hi v => (hi v).le) fun v => (h2 v).mono fun i hi =>
    congrArg Units.val hi) ((MulOpposite.continuous_op.tendsto _).comp (tends_ad (f := fun i => ((f i)⁻¹).2.val)
    (h1.mono fun i hi v => ?_) fun v => (h2 v).mono fun i hi => ?_))
  · rw [← coe_ideleComponent₂, map_inv, Units.val_inv_eq_inv_val, map_inv₀, hi, inv_one]
  · rw [← coe_ideleComponent₂, map_inv, hi, inv_one, Units.val_one]
lemma ideleComponent_prod_localIdele (a : IdeleGroup₂ K) (S : Finset (HeightOneSpectrum (𝓞 K))) (w) :
    evI w (∏ v ∈ S, atI v (evI v a)) = if w ∈ S then evI w a else 1 := by
  rw [map_prod]
  split_ifs with h
  · rw [Finset.prod_eq_single_of_mem w h fun v _ e => (isLocalIdeleAt_localIdele v _).ne e.symm, (isLocalIdeleAt_localIdele w _).self]
  · exact Finset.prod_eq_one fun v hv => (isLocalIdeleAt_localIdele v _).ne (by rintro rfl; exact h hv)
lemma tends_prod (a : IdeleGroup₂ K) : Tendsto (fun S : Finset (HeightOneSpectrum (𝓞 K)) => ∏ v ∈ S, atI v (evI v a))
    atTop (𝓝 (1, a.2)) := by
  have := tendsto_idele_one (l := atTop) (f := fun S : Finset (HeightOneSpectrum (𝓞 K)) =>
    ((1, a.2) : IdeleGroup₂ K)⁻¹ * ∏ v ∈ S, atI v (evI v a)) (fun S => by
      rw [Prod.fst_mul, Prod.fst_prod, Finset.prod_eq_one fun v _ => (isLocalIdeleAt_localIdele v _).1]; simp)
    ((eventually_ge_atTop (eventually_cofinite.1 (FiniteAdeleRing.isUnit_iff.1 a.2.isUnit).2).toFinset).mono
      fun S hS v => ?_) fun v => (eventually_ge_atTop {v}).mono fun S hS => ?_
  · simpa only [mul_inv_cancel_left, mul_one] using this.const_mul ((1, a.2) : IdeleGroup₂ K)
  · rw [map_mul, ideleComponent_prod_localIdele, map_inv, show evI v (1, a.2) = evI v a from rfl]
    split_ifs with h
    · simp
    · rw [mul_one, Units.val_inv_eq_inv_val, map_inv₀, inv_eq_one]
      exact by_contra fun e => h (hS ((Set.Finite.mem_toFinset _).2 e))
  · rw [map_mul, ideleComponent_prod_localIdele, map_inv, show evI v (1, a.2) = evI v a from rfl, if_pos (hS (by simp)), inv_mul_cancel]
def atR (v : {w : InfinitePlace K // w.IsReal}) : ℝˣ →* IdeleGroup₂ K :=
  (MonoidHom.inl _ _).comp ((MonoidHom.inl _ _).comp (MonoidHom.mulSingle (fun _ => ℝˣ) v))
lemma idele_eq_real_mul_complex_mul_finite (a : IdeleGroup₂ K) : a = (∏ v, atR v (a.1.1 v)) * ((1, a.1.2), 1) * (1, a.2) := by
  have : ∏ v, atR v (a.1.1 v) = ((a.1.1, 1), 1) := by
    simp only [atR, MonoidHom.comp_apply, ← map_prod]
    rw [show ∏ v, MonoidHom.mulSingle (fun _ => ℝˣ) v (a.1.1 v) = a.1.1 from Finset.univ_prod_mulSingle _]; rfl
  rw [this]; simp
end abs
end F
end WeilGroupLocal
namespace WeilGroupLocal
variable {k L : Fld} [NumberField k] [NumberField L]
def reBelow (h : k ≤ L) (w : {w : InfinitePlace L // w.IsReal}) : {v : InfinitePlace k // v.IsReal} :=
  ⟨w.1.comap (IntermediateField.inclusion h).toRingHom, w.2.comap _⟩
namespace F
variable {h : k ≤ L} {Φ : Ab (Gal L) →* Ab (Gal k)}
lemma tends_bi : Tendsto (fun S : Finset (HeightOneSpectrum (𝓞 k)) => S.biUnion (placesOver₂ h)) atTop atTop :=
  tendsto_atTop_finset_of_monotone (fun _ _ l => Finset.biUnion_subset_biUnion_of_subset_left _ l) fun w =>
    ⟨{(ptP k inferInstance (ptV L w).P (ptV L w).max).v}, 
      Finset.mem_biUnion.2 ⟨_, Finset.mem_singleton_self _,
      mem_placesAboveAlong_iff.2 (liesOver_of_le (x := ptP k inferInstance (ptV L w).P (ptV L w).max) (y := ptV L w) ⟨h, rfl⟩)⟩⟩
end F
end WeilGroupLocal
end
end
section
open scoped NumberField Pointwise Classical Topology Valued
open TB9 TC9 IsDedekindDomain NumberField WithZero Filter
noncomputable section
namespace WeilGroupLocal
namespace F
section abs
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable {c : K →+* L} {v : HeightOneSpectrum (𝓞 K)} {w : HeightOneSpectrum (𝓞 L)} {f : AdicCompletionAt v →+* AdicCompletionAt w}
lemma IsCompletionExtension.continuous_norm_of_isCompletionExtension (hf : IsCompletionExtension c f) : letI := f.toAlgebra; Continuous (Algebra.norm (AdicCompletionAt v) : AdicCompletionAt w → AdicCompletionAt v) := by
  let _ := f.toAlgebra
  have := hf.smul
  have := hf.fin
  exact (Continuous.matrix_det (LinearMap.continuous_of_finiteDimensional
    (Algebra.leftMulMatrix (Module.finBasis (AdicCompletionAt v) (AdicCompletionAt w))).toLinearMap)).congr
    fun b => (Algebra.norm_eq_matrix_det _ b).symm
lemma IsCompletionExtension.norm_integral_of_isCompletionExtension (hf : IsCompletionExtension c f) {b : AdicCompletionAt w} (hb : Valued.v b ≤ 1) :
    letI := f.toAlgebra; Valued.v (Algebra.norm (AdicCompletionAt v) b) ≤ 1 := by
  let _ := f.toAlgebra
  have := hf.fin
  have : CharZero (AdicCompletionAt v) := algebraRat.charZero _
  have : IsScalarTower ℤ (AdicCompletionAt v) (AdicCompletionAt w) := AddCommGroup.intIsScalarTower
  refine int_dense ((closed_le v 1).preimage hf.continuous_norm_of_isCompletionExtension) (fun a => int_le ?_) hb
  exact Algebra.isIntegral_norm _ a.isIntegral_coe.algebraMap
lemma IsCompletionExtension.norm_unit_of_isCompletionExtension (hf : IsCompletionExtension c f) {b : AdicCompletionAt w} (hb : Valued.v b = 1) :
    letI := f.toAlgebra; Valued.v (Algebra.norm (AdicCompletionAt v) b) = 1 := by
  let _ := f.toAlgebra
  have h0 : b ≠ 0 := by rintro rfl; simp at hb
  refine le_antisymm (hf.norm_integral_of_isCompletionExtension hb.le) (le_trans (le_of_eq ?_)
    (mul_le_of_le_one_right' (hf.norm_integral_of_isCompletionExtension (b := b⁻¹) (by simp [hb]))))
  rw [← map_mul, ← map_mul, mul_inv_cancel₀ h0, map_one, map_one]
end abs
end F
end WeilGroupLocal
end
end
section
open scoped NumberField Pointwise Classical WithZeroTopology Topology Valued
open TB9 TC9 IsDedekindDomain NumberField WithZero Filter
noncomputable section
namespace WeilGroupLocal
namespace L
open F
section abs
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable {c : K →+* L} {v : HeightOneSpectrum (𝓞 K)} {w : HeightOneSpectrum (𝓞 L)} {f : AdicCompletionAt v →+* AdicCompletionAt w}
lemma continuous_completion_norm (hf : IsCompletionExtension c f) : letI := f.toAlgebra; Continuous (Algebra.norm (AdicCompletionAt v) : AdicCompletionAt w → AdicCompletionAt v) := by
  let _ := f.toAlgebra
  have := hf.smul
  have := hf.fin
  let b := Module.finBasis (AdicCompletionAt v) (AdicCompletionAt w)
  have : Continuous (Algebra.leftMulMatrix b).toLinearMap := LinearMap.continuous_of_finiteDimensional _
  exact this.matrix_det.congr fun a => (Algebra.norm_eq_matrix_det b a).symm
lemma completion_norm_integral (hf : IsCompletionExtension c f) {b : AdicCompletionAt w} (hb : Valued.v b ≤ 1) :
    letI := f.toAlgebra; Valued.v (Algebra.norm (AdicCompletionAt v) b) ≤ 1 := by
  let _ := f.toAlgebra
  have := hf.fin
  have : IsScalarTower ℤ (AdicCompletionAt v) (AdicCompletionAt w) := AddCommGroup.intIsScalarTower
  have : CharZero (AdicCompletionAt v) := algebraRat.charZero _
  refine int_dense ((closed_le v 1).preimage (continuous_completion_norm hf)) (fun a => int_le ?_) hb
  exact Algebra.isIntegral_norm _ (a.isIntegral_coe.algebraMap)
lemma localOrd_nonneg_iff {a : (AdicCompletionAt v)ˣ} : 0 ≤ od a ↔ Valued.v (a : AdicCompletionAt v) ≤ 1 := by
  rw [valued_eq_exp_neg_ord, ← exp_zero, exp_le_exp, neg_nonpos]
lemma localOrd_completion_norm (hf : IsCompletionExtension c f) {e : ℕ} (he : ∀ a, Valued.v (f a) = Valued.v a ^ e) (b : (AdicCompletionAt w)ˣ) :
    letI := f.toAlgebra
    e * od (Units.map (Algebra.norm (AdicCompletionAt v)) b) = Module.finrank (AdicCompletionAt v) (AdicCompletionAt w) * od b := by
  let _ := f.toAlgebra
  have := hf.fin
  let n : (AdicCompletionAt w)ˣ →* (AdicCompletionAt v)ˣ := Units.map (Algebra.norm (AdicCompletionAt v))
  have h0 : ∀ u, 0 ≤ od u → 0 ≤ od (n u) := fun u hu => localOrd_nonneg_iff.2 (completion_norm_integral hf (localOrd_nonneg_iff.1 hu))
  obtain ⟨π, hπ⟩ := ex_pi v
  let p : (AdicCompletionAt w)ˣ := Units.map f.toMonoidHom π
  have h1 : od p = e := localOrd_eq_iff.2 ((he π).trans (by rw [localOrd_eq_iff.1 hπ, ← exp_nsmul]; simp))
  have h2 : od (n p) = Module.finrank (AdicCompletionAt v) (AdicCompletionAt w) := by
    rw [show n p = π ^ (Module.finrank (AdicCompletionAt v) (AdicCompletionAt w) : ℤ) from
      Units.ext ((Algebra.norm_algebraMap (π : AdicCompletionAt v)).trans (by simp)), localOrd_zpow, hπ, mul_one]
  have a1 := h0 (b ^ (e : ℤ) * p ^ (-od b)) (by rw [localOrd_mul, localOrd_zpow, localOrd_zpow, h1]; linarith)
  have a2 := h0 (b ^ (-e : ℤ) * p ^ (od b)) (by rw [localOrd_mul, localOrd_zpow, localOrd_zpow, h1]; linarith)
  rw [map_mul, map_zpow, map_zpow, localOrd_mul, localOrd_zpow, localOrd_zpow, h2] at a1 a2
  change e * od (n b) = _
  linarith
lemma ex_val (hf : IsCompletionExtension c f) {e : ℕ} (h : ∀ a, w.valuation L (c a) = v.valuation K a ^ e) (a : AdicCompletionAt v) :
    Valued.v (f a) = Valued.v a ^ e := by
  rw [← map_pow]
  exact dense_ext ((cont_val w).comp hf.1) ((cont_val v).comp (continuous_pow e))
    (fun a => by simp only [Function.comp, hf.2, map_pow, val_alg, h]) a
end abs
variable {x y z : Pt}
lemma localNorm_trans (h : x.FieldWithPlaceLe y) (h' : y.FieldWithPlaceLe z) (c : z.K) : x.nm y (y.nm z c) = x.nm z c := by
  obtain ⟨f, hf⟩ := (liesOver_of_le h).ex
  obtain ⟨g, hg⟩ := (liesOver_of_le h').ex
  rw [localNorm_eq_of_isCompletionExtension h.1 hf, localNorm_eq_of_isCompletionExtension h'.1 hg, localNorm_eq_of_isCompletionExtension (h.1.trans h'.1) (hg.comp hf)]
  let _ := f.toAlgebra
  let _ := g.toAlgebra
  let _ := (g.comp f).toAlgebra
  have : IsScalarTower x.K y.K z.K := .of_algebraMap_eq fun _ => rfl
  exact Algebra.norm_norm
lemma val_e (h : x.FieldWithPlaceLe y) (a : x.k) :
    y.v.valuation y.k (inc h.1 a) = x.v.valuation x.k a ^ (InertiaSubgroupOver y.k x.P).relIndex (InertiaSubgroupOver x.k x.P) := by
  let _ := (inc h.1).toAlgebra
  have : IsScalarTower x.k y.k Qb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : y.v.asIdeal.LiesOver x.v.asIdeal := ⟨(liesOver_of_le h).symm⟩
  have := y.v.isPrime
  refine (HeightOneSpectrum.valuation_liesOver y.k x.v y.v a).symm.trans (congrArg _ ?_)
  rw [Ideal.ramificationIdx'_eq_ramificationIdx _ _ x.v.ne_bot, ← y.ov, ← h.2,
    ram_eq, algebraFixingSubgroup_eq_galois, algebraFixingSubgroup_eq_galois, ← Subgroup.inf_relIndex_right (Gal y.k), InertiaSubgroupOver, InertiaSubgroupOver, inf_left_comm,
    inf_eq_left.2 (Gal_anti h.1)]
lemma decomposition_relIndex_eq_ramification_mul_inertiaDeg (h : x.FieldWithPlaceLe y) {f : ℕ} (f0 : 0 < f) (hf : ClassFieldAuxiliary.qq y.k x.P = ClassFieldAuxiliary.qq x.k x.P ^ f) :
    y.D.relIndex x.D = (InertiaSubgroupOver y.k x.P).relIndex (InertiaSubgroupOver x.k x.P) * f := by
  rw [← localWeilGroup_relIndex_eq_mul h.1 f0 hf, localWeilGroup_eq_inf_gal h.1, Subgroup.inf_relIndex_left, ab_D h, Subgroup.inf_relIndex_left]
  exact relIndex_eq_of_mul localWeilGroup_le_decomposition fun g hg => localWeilGroup_dense_in_decomposition y.k hg
lemma ord_localNorm_eq_inertiaDeg_mul (h : x.FieldWithPlaceLe y) {f : ℕ} (f0 : 0 < f) (hf : ClassFieldAuxiliary.qq y.k x.P = ClassFieldAuxiliary.qq x.k x.P ^ f)
    {a : x.Kˣ} {b : y.Kˣ} (e : (a : x.K) = x.nm y b) : od a = f * od b := by
  obtain ⟨g, hg⟩ := (liesOver_of_le h).ex
  have h1 := localOrd_completion_norm hg (ex_val hg (val_e h)) b
  have h2 := locDeg h ((isExt_iff h.1).2 hg)
  let _ := g.toAlgebra
  have := hg.fin
  have h3 : 0 < Module.finrank x.K y.K := Module.finrank_pos
  rw [← show a = Units.map (Algebra.norm x.K) b from Units.ext (e.trans (localNorm_eq_of_isCompletionExtension h.1 hg b))] at h1
  rw [decomposition_relIndex_eq_ramification_mul_inertiaDeg h f0 hf] at h2
  rw [h2] at h3
  erw [h2] at h1
  refine mul_left_cancel₀ (Nat.cast_ne_zero.2 (Nat.pos_of_mul_pos_right h3).ne') (h1.trans ?_)
  push_cast; ring
end L
end WeilGroupLocal
end
end
section
open scoped Matrix Classical
noncomputable section
namespace WeilGroupLocal
lemma sep_mod {R : Type} [Ring R] {ι : Type} [Fintype ι] (M : ι → Type) [∀ i, AddCommGroup (M i)]
    [∀ i, Module R (M i)] [∀ i, IsSimpleModule R (M i)]
    (h : ∀ i j, i ≠ j → ∀ f : M i →ₗ[R] M j, f = 0) (s : Finset (∀ i, M i)) (i₀ : ι) :
    ∃ r : R, ∀ m ∈ s, r • m = Pi.single i₀ (m i₀) := by
  let p : Module.End (Module.End R (∀ i, M i)) (∀ i, M i) :=
    { toFun := fun m => Pi.single i₀ (m i₀)
      map_add' := fun a b => by simp [Pi.single_add]
      map_smul' := fun φ m => by
        have key : ∀ i j, i ≠ j → ∀ y : M i, φ (Pi.single i y) j = 0 := fun i j hij y =>
          congrArg (fun f => f y) (h i j hij
            ((LinearMap.proj j).comp (φ.comp (LinearMap.single R M i))))
        show Pi.single i₀ (φ m i₀) = φ (Pi.single i₀ (m i₀))
        funext j
        by_cases hj : j = i₀
        · subst hj
          conv_lhs => rw [← Finset.univ_sum_single m]
          rw [Pi.single_eq_same, map_sum, Finset.sum_apply, Finset.sum_eq_single j]
          · intro b _ hb; exact key b j hb _
          · simp
        · rw [Pi.single_eq_of_ne hj, key _ _ (Ne.symm hj)] }
  obtain ⟨r, hr⟩ := jacobson_density p s
  exact ⟨r, fun m hm => (hr m hm).symm⟩
variable {E H : Type} [Field E] [Group H] {n n' : ℕ}
def toRep (ρ : H →* Mat n E) : Representation E H (Fin n → E) :=
  (Matrix.toLinAlgEquiv' (R := E) (n := Fin n)).toMonoidHom.comp ρ
lemma toRep_apply (ρ : H →* Mat n E) (g : H) (v) : toRep ρ g v = ρ g *ᵥ v := rfl
scoped[ComplementsTheory] attribute [simp] ComplementsTheory.WeilGroupLocal.toRep_apply
lemma Irred.simple {ρ : H →* Mat n E} (h : Irred ρ) :
    IsSimpleModule (MonoidAlgebra E H) (toRep ρ).asModule := by
  rw [← Representation.irreducible_iff_isSimpleModule_asModule]
  haveI : Nontrivial (Fin n → E) := by
    haveI : Nonempty (Fin n) := ⟨⟨0, h.1⟩⟩
    infer_instance
  refine { exists_pair_ne := ⟨⊥, ⊤, fun e => ?_⟩, eq_bot_or_eq_top := fun U => ?_ }
  · exact bot_ne_top (congrArg Subrepresentation.toSubmodule e)
  · refine (h.2 U.toSubmodule fun g v hv => U.apply_mem_toSubmodule g hv).imp ?_ ?_ <;>
      exact fun e => Subrepresentation.toSubmodule_injective e
lemma Irred.schur {ρ : H →* Mat n E} {ρ' : H →* Mat n' E} (h : Irred ρ) (h' : Irred ρ')
    (A : Matrix (Fin n) (Fin n') E) (hA : ∀ g, ρ g * A = A * ρ' g) :
    A = 0 ∨ ∃ B : Matrix (Fin n') (Fin n) E, A * B = 1 ∧ B * A = 1 := by
  rcases h'.2 (LinearMap.ker A.mulVecLin) (fun g v hv => by
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
    rw [Matrix.mulVec_mulVec, ← hA, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]) with hk | hk
  · rcases h.2 (LinearMap.range A.mulVecLin) (by
      rintro g _ ⟨v, rfl⟩
      exact ⟨ρ' g *ᵥ v, by simp [Matrix.mulVec_mulVec, hA]⟩) with hr | hr
    · left
      rw [LinearMap.range_eq_bot] at hr
      exact Matrix.toLin'.injective (by rw [map_zero]; exact hr)
    · right
      let e := LinearEquiv.ofBijective A.mulVecLin
        ⟨LinearMap.ker_eq_bot.1 hk, LinearMap.range_eq_top.1 hr⟩
      refine ⟨LinearMap.toMatrix' e.symm.toLinearMap, ?_, ?_⟩ <;> apply Matrix.toLin'.injective <;>
        rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one] <;>
        refine LinearMap.ext fun v => ?_
      · exact e.apply_symm_apply v
      · exact e.symm_apply_apply v
  · left
    rw [LinearMap.ker_eq_top] at hk
    exact Matrix.toLin'.injective (by rw [map_zero]; exact hk)
lemma Irred.scalar [IsAlgClosed E] {ρ : H →* Mat n E} (h : Irred ρ) (A : Mat n E)
    (hA : ∀ g, ρ g * A = A * ρ g) : ∃ c : E, A = c • (1 : Mat n E) := by
  haveI : Nonempty (Fin n) := ⟨⟨0, h.1⟩⟩
  obtain ⟨c, hc⟩ := spectrum.nonempty_of_isAlgClosed_of_finiteDimensional E A
  refine ⟨c, ?_⟩
  rcases h.schur h (c • 1 - A) (fun g => by simp [mul_sub, sub_mul, hA]) with e | ⟨B, h1, h2⟩
  · exact (sub_eq_zero.1 e).symm
  · exact absurd ⟨⟨_, B, by rwa [Algebra.algebraMap_eq_smul_one], by
      rwa [Algebra.algebraMap_eq_smul_one]⟩, rfl⟩ (spectrum.mem_iff.1 hc)
def trc (ρ : H →* Mat n E) : H → E := fun g => (ρ g).trace
lemma linearIndependent_trace_family₂ [CharZero E] {ι : Type} [Fintype ι] (m : ι → ℕ) (ρ : ∀ i, H →* Mat (m i) E)
    (hi : ∀ i, Irred (ρ i))
    (h : ∀ i j, i ≠ j → ∀ A : Matrix (Fin (m i)) (Fin (m j)) E, (∀ g, ρ i g * A = A * ρ j g) → A = 0) :
    LinearIndependent E fun i => trc (ρ i) := by
  haveI := fun i => (hi i).simple
  rw [Fintype.linearIndependent_iff]
  intro c hc i₀
  obtain ⟨r, hr⟩ := sep_mod (R := MonoidAlgebra E H) (fun i => (toRep (ρ i)).asModule)
    (fun i j hij f => by
      let f' : (Fin (m i) → E) →ₗ[E] (Fin (m j) → E) := f.restrictScalars E
      have : LinearMap.toMatrix' f' = 0 := h j i hij.symm _ fun g => by
        apply Matrix.toLin'.injective
        rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
        refine LinearMap.ext fun v => ?_
        have := f.map_smul (MonoidAlgebra.single g 1) (show (toRep (ρ i)).asModule from v)
        rw [Representation.single_smul, Representation.single_smul, one_smul, one_smul] at this
        exact this.symm
      have h0 : f' = 0 := by simpa using this
      exact LinearMap.ext fun v => congrArg (fun φ => φ v) h0)
    (Finset.univ.image fun p : Σ i, Fin (m i) =>
      Pi.single p.1 (Pi.single p.2 (1 : E) : Fin (m p.1) → E)) i₀
  have e : ∀ i, (MonoidAlgebra.lift E _ H (ρ i) r) = if i = i₀ then 1 else 0 := fun i => by
    ext a b
    have := congrFun (hr _ (Finset.mem_image_of_mem _ (Finset.mem_univ ⟨i, b⟩))) i
    simp only [Pi.smul_apply, Pi.single_eq_same] at this
    have h2 : (toRep (ρ i)).asAlgebraHom r (Pi.single b 1) = (MonoidAlgebra.lift E _ H (ρ i) r) *ᵥ Pi.single b 1 := by
      clear this hr
      generalize (Pi.single b 1 : Fin (m i) → E) = v
      induction r using MonoidAlgebra.induction_linear with
      | zero => simp
      | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy, Matrix.add_mulVec]
      | single g a => simp [Matrix.smul_mulVec]
    erw [Pi.single_eq_same] at this
    have h3 := congrFun (h2.symm.trans this) a
    rw [Matrix.mulVec_single_one] at h3
    refine h3.trans ?_
    by_cases hi : i = i₀
    · subst hi; erw [Pi.single_eq_same, Pi.single_eq_same]; simp [Pi.single_apply, Matrix.one_apply]
    · erw [Pi.single_eq_of_ne hi, if_neg hi]; rfl
  have : ∑ i, c i * (MonoidAlgebra.lift E _ H (ρ i) r).trace = 0 := by
    clear e hr
    induction r using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, Matrix.trace_add, mul_add, Finset.sum_add_distrib, hx, hy, add_zero]
    | single g a =>
      have := congrFun hc g
      simp only [Finset.sum_apply, Pi.smul_apply, trc, smul_eq_mul, Pi.zero_apply] at this
      rw [← mul_zero a, ← this, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by simp; ring
  rw [Finset.sum_eq_single i₀ (fun b _ hb => by simp [e, hb]) (by simp), e] at this
  simpa [(hi i₀).1.ne'] using this
theorem bn' [CharZero E] {ρ : H →* Mat n E} {ρ' : H →* Mat n' E} (h : Irred ρ) (h' : Irred ρ')
    (e : trc ρ = trc ρ') : ∃ (A : Matrix (Fin n) (Fin n') E) (B : Matrix (Fin n') (Fin n) E),
    A * B = 1 ∧ B * A = 1 ∧ ∀ g, ρ g * A = A * ρ' g := by
  by_contra hc
  have := linearIndependent_trace_family₂ (ι := Bool) (fun b => Bool.rec n n' b) (fun b => Bool.rec ρ ρ' b)
    (fun b => Bool.rec h h' b) (by
      rintro (_ | _) (_ | _) hij A hA
      · exact absurd rfl hij
      · exact (h.schur h' A hA).resolve_right fun ⟨B, h1, h2⟩ => hc ⟨A, B, h1, h2, hA⟩
      · refine (h'.schur h A hA).resolve_right fun ⟨B, h1, h2⟩ => hc ⟨B, A, h2, h1, fun g => ?_⟩
        have hA : ρ' g * A = A * ρ g := hA g
        calc ρ g * B = B * A * ρ g * B := by rw [h2, one_mul]
          _ = B * ρ' g * (A * B) := by rw [Matrix.mul_assoc B A, ← hA]; simp only [Matrix.mul_assoc]
          _ = _ := by rw [h1, Matrix.mul_one]
      · exact absurd rfl hij)
  exact absurd (this.injective (a₁ := false) (a₂ := true) e) (by simp)
lemma multiset_map_sum_injective_of_linearIndependent [CharZero E] {α V : Type} [AddCommGroup V] [Module E V] {f : α → V}
    (h : LinearIndependent E f) : Function.Injective fun M : Multiset α => (M.map f).sum := by
  have key : ∀ M : Multiset α, (M.map f).sum =
      Finsupp.linearCombination E f (M.toFinsupp.mapRange (Nat.cast : ℕ → E) Nat.cast_zero) := by
    intro M
    induction M using Multiset.induction_on with
    | empty => simp
    | cons a M ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, ih, ← Multiset.singleton_add, map_add,
        Finsupp.mapRange_add (by simp), map_add]
      simp
  intro M M' e
  simp only [key] at e
  ext a
  have := congrArg (fun x => x a) (h e)
  simpa using this
end WeilGroupLocal
end
end
section
open scoped Matrix Classical
noncomputable section
namespace WeilGroupLocal
variable {E H : Type} [Field E] [Group H] {n n' a b : ℕ}
def Coef (A : Subalgebra E (H → E)) (ρ : H →* Mat n E) : Prop := ∀ i j, (fun g => ρ g i j) ∈ A
def IsCharacterWithCoefficients (A : Subalgebra E (H → E)) (n : ℕ) (θ : H → E) : Prop :=
  ∃ ρ : H →* Mat n E, Coef A ρ ∧ θ = trc ρ
def IsIrreducibleCharacterWithCoefficients (A : Subalgebra E (H → E)) (θ : H → E) : Prop :=
  ∃ (n : ℕ) (ρ : H →* Mat n E), Coef A ρ ∧ Irred ρ ∧ θ = trc ρ
def Stab (X : Mat n E) (U : Submodule E (Fin n → E)) : Prop := ∀ v ∈ U, X *ᵥ v ∈ U
lemma ext_mv {X Y : Matrix (Fin a) (Fin b) E} (h : ∀ v, X *ᵥ v = Y *ᵥ v) : X = Y :=
  Matrix.toLin'.injective (LinearMap.ext h)
def cmp (ρ : H →* Mat n E) (R : Matrix (Fin a) (Fin n) E) (I : Matrix (Fin n) (Fin a) E)
    (h1 : R * I = 1) (h : ∀ g g', R * ρ g * (I * R) * ρ g' * I = R * ρ g * ρ g' * I) : H →* Mat a E where
  toFun g := R * ρ g * I
  map_one' := by simp [h1]
  map_mul' g g' := by
    have := h g g'
    simp only [Matrix.mul_assoc, map_mul] at this ⊢
    exact this.symm
lemma Coef.mul_rep_mul_entry_mem {A : Subalgebra E (H → E)} {ρ : H →* Mat n E} (hA : Coef A ρ)
    (R : Matrix (Fin a) (Fin n) E) (I : Matrix (Fin n) (Fin b) E) (i j) :
    (fun g => (R * ρ g * I) i j) ∈ A := by
  have : (fun g => (R * ρ g * I) i j) = ∑ k, ∑ l, (R i l * I k j) • fun g => ρ g l k := by
    funext g
    simp only [Matrix.mul_apply, Finset.sum_apply, Finset.sum_mul, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [this]
  exact A.sum_mem fun _ _ => A.sum_mem fun _ _ => A.smul_mem (hA _ _) _
lemma exists_split (U : Submodule E (Fin n → E)) : ∃ (a b : ℕ) (R₁ : Matrix (Fin a) (Fin n) E)
    (I₁ : Matrix (Fin n) (Fin a) E) (R₂ : Matrix (Fin b) (Fin n) E) (I₂ : Matrix (Fin n) (Fin b) E),
    a = Module.finrank E U ∧ a + b = n ∧ R₁ * I₁ = 1 ∧ R₂ * I₂ = 1 ∧ I₁ * R₁ + I₂ * R₂ = 1 ∧
      LinearMap.range I₁.mulVecLin = U ∧ ∀ v ∈ U, R₂ *ᵥ v = 0 := by
  obtain ⟨W, hW⟩ := U.exists_isCompl
  let e := (Module.finBasis E U).equivFun
  let f := (Module.finBasis E W).equivFun
  refine ⟨_, _, LinearMap.toMatrix' (e.toLinearMap ∘ₗ U.projectionOnto W hW),
    LinearMap.toMatrix' (U.subtype ∘ₗ e.symm.toLinearMap),
    LinearMap.toMatrix' (f.toLinearMap ∘ₗ W.projectionOnto U hW.symm),
    LinearMap.toMatrix' (W.subtype ∘ₗ f.symm.toLinearMap), rfl, ?_, ext_mv fun v => ?_, ext_mv fun v => ?_,
    ext_mv fun v => ?_, ?_, fun v hv => ?_⟩
  · simpa using Submodule.finrank_add_eq_of_isCompl hW
  · simp [← Matrix.mulVec_mulVec]
  · simp [← Matrix.mulVec_mulVec]
  · simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec, Matrix.one_mulVec]
    simpa using Submodule.projection_add_projection_eq_self hW v
  · rw [← Matrix.toLin'_apply', Matrix.toLin'_toMatrix', LinearMap.range_comp]; simp
  · rw [LinearMap.toMatrix'_mulVec]
    simp [Submodule.projectionOnto_apply_of_mem_right hW.symm hv]
lemma Stab.mul_eq {X : Mat n E} {R : Matrix (Fin a) (Fin n) E} {I : Matrix (Fin n) (Fin a) E}
    (h1 : R * I = 1) (h : Stab X (LinearMap.range I.mulVecLin)) : I * R * X * I = X * I :=
  ext_mv fun v => by
    obtain ⟨w, hw⟩ := h (I *ᵥ v) ⟨v, rfl⟩
    simp only [Matrix.mulVecLin_apply] at hw
    simp only [← Matrix.mulVec_mulVec, ← hw]
    rw [Matrix.mulVec_mulVec w, h1, Matrix.one_mulVec]
lemma split (ρ : H →* Mat n E) (U : Submodule E (Fin n → E)) (hU : ∀ g, Stab (ρ g) U) :
    ∃ (a b : ℕ) (ρ₁ : H →* Mat a E) (ρ₂ : H →* Mat b E) (R : Matrix (Fin a) (Fin n) E)
      (I : Matrix (Fin n) (Fin a) E), a = Module.finrank E U ∧ a + b = n ∧ R * I = 1 ∧
      LinearMap.range I.mulVecLin = U ∧ (∀ g, ρ₁ g = R * ρ g * I) ∧ trc ρ = trc ρ₁ + trc ρ₂ ∧
      ∀ A, Coef A ρ → Coef A ρ₁ ∧ Coef A ρ₂ := by
  obtain ⟨a, b, R₁, I₁, R₂, I₂, ha, hab, h1, h2, h3, h4, h5⟩ := exists_split U
  have h6 : ∀ g, R₂ * ρ g * I₁ = 0 := fun g => ext_mv fun v => by
    simp only [← Matrix.mulVec_mulVec, Matrix.zero_mulVec]
    exact h5 _ (hU g _ (h4 ▸ ⟨v, rfl⟩))
  refine ⟨a, b, cmp ρ R₁ I₁ h1 fun g g' => ?_, cmp ρ R₂ I₂ h2 fun g g' => ?_, R₁, I₁, ha, hab, h1, h4,
    fun _ => rfl, funext fun g => ?_, fun A hA => ⟨hA.mul_rep_mul_entry_mem _ _, hA.mul_rep_mul_entry_mem _ _⟩⟩
  · have := Stab.mul_eq h1 (h4 ▸ hU g')
    simp only [Matrix.mul_assoc] at this ⊢
    rw [this]
  · rw [eq_sub_of_add_eq' h3, Matrix.mul_sub, ← Matrix.mul_assoc _ I₁, h6]; simp
  · show (ρ g).trace = (R₁ * ρ g * I₁).trace + (R₂ * ρ g * I₂).trace
    rw [Matrix.trace_mul_cycle R₁, Matrix.trace_mul_cycle R₂, ← Matrix.trace_add, ← add_mul, h3, one_mul]
theorem IsCharacterWithCoefficients.dec {A : Subalgebra E (H → E)} : ∀ (n : ℕ) (θ : H → E), IsCharacterWithCoefficients A n θ →
    ∃ M : Multiset (H → E), (∀ a ∈ M, IsIrreducibleCharacterWithCoefficients A a) ∧ M.sum = θ ∧ (0 < n → M ≠ 0) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rintro _ ⟨ρ, hA, rfl⟩
  by_cases hn : n = 0
  · subst hn
    exact ⟨0, by simp, funext fun g => by simp [trc, Matrix.trace], by simp⟩
  by_cases hi : Irred ρ
  · exact ⟨{trc ρ}, fun a ha => ⟨n, ρ, hA, hi, Multiset.mem_singleton.1 ha⟩, by simp, by simp⟩
  simp only [Irred, not_and, not_forall, not_or] at hi
  obtain ⟨U, hU, h0, h1⟩ := hi (Nat.pos_of_ne_zero hn)
  obtain ⟨a, b, ρ₁, ρ₂, R, I, ha, hab, -, -, -, h4, h5⟩ := split ρ U hU
  have ha0 : 0 < a := ha ▸ Nat.pos_of_ne_zero fun e => h0 (Submodule.finrank_eq_zero.1 e)
  have ha1 : a < n := by simpa [ha] using Submodule.finrank_lt h1
  obtain ⟨M, m1, m2, m3⟩ := ih a ha1 _ ⟨ρ₁, (h5 A hA).1, rfl⟩
  obtain ⟨M', m1', m2', -⟩ := ih b (by omega) _ ⟨ρ₂, (h5 A hA).2, rfl⟩
  refine ⟨M + M', fun x hx => (Multiset.mem_add.1 hx).elim (m1 x) (m1' x), by simp [m2, m2', h4], fun _ e => ?_⟩
  exact m3 ha0 (add_eq_zero.1 e).1
end WeilGroupLocal
end
end
section
open scoped Matrix Classical Kronecker
open TB9
noncomputable section
namespace WeilGroupLocal
section
variable {E H : Type} [Field E] [Group H] {n n' : ℕ}
lemma exists_fin {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : H →* Matrix ι ι E) {m : ℕ}
    (hm : Fintype.card ι = m) : ∃ (ρ' : H →* Mat m E) (e : Fin m → ι),
    (∀ g i j, ρ' g i j = ρ g (e i) (e j)) ∧ (∀ g, ρ g = 1 → ρ' g = 1) ∧ ∀ g, (ρ' g).trace = (ρ g).trace := by
  let e := Fintype.equivFinOfCardEq hm
  refine ⟨(Matrix.reindexAlgEquiv E E e).toMonoidHom.comp ρ, e.symm, fun _ _ _ => rfl,
    fun g hg => by simp [hg], fun g => ?_⟩
  simp only [Matrix.trace]
  exact Equiv.sum_comp e.symm fun i => ρ g i i
def twR (χ : H →* E) (ρ : H →* Mat n E) : H →* Mat n E where
  toFun g := χ g • ρ g
  map_one' := by simp
  map_mul' g h := by simp [smul_smul, mul_comm]
lemma twistRep_apply₃ (χ : H →* E) (ρ : H →* Mat n E) (g : H) : twR χ ρ g = χ g • ρ g := rfl
lemma Irred.tw {ρ : H →* Mat n E} (h : Irred ρ) (χ : H →* E) : Irred (twR χ ρ) :=
  ⟨h.1, fun V hV => h.2 V fun g v hv => by
    have := V.smul_mem (χ g⁻¹) (hV g v hv)
    rwa [twistRep_apply₃, Matrix.smul_mulVec, smul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul] at this⟩
lemma irred_one (ρ : H →* Mat 1 E) : Irred ρ :=
  ⟨one_pos, fun V _ => (isSimpleModule_iff_finrank_eq_one.2 (by simp)).eq_bot_or_eq_top V⟩
lemma Irred.eq_one [IsAlgClosed E] {ρ : H →* Mat n E} (h : Irred ρ)
    (hc : ∀ g g', ρ g * ρ g' = ρ g' * ρ g) : n = 1 := by
  have hv : (Pi.single ⟨0, h.1⟩ 1 : Fin n → E) ≠ 0 := by simp
  rcases h.2 (E ∙ Pi.single ⟨0, h.1⟩ 1) (fun g v hv => by
    obtain ⟨c, hc⟩ := h.scalar (ρ g) fun g' => hc g' g
    rw [hc, Matrix.smul_mulVec, Matrix.one_mulVec]; exact Submodule.smul_mem _ _ hv) with e | e
  · exact absurd (Submodule.span_singleton_eq_bot.1 e) hv
  · have := finrank_span_singleton (K := E) hv
    rw [e] at this; simpa using this
end
structure Reps {Γ T : Type} [Group Γ] (S U : Subgroup Γ) (r : T → Γ) : Prop where
  mem : ∀ t, r t ∈ S
  ex : ∀ s ∈ S, ∃ t, (r t)⁻¹ * s ∈ U
  inj : ∀ t t', (r t)⁻¹ * r t' ∈ U → t = t'
section
variable {Γ T T' : Type} [Group Γ] {S U : Subgroup Γ} {r : T → Γ} {r' : T' → Γ}
lemma Reps.equiv (h : Reps S U r) (h' : Reps S U r') : ∃ e : T ≃ T', ∀ t, (r' (e t))⁻¹ * r t ∈ U := by
  choose e he using fun t => h'.ex _ (h.mem t)
  refine ⟨Equiv.ofBijective e ⟨fun a b hab => h.inj _ _ ?_, fun t' => ?_⟩, he⟩
  · have := U.mul_mem (U.inv_mem (he a)) (hab ▸ he b)
    simpa [mul_assoc] using this
  · obtain ⟨t, ht⟩ := h.ex _ (h'.mem t')
    exact ⟨t, h'.inj _ _ (by simpa [mul_assoc] using U.mul_mem (he t) ht)⟩
lemma Reps.sum_eq [Fintype T] [Fintype T'] (h : Reps S U r) (h' : Reps S U r') {M : Type} [AddCommMonoid M]
    (F : Γ → M) (hF : ∀ s ∈ S, ∀ u ∈ S, u ∈ U → F (s * u) = F s) : ∑ t, F (r t) = ∑ t, F (r' t) := by
  obtain ⟨e, he⟩ := h.equiv h'
  refine Fintype.sum_equiv e _ _ fun t => ?_
  rw [← hF _ (h'.mem _) _ (S.mul_mem (S.inv_mem (h'.mem _)) (h.mem t)) (he t)]; simp
lemma reps_out (S U : Subgroup Γ) : Reps S U fun x : S ⧸ U.subgroupOf S => (x.out : Γ) where
  mem x := x.out.2
  ex s hs := ⟨((⟨s, hs⟩ : S) : S ⧸ _), Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 (Quotient.out_eq _))⟩
  inj x y h := by
    rw [← Quotient.out_eq x, ← Quotient.out_eq y]
    exact QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 h)
lemma Reps.card [Fintype T] (h : Reps S U r) : Fintype.card T = U.relIndex S := by
  obtain ⟨e, -⟩ := h.equiv (reps_out S U)
  rw [← Nat.card_eq_fintype_card, Nat.card_congr e]; rfl
lemma exists_reps (S U : Subgroup Γ) (h : (U.subgroupOf S).FiniteIndex) :
    ∃ (T : Type) (_ : Fintype T) (r : T → Γ), Reps S U r :=
  ⟨_, Fintype.ofFinite _, _, reps_out S U⟩
lemma Reps.mul_left (h : Reps S U r) {s : Γ} (hs : s ∈ S) : Reps S U fun t => s * r t where
  mem t := S.mul_mem hs (h.mem t)
  ex x hx := by simpa [mul_assoc] using h.ex _ (S.mul_mem (S.inv_mem hs) hx)
  inj t t' e := h.inj t t' (by simpa [mul_assoc] using e)
lemma Reps.conj (h : Reps S U r) [hU : U.Normal] {s : Γ} (hs : ∀ x, s⁻¹ * x * s ∈ S ↔ x ∈ S) :
    Reps S U fun t => s⁻¹ * r t * s where
  mem t := (hs _).2 (h.mem t)
  ex x hx := by
    obtain ⟨t, ht⟩ := h.ex (s * x * s⁻¹) ((hs _).1 (by simpa [mul_assoc] using hx))
    exact ⟨t, by simpa [mul_assoc] using hU.conj_mem _ ht s⁻¹⟩
  inj t t' e := h.inj t t' (by simpa [mul_assoc] using hU.conj_mem _ e s)
lemma Reps.sum_sub [Fintype T] [Fintype T'] {S' : Subgroup Γ} (h : Reps S U r) (h' : Reps S' U r')
    (hle : S' ≤ S) (hU : ∀ u ∈ S, u ∈ U → u ∈ S') {M : Type} [AddCommMonoid M]
    (F : Γ → M) (hF : ∀ s ∈ S, ∀ u ∈ S, u ∈ U → F (s * u) = F s) (h0 : ∀ s ∉ S', F s = 0) :
    ∑ t, F (r t) = ∑ t, F (r' t) := by
  have h2 : Reps S' U fun t : {t // r t ∈ S'} => r t :=
    ⟨fun t => t.2, fun s hs => by
      obtain ⟨t, ht⟩ := h.ex s (hle hs)
      have := hU _ (S.mul_mem (S.inv_mem (h.mem t)) (hle hs)) ht
      exact ⟨⟨t, by simpa using S'.mul_mem hs (S'.inv_mem this)⟩, ht⟩,
      fun t t' e => Subtype.ext (h.inj _ _ e)⟩
  rw [← h2.sum_eq h' F fun s hs u hu => hF s (hle hs) u (hle hu),
    ← Finset.sum_subtype (Finset.univ.filter fun t => r t ∈ S') (by simp) fun t => F (r t),
    Finset.sum_filter_of_ne fun t _ e => by_contra fun hc => e (h0 _ hc)]
end
section
variable {A : Type} [Zero A] {H : Subgroup G}
lemma extendByZero_of_mem₅ (f : H → A) {g : G} (h : g ∈ H) : extendByZero₄ f g = f ⟨g, h⟩ := dif_pos h
lemma extendByZero_coe₃ (f : H → A) (g : H) : extendByZero₄ f (g : G) = f g := dif_pos g.2
scoped[ComplementsTheory] attribute [simp] ComplementsTheory.WeilGroupLocal.extendByZero_coe₃
lemma extendByZero_of_not_mem₂ (f : H → A) {g : G} (h : g ∉ H) : extendByZero₄ f g = 0 := dif_neg h
end
variable {E T : Type} [Field E] {n : ℕ} {S U : Subgroup G} {r : T → G}
lemma extendByZero_mul_left (ρ : U →* Mat n E) (u : U) (g : G) : extendByZero₄ ρ (u * g) = ρ u * extendByZero₄ ρ g := by
  by_cases h : g ∈ U
  · rw [extendByZero_of_mem₅ _ h, extendByZero_of_mem₅ _ (U.mul_mem u.2 h), ← map_mul]; rfl
  · rw [extendByZero_of_not_mem₂ _ h, extendByZero_of_not_mem₂ _ fun e => h ((U.mul_mem_cancel_left u.2).1 e), mul_zero]
lemma character_eq_trace_extendByZero (ρ : U →* Mat n E) (g : G) : ch ρ g = (extendByZero₄ ρ g).trace := by
  by_cases h : g ∈ U
  · rw [ch, extendByZero_of_mem₅ _ h, extendByZero_of_mem₅ _ h]
  · rw [ch, extendByZero_of_not_mem₂ _ h, extendByZero_of_not_mem₂ _ h, Matrix.trace_zero]
lemma extendedCharacter_conj (ρ : U →* Mat n E) {u : G} (hu : u ∈ U) (g : G) : ch ρ (u⁻¹ * g * u) = ch ρ g := by
  by_cases h : g ∈ U
  · have : u⁻¹ * g * u = ((⟨u, hu⟩⁻¹ * ⟨g, h⟩ * ⟨u, hu⟩ : U) : G) := rfl
    rw [this, ch, extendByZero_coe₃, extendByZero_of_mem₅ _ h, map_mul, map_mul, Matrix.trace_mul_cycle, ← map_mul]; simp
  · rw [ch, extendByZero_of_not_mem₂ _ h, extendByZero_of_not_mem₂ _ fun e => h ?_]
    simpa [mul_assoc] using U.mul_mem (U.mul_mem hu e) (U.inv_mem hu)
def inducedMatrixRep₂ [Fintype T] (h : Reps S U r) (ρ : U →* Mat n E) : S →* Matrix (T × Fin n) (T × Fin n) E where
  toFun g := Matrix.of fun p q => extendByZero₄ ρ ((r p.1)⁻¹ * g * r q.1) p.2 q.2
  map_one' := by
    ext ⟨t, i⟩ ⟨t', j⟩
    by_cases e : t = t'
    · subst e; simp [extendByZero_of_mem₅ _ U.one_mem, Matrix.one_apply, show (⟨1, U.one_mem⟩ : U) = 1 from rfl]
    · simp [extendByZero_of_not_mem₂ _ fun x => e (h.inj _ _ x), Matrix.one_apply, e]
  map_mul' g g' := by
    ext ⟨t, i⟩ ⟨t', j⟩
    obtain ⟨t₀, h0⟩ := h.ex _ (S.mul_mem (S.inv_mem g.2) (h.mem t))
    have h1 : (r t)⁻¹ * g * r t₀ ∈ U := by simpa [mul_assoc] using U.inv_mem h0
    simp only [Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single t₀, ← Matrix.mul_apply, extendByZero_of_mem₅ _ h1, ← extendByZero_mul_left]
    · simp [mul_assoc]
    · intro b _ hb
      rw [extendByZero_of_not_mem₂]; · simp
      exact fun e => hb (h.inj _ _ (by simpa [mul_assoc] using U.mul_mem h0 e)).symm
    · simp
lemma trace_inducedMatrixRep [Fintype T] (h : Reps S U r) (ρ : U →* Mat n E) (g : S) :
    (inducedMatrixRep₂ h ρ g).trace = ∑ t, ch ρ ((r t)⁻¹ * g * r t) := by
  simp only [character_eq_trace_extendByZero, Matrix.trace, Fintype.sum_prod_type]; rfl
lemma inducedCharacter_eq_sum₂ [Fintype T] (h : Reps S U r) (θ : G → ℂ) (hθ : ∀ u ∈ S, u ∈ U → ∀ g, θ (u⁻¹ * g * u) = θ g)
    {g : G} (hg : g ∈ S) : inducedCharacter₂ S U θ g = ∑ t, θ ((r t)⁻¹ * g * r t) := by
  obtain ⟨e, -⟩ := h.equiv (reps_out S U)
  have := Fintype.ofEquiv _ e
  rw [inducedCharacter₂, extendByZero_of_mem₅ _ hg, finsum_eq_sum_of_fintype,
    h.sum_eq (reps_out S U) (fun s => θ (s⁻¹ * g * s)) fun s _ u hu hu' => by
      rw [← hθ u hu hu' (s⁻¹ * g * s)]; simp [mul_assoc]]
  rfl
end WeilGroupLocal
end
end
section
open scoped Matrix Classical Kronecker
noncomputable section
namespace WeilGroupLocal
variable {E H T : Type} [Field E] [Group H] {n n' : ℕ} [Fintype T] {S U : Subgroup H} {r : T → H}
lemma avg_irr [IsAlgClosed E] [S.Normal] [U.Normal] (h : Reps S U r) {ρ : H →* Mat n E} (hi : Irred ρ)
    (hU : ∀ u ∈ S, u ∈ U → ρ u = 1) : ∑ t, ρ (r t) = 0 ∨ ∀ s ∈ S, ρ s = 1 := by
  have hF : ∀ s ∈ S, ∀ u ∈ S, u ∈ U → ρ (s * u) = ρ s := fun s _ u hu hu' => by simp [hU u hu hu']
  obtain ⟨c, hc⟩ := hi.scalar (∑ t, ρ (r t)) fun g => by
    conv_lhs => rw [h.sum_eq (h.conj (s := g) fun x => ⟨fun e => by
      simpa [mul_assoc] using Subgroup.Normal.conj_mem ‹S.Normal› _ e g, fun e => by
      simpa using Subgroup.Normal.conj_mem ‹S.Normal› _ e g⁻¹⟩) ρ hF]
    simp only [Finset.mul_sum, Finset.sum_mul, ← map_mul, ← mul_assoc, mul_inv_cancel, one_mul]
  by_cases h0 : c = 0
  · left; simp [hc, h0]
  · right; intro s hs
    have := h.sum_eq (h.mul_left hs) ρ hF
    simp only [map_mul, ← Finset.mul_sum, hc, mul_smul_comm, mul_one] at this
    exact (smul_right_injective _ h0 this).symm
lemma norm_one_of_bdd (χ : H →* ℂ) (C : ℝ) (h : ∀ g, ‖χ g‖ ≤ C) (g : H) : ‖χ g‖ = 1 := by
  have key : ∀ g, ‖χ g‖ ≤ 1 := fun g => by
    by_contra hc
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt C (not_le.1 hc)
    have := h (g ^ m)
    rw [map_pow, norm_pow] at this; linarith
  have h2 : ‖χ g‖ * ‖χ g⁻¹‖ = 1 := by rw [← norm_mul, ← map_mul]; simp
  nlinarith [key g, key g⁻¹, norm_nonneg (χ g), norm_nonneg (χ g⁻¹)]
end WeilGroupLocal
end
end
section
open scoped Matrix Classical Pointwise
open TB9 TC9
noncomputable section
namespace WeilGroupLocal
lemma exists_big {ι : Type} [Finite ι] (N : ι → Fld) (h : ∀ i, FiniteDimensional ℚ (N i)) :
    ∃ N' : Fld, FiniteDimensional ℚ N' ∧ (Gal N').Normal ∧ ∀ i, Gal N' ≤ Gal (N i) := by
  have : FiniteDimensional ℚ ↥(⨆ i, N i) := IntermediateField.finiteDimensional_iSup_of_finite
  obtain ⟨N', h1, h2, h3⟩ := exists_normal (⨆ i, N i)
  exact ⟨N', h1, ⟨fun a ha g => h3 g a ha⟩, fun i => Gal_anti ((le_iSup N i).trans h2)⟩
lemma exists_normal_gal_le_gal_both {N₁ N₂ : Fld} (h₁ : FiniteDimensional ℚ N₁) (h₂ : FiniteDimensional ℚ N₂) :
    ∃ N' : Fld, FiniteDimensional ℚ N' ∧ (Gal N').Normal ∧ Gal N' ≤ Gal N₁ ∧ Gal N' ≤ Gal N₂ := by
  obtain ⟨N, a, b, c⟩ := exists_big (fun b : Bool => Bool.rec N₁ N₂ b) (by rintro (_ | _) <;> assumption)
  exact ⟨N, a, b, c false, c true⟩
lemma gal_index (N : Fld) : (Gal N).index = Module.finrank ℚ N :=
  (IntermediateField.finrank_eq_fixingSubgroup_index Qb N).symm
lemma gal_finiteIndex_of_finiteDimensional {N : Fld} (h : FiniteDimensional ℚ N) : (Gal N).FiniteIndex :=
  ⟨by rw [gal_index]; exact Module.finrank_pos.ne'⟩
variable {k : Fld} {P : Ideal AlgebraicIntegers₂} {n n' : ℕ} {b : Prop}
def AA (b : Prop) (k : Fld) (P : Ideal AlgebraicIntegers₂) : Subalgebra ℂ (WW k P → ℂ) where
  carrier := {f | (∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ σ : WW k P, (σ : G) ∈ InertiaSubgroupOver k P → (σ : G) ∈ Gal N →
    ∀ g, f (σ * g) = f g) ∧ (b → ∃ C : ℝ, ∀ g, ‖f g‖ ≤ C)}
  mul_mem' := by
    rintro f f' ⟨⟨N, h1, h2⟩, h3⟩ ⟨⟨N', h1', h2'⟩, h3'⟩
    obtain ⟨M, a, -, c, d⟩ := exists_normal_gal_le_gal_both h1 h1'
    refine ⟨⟨M, a, fun σ x y g => by simp [h2 σ x (c y), h2' σ x (d y)]⟩, fun hb => ?_⟩
    obtain ⟨C, hC⟩ := h3 hb
    obtain ⟨C', hC'⟩ := h3' hb
    exact ⟨C * C', fun g => (norm_mul_le _ _).trans
      (mul_le_mul (hC g) (hC' g) (norm_nonneg _) ((norm_nonneg _).trans (hC g)))⟩
  add_mem' := by
    rintro f f' ⟨⟨N, h1, h2⟩, h3⟩ ⟨⟨N', h1', h2'⟩, h3'⟩
    obtain ⟨M, a, -, c, d⟩ := exists_normal_gal_le_gal_both h1 h1'
    refine ⟨⟨M, a, fun σ x y g => by simp [h2 σ x (c y), h2' σ x (d y)]⟩, fun hb => ?_⟩
    obtain ⟨C, hC⟩ := h3 hb
    obtain ⟨C', hC'⟩ := h3' hb
    exact ⟨C + C', fun g => (norm_add_le _ _).trans (add_le_add (hC g) (hC' g))⟩
  algebraMap_mem' c := ⟨⟨⊥, inferInstance, fun _ _ _ _ => rfl⟩, fun _ => ⟨‖c‖, fun _ => le_rfl⟩⟩
lemma coefficients_mem_iff_smooth_bounded {ρ : WW k P →* Mat n ℂ} : Coef (AA b k P) ρ ↔ Smooth ρ ∧ (b → Bdd ρ) := by
  constructor
  · intro h
    choose N h1 h2 using fun p : Fin n × Fin n => (h p.1 p.2).1
    obtain ⟨M, a, -, c⟩ := exists_big N h1
    refine ⟨⟨M, a, fun σ x y => ?_⟩, fun hb => ?_⟩
    · ext i j; simpa using h2 (i, j) σ x (c _ y) 1
    · choose C hC using fun p : Fin n × Fin n => (h p.1 p.2).2 hb
      obtain ⟨D, hD⟩ := Finite.exists_le C
      exact ⟨D, fun g i j => (hC (i, j) g).trans (hD _)⟩
  · rintro ⟨⟨N, h1, h2⟩, h3⟩ i j
    exact ⟨⟨N, h1, fun σ x y g => by simp [h2 σ x y]⟩, fun hb => (h3 hb).imp fun C hC g => hC g i j⟩
def IsBoundedSmoothWeilCharacter (b : Prop) (k : Fld) (P : Ideal AlgebraicIntegers₂) (n : ℕ) (θ : G → ℂ) : Prop :=
  ∃ ρ : WW k P →* Mat n ℂ, Smooth ρ ∧ (b → Bdd ρ) ∧ θ = ch ρ
lemma isBoundedSmoothWeilCharacter_iff {θ} : IsBoundedSmoothWeilCharacter b k P n θ ↔ ∃ f, IsCharacterWithCoefficients (AA b k P) n f ∧ θ = extendByZero₄ f :=
  ⟨fun ⟨ρ, h1, h2, h3⟩ => ⟨_, ⟨ρ, coefficients_mem_iff_smooth_bounded.2 ⟨h1, h2⟩, rfl⟩, h3⟩,
   fun ⟨_, ⟨ρ, h1, h2⟩, h3⟩ => ⟨ρ, (coefficients_mem_iff_smooth_bounded.1 h1).1, (coefficients_mem_iff_smooth_bounded.1 h1).2, by rw [h3, h2]; rfl⟩⟩
lemma isSmoothWeilCharacter_iff {θ} : IsCh k P n θ ↔ IsBoundedSmoothWeilCharacter False k P n θ :=
  ⟨fun ⟨ρ, h1, h2⟩ => ⟨ρ, h1, False.elim, h2⟩, fun ⟨ρ, h1, _, h2⟩ => ⟨ρ, h1, h2⟩⟩
lemma IrreducibleWeilCharacter.isB (a : IrreducibleWeilCharacter k P) : ∃ n, 0 < n ∧ IsBoundedSmoothWeilCharacter b k P n a.1 :=
  let ⟨n, ρ, h1, h2, h3, h4⟩ := a.2; ⟨n, h2.1, ρ, h1, fun _ => h3, h4⟩
section
variable {H : Subgroup G}
lemma extendByZero_add (f f' : H → ℂ) : extendByZero₄ (f + f') = extendByZero₄ f + extendByZero₄ f' := by
  funext g; by_cases h : g ∈ H <;> simp [extendByZero₄, h]
lemma extendByZero_zero : extendByZero₄ (0 : H → ℂ) = 0 := by funext g; simp [extendByZero₄]
lemma extendByZero_multiset_sum (M : Multiset (H → ℂ)) : extendByZero₄ M.sum = (M.map extendByZero₄).sum := by
  induction M using Multiset.induction_on with
  | empty => simp [extendByZero_zero]
  | cons a M ih => simp [extendByZero_add, ih]
lemma extendByZero_injective₂ {f f' : H → ℂ} (h : extendByZero₄ f = extendByZero₄ f') : f = f' := funext fun g => by
  simpa using congrFun h g
end
lemma IsBoundedSmoothWeilCharacter.one {θ} (h : IsBoundedSmoothWeilCharacter b k P n θ) : θ 1 = n := by
  obtain ⟨ρ, -, -, rfl⟩ := h
  exact (extendByZero_coe₃ _ (1 : WW k P)).trans (by simp)
lemma IsBoundedSmoothWeilCharacter.not_mem {θ} (h : IsBoundedSmoothWeilCharacter b k P n θ) {g} (hg : g ∉ WW k P) : θ g = 0 := by
  obtain ⟨ρ, -, -, rfl⟩ := h; exact extendByZero_of_not_mem₂ _ hg
variable (hW : T.Weil) (x : Pt)
include hW
def dg : x.W →* Multiplicative ℤ :=
  MonoidHom.mk' (fun w => Multiplicative.ofAdd (deg x.k x.P w)) fun a b => by
    simp [hW.mul x a a.2 b b.2, ofAdd_add]
lemma deg_one : deg x.k x.P 1 = 0 := congrArg Multiplicative.toAdd (map_one (dg hW x))
lemma weil_deg_inv {g} (hg : g ∈ x.W) : deg x.k x.P g⁻¹ = -deg x.k x.P g := by
  have := congrArg Multiplicative.toAdd (map_inv (dg hW x) ⟨g, hg⟩)
  exact this
lemma weil_deg_zpow₂ {g} (hg : g ∈ x.W) (j : ℤ) : deg x.k x.P (g ^ j) = j * deg x.k x.P g := by
  have := congrArg Multiplicative.toAdd (map_zpow (dg hW x) ⟨g, hg⟩ j)
  exact this
lemma q_ne : (x.q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by have := (hW.phi x).2.2.1; omega)
lemma nrm_add (z z' : ℂ) : nrm x.k x.P (z + z') = nrm x.k x.P z * nrm x.k x.P z' :=
  funext fun g => by simp only [nrm, Pi.mul_apply, mul_add]; exact Complex.cpow_add _ _ (q_ne hW x)
omit hW in
lemma nrm_zero : nrm k P 0 = 1 := funext fun g => by simp [nrm]
scoped[ComplementsTheory] attribute [simp] ComplementsTheory.WeilGroupLocal.nrm_zero
def weilNormPowHom (z : ℂ) : x.W →* ℂ where
  toFun w := nrm x.k x.P z w
  map_one' := by simp [nrm, deg_one hW]
  map_mul' a b := by
    simp only [nrm, Subgroup.coe_mul, hW.mul x a a.2 b b.2, Int.cast_add, add_mul]
    exact Complex.cpow_add _ _ (q_ne hW x)
lemma nrm_I (z : ℂ) {g} (hg : g ∈ InertiaSubgroupOver x.k x.P) : nrm x.k x.P z g = 1 := by
  simp [nrm, (hW.ker x g ((hW.le x).1 hg)).1.2 hg]
lemma norm_nrm (z : ℂ) (g) : ‖nrm x.k x.P z g‖ = (x.q : ℝ) ^ (deg x.k x.P g * z.re) := by
  rw [nrm, Complex.norm_natCast_cpow_of_pos (by have := (hW.phi x).2.2.1; unfold Pt.q at this; omega)]
  simp
lemma character_twist_weilNormPowHom (ρ : x.W →* Mat n ℂ) (z : ℂ) : ch (twR (weilNormPowHom hW x z) ρ) = ch ρ * nrm x.k x.P z := by
  funext g
  by_cases h : g ∈ x.W
  · simp [ch, extendByZero_of_mem₅ _ h, twR, weilNormPowHom, mul_comm]
  · simp [ch, extendByZero_of_not_mem₂ _ h]
variable {x}
lemma Smooth.tw {ρ : x.W →* Mat n ℂ} (h : Smooth ρ) (z : ℂ) : Smooth (twR (weilNormPowHom hW x z) ρ) :=
  h.imp fun N h => ⟨h.1, fun g a b => by simp [twR, weilNormPowHom, h.2 g a b, nrm_I hW x z a]⟩
lemma Bdd.tw {ρ : x.W →* Mat n ℂ} (h : Bdd ρ) {z : ℂ} (hz : z.re = 0) : Bdd (twR (weilNormPowHom hW x z) ρ) :=
  h.imp fun C h g i j => by simpa [twR, weilNormPowHom, norm_nrm hW, hz] using h g i j
theorem struct {ρ : x.W →* Mat n ℂ} (h1 : Smooth ρ) (h2 : Irred ρ) : ∃ N : Fld, FiniteDimensional ℚ N ∧
    ∃ z : ℂ, ∀ g : x.W, (g : G) ∈ Gal N → twR (weilNormPowHom hW x (-z)) ρ g = 1 := by
  obtain ⟨N₀, a, h1⟩ := h1
  obtain ⟨N, hN, hn, hle, -⟩ := exists_normal_gal_le_gal_both a a
  obtain ⟨d, hd⟩ := Int.subgroup_cyclic (Subgroup.toAddSubgroup' (((Gal N).subgroupOf x.W).map (dg hW x)))
  obtain ⟨w, hw, hwd⟩ : Multiplicative.ofAdd d ∈ ((Gal N).subgroupOf x.W).map (dg hW x) :=
    hd.ge (AddSubgroup.subset_closure rfl)
  have hwd : deg x.k x.P w = d := congrArg Multiplicative.toAdd hwd
  have hw : (w : G) ∈ Gal N := hw
  have hI : ∀ g : x.W, dg hW x g = 1 → (g : G) ∈ InertiaSubgroupOver x.k x.P := fun g e =>
    (hW.ker x g g.2).1.1 (congrArg Multiplicative.toAdd e)
  obtain ⟨c, hc⟩ := h2.scalar (ρ w) fun g => by
    have := h1 (g * w * g⁻¹ * w⁻¹) (hI _ (by simp)) (hle (mul_mem (hn.conj_mem _ hw g) (inv_mem hw)))
    rw [← map_mul, ← map_mul, ← one_mul (ρ (w * g)), ← this, ← map_mul]; simp
  have : Nonempty (Fin n) := ⟨⟨0, h2.1⟩⟩
  have hc0 : c ≠ 0 := by
    rintro rfl
    have : ρ w * ρ w⁻¹ = 1 := by rw [← map_mul]; simp
    simp [hc] at this
  obtain ⟨z, hz⟩ : ∃ z, nrm x.k x.P z w = c := by
    by_cases h0 : d = 0
    · refine ⟨0, ?_⟩
      have := h1 w ((hW.ker x w w.2).1.1 (hwd.trans h0)) (hle hw)
      rw [hc] at this
      simpa using (congrFun (congrFun this ‹Nonempty (Fin n)›.some) ‹Nonempty (Fin n)›.some).symm
    · refine ⟨Complex.log c / (Complex.log x.q * d), ?_⟩
      have hl : Complex.log x.q ≠ 0 := by
        rw [← Complex.natCast_log, Complex.ofReal_ne_zero]
        exact (Real.log_pos (by exact_mod_cast (hW.phi x).2.2.1)).ne'
      have hd0 : (d : ℂ) ≠ 0 := Int.cast_ne_zero.2 h0
      rw [nrm, Complex.cpow_def_of_ne_zero (q_ne hW x), hwd]
      conv_rhs => rw [← Complex.exp_log hc0]
      congr 1; field_simp
  refine ⟨N, hN, z, fun g hg => ?_⟩
  have e1 : twR (weilNormPowHom hW x (-z)) ρ w = 1 := by
    have := congrFun (nrm_add hW x (-z) z) w
    simp only [neg_add_cancel, nrm_zero, Pi.one_apply, Pi.mul_apply, hz] at this
    rw [twistRep_apply₃, hc, smul_smul]; exact (congrArg (· • (1 : Mat n ℂ)) this.symm).trans (one_smul _ _)
  obtain ⟨j, hj⟩ := AddSubgroup.mem_closure_singleton.1 (hd.le (show deg x.k x.P g ∈ _ from ⟨g, hg, rfl⟩))
  have hσ : ((w ^ (-j) * g : x.W) : G) ∈ InertiaSubgroupOver x.k x.P := (hW.ker x _ (w ^ (-j) * g).2).1.1 (by
    rw [Subgroup.coe_mul, hW.mul x _ (w ^ (-j)).2 _ g.2, Subgroup.coe_zpow, weil_deg_zpow₂ hW x w.2, hwd, ← hj]
    simp)
  have e2 : twR (weilNormPowHom hW x (-z)) ρ (w ^ (-j) * g) = 1 := by
    rw [twistRep_apply₃, h1 _ hσ (hle (mul_mem (zpow_mem hw _) hg))]
    simp only [weilNormPowHom, MonoidHom.coe_mk, OneHom.coe_mk, nrm_I hW x _ hσ, one_smul]
  have e3 : twR (weilNormPowHom hW x (-z)) ρ (w ^ (-j)) = 1 := congrArg Units.val
    (MonoidHom.mem_ker.1 ((twR (weilNormPowHom hW x (-z)) ρ).toHomUnits.ker.zpow_mem (x := w) (Units.ext e1) (-j)))
  rwa [map_mul, e3, one_mul] at e2
end WeilGroupLocal
end
end
section
open scoped Matrix Classical Pointwise
open TB9 TC9
noncomputable section
namespace WeilGroupLocal
variable {n n' : ℕ} {b : Prop}
lemma bdd_fin {H : Type} [Group H] (U : Subgroup H) [U.FiniteIndex] {ρ : H →* Mat n ℂ}
    (h : ∀ u ∈ U, ρ u = 1) : Bdd ρ := by
  obtain ⟨T, _, r, hr⟩ := exists_reps ⊤ U inferInstance
  obtain ⟨C, hC⟩ := Finite.exists_le fun p : T × Fin n × Fin n => ‖ρ (r p.1) p.2.1 p.2.2‖
  refine ⟨C, fun g i j => ?_⟩
  obtain ⟨t, ht⟩ := hr.ex g trivial
  have : ρ g = ρ (r t) := by rw [← mul_one (ρ (r t)), ← h _ ht, ← map_mul]; simp
  rw [this]; exact hC (t, i, j)
lemma Coef.det {E H : Type} [Field E] [Group H] {A : Subalgebra E (H → E)} {ρ : H →* Mat n E}
    (h : Coef A ρ) : (fun g => (ρ g).det) ∈ A := by
  have : (fun g => (ρ g).det) = ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : E) •
      ∏ i, fun g => ρ g (σ i) i := by
    funext g; simp [Matrix.det_apply', Finset.sum_apply, Finset.prod_apply]
  rw [this]
  exact A.sum_mem fun _ _ => A.smul_mem (A.prod_mem fun _ _ => h _ _) _
lemma multiset_map_sum_apply₂ {α X : Type} (M : Multiset α) (f : α → X → ℂ) (g : X) :
    (M.map f).sum g = (M.map fun a => f a g).sum := by
  induction M using Multiset.induction_on with
  | empty => rfl
  | cons a M ih => simp [ih]
variable (hW : T.Weil) {x : Pt}
include hW
lemma re_zero {ρ : x.W →* Mat n ℂ} {ρ' : x.W →* Mat n' ℂ} (s : Smooth ρ) (s' : Smooth ρ')
    (i : Irred ρ) (i' : Irred ρ') (h : Bdd ρ) (h' : Bdd ρ') {z : ℂ}
    (e : ch ρ = ch ρ' * nrm x.k x.P z) : z.re = 0 := by
  rw [← character_twist_weilNormPowHom hW] at e
  obtain ⟨A, B, h1, h2, h3⟩ := bn' i (i'.tw _) (extendByZero_injective₂ e)
  have c1 : Coef (AA True x.k x.P) (twR (weilNormPowHom hW x z) ρ') := fun i j => by
    have := (coefficients_mem_iff_smooth_bounded.2 ⟨s, fun _ : True => h⟩).mul_rep_mul_entry_mem B A i j
    simpa only [Matrix.mul_assoc, h3, ← Matrix.mul_assoc B, h2, one_mul] using this
  obtain ⟨C, hC⟩ := c1.det.2 trivial
  obtain ⟨C', hC'⟩ := (coefficients_mem_iff_smooth_bounded.2 ⟨s', fun _ : True => h'⟩).det.2 trivial
  have a1 := norm_one_of_bdd (Matrix.detMonoidHom.comp (twR (weilNormPowHom hW x z) ρ')) C hC ⟨_, (hW.phi x).1⟩
  have a2 := norm_one_of_bdd (Matrix.detMonoidHom.comp ρ') C' hC' ⟨_, (hW.phi x).1⟩
  simp only [MonoidHom.comp_apply, Matrix.coe_detMonoidHom, twistRep_apply₃, Matrix.det_smul, norm_mul,
    norm_pow, Fintype.card_fin] at a1 a2
  rw [a2, mul_one, pow_eq_one_iff_of_nonneg (norm_nonneg _) i'.1.ne'] at a1
  have a3 : (x.q : ℝ) ^ ((deg x.k x.P (Phi x.k x.P) : ℝ) * z.re) = (x.q : ℝ) ^ (0 : ℝ) := by
    rw [← norm_nrm hW, Real.rpow_zero]; exact a1
  have hq : (1 : ℝ) < x.q := by exact_mod_cast (hW.phi x).2.2.1
  rw [Real.rpow_right_inj (by linarith) hq.ne', (hW.phi x).2.1] at a3
  simpa using a3
lemma irr_form {ρ : x.W →* Mat n ℂ} (s : Smooth ρ) (i : Irred ρ) : ∃ (N : Fld) (z : ℂ)
    (ρ₀ : x.W →* Mat n ℂ), FiniteDimensional ℚ N ∧ (∀ g : x.W, (g : G) ∈ Gal N → ρ₀ g = 1) ∧ Irred ρ₀ ∧
    Smooth ρ₀ ∧ Bdd ρ₀ ∧ ch ρ = ch ρ₀ * nrm x.k x.P z := by
  obtain ⟨N, hN, z, h⟩ := struct hW s i
  have := gal_finiteIndex_of_finiteDimensional hN
  refine ⟨N, z, _, hN, h, i.tw _, s.tw hW _, bdd_fin ((Gal N).subgroupOf x.W) h, ?_⟩
  rw [character_twist_weilNormPowHom, mul_assoc, ← nrm_add hW]; simp
lemma isIrr_tw (a : IrreducibleWeilCharacter x.k x.P) {z : ℂ} (hz : z.re = 0) : IsIrr x.k x.P (a.1 * nrm x.k x.P z) := by
  obtain ⟨n, ρ, h1, h2, h3, h4⟩ := a.2
  exact ⟨n, _, h1.tw hW z, h2.tw _, h3.tw hW hz, by rw [character_twist_weilNormPowHom, h4]⟩
lemma irr_form' {ρ : x.W →* Mat n ℂ} (s : Smooth ρ) (i : Irred ρ) :
    ∃ a : IrreducibleWeilCharacter x.k x.P × ℝ, ch ρ = a.1.1 * nrm x.k x.P a.2 := by
  obtain ⟨N, z, ρ₀, -, -, h1, h2, h3, h4⟩ := irr_form hW s i
  refine ⟨(⟨_, isIrr_tw hW ⟨_, n, ρ₀, h2, h1, h3, rfl⟩ (z := z.im * Complex.I) (by simp)⟩, z.re), ?_⟩
  rw [h4, mul_assoc, ← nrm_add hW, add_comm, Complex.re_add_im]
lemma IrreducibleWeilCharacter.fin (a : IrreducibleWeilCharacter x.k x.P) : ∃ (n : ℕ) (N : Fld) (t : ℝ) (ρ₀ : x.W →* Mat n ℂ),
    FiniteDimensional ℚ N ∧ (∀ g : x.W, (g : G) ∈ Gal N → ρ₀ g = 1) ∧ Irred ρ₀ ∧
    a.1 = ch ρ₀ * nrm x.k x.P (t * Complex.I) := by
  obtain ⟨n, ρ, h1, h2, h3, h4⟩ := a.2
  obtain ⟨N, z, ρ₀, k0, k1, k2, k3, k4, k5⟩ := irr_form hW h1 h2
  refine ⟨n, N, z.im, ρ₀, k0, k1, k2, ?_⟩
  rw [h4, k5]; congr 2
  exact Complex.ext (by simpa using re_zero hW h1 k3 h2 k2 h3 k4 k5) (by simp)
omit hW in
lemma exists_multiset_map_eq {α β : Type} (f : α → β) (M : Multiset β) (h : ∀ b ∈ M, ∃ a, b = f a) :
    ∃ M' : Multiset α, M'.map f = M := by
  induction M using Multiset.induction_on with
  | empty => exact ⟨0, rfl⟩
  | cons a M ih =>
    obtain ⟨M', rfl⟩ := ih fun b hb => h b (Multiset.mem_cons_of_mem hb)
    obtain ⟨c, rfl⟩ := h a (by simp)
    exact ⟨c ::ₘ M', by simp⟩
omit hW in
lemma IsBoundedSmoothWeilCharacter.sum_constituents_eq_of_isBoundedSmoothWeilCharacter {k P θ} (h : IsBoundedSmoothWeilCharacter True k P n θ) : ((irreducibleDecomposition k P θ).map fun a => a.1).sum = θ := by
  refine Classical.epsilon_spec (p := fun M : Multiset (IrreducibleWeilCharacter k P) => (M.map fun a => a.1).sum = θ) ?_
  obtain ⟨f, h0, rfl⟩ := isBoundedSmoothWeilCharacter_iff.1 h
  obtain ⟨M, h1, rfl, -⟩ := h0.dec
  obtain ⟨M', e⟩ := exists_multiset_map_eq (fun a : IrreducibleWeilCharacter k P => a.1) (M.map extendByZero₄) fun b hb => by
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hb
    obtain ⟨n, ρ, k1, k2, rfl⟩ := h1 a ha
    exact ⟨⟨_, n, ρ, (coefficients_mem_iff_smooth_bounded.1 k1).1, k2, (coefficients_mem_iff_smooth_bounded.1 k1).2 trivial, rfl⟩, rfl⟩
  exact ⟨M', by rw [e, extendByZero_multiset_sum]⟩
lemma IsBoundedSmoothWeilCharacter.dec {θ} (h : IsBoundedSmoothWeilCharacter b x.k x.P n θ) :
    ((dec x.k x.P θ).map fun a => a.1.1 * nrm x.k x.P a.2).sum = θ := by
  refine Classical.epsilon_spec (p := fun M : Multiset (IrreducibleWeilCharacter x.k x.P × ℝ) =>
    (M.map fun a => a.1.1 * nrm x.k x.P a.2).sum = θ) ?_
  obtain ⟨f, h0, rfl⟩ := isBoundedSmoothWeilCharacter_iff.1 h
  obtain ⟨M, h1, rfl, -⟩ := h0.dec
  obtain ⟨M', e⟩ := exists_multiset_map_eq (fun a : IrreducibleWeilCharacter x.k x.P × ℝ => a.1.1 * nrm x.k x.P a.2) (M.map extendByZero₄) fun b hb => by
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hb
    obtain ⟨n, ρ, k1, k2, rfl⟩ := h1 a ha
    exact irr_form' hW (coefficients_mem_iff_smooth_bounded.1 k1).1 k2
  exact ⟨M', by rw [e, extendByZero_multiset_sum]⟩
lemma conj_D {d : G} (hd : d ∈ x.D) (g : G) :
    (d⁻¹ * g * d ∈ x.W ↔ g ∈ x.W) ∧ deg x.k x.P (d⁻¹ * g * d) = deg x.k x.P g := by
  have := hW.conj x d g hd.2
  rw [mem_Dec.1 hd.1] at this
  exact ⟨this.1.symm, this.2.symm⟩
lemma extend {N : Fld} (hN : FiniteDimensional ℚ N) (ρ : x.W →* Mat n ℂ)
    (h : ∀ g : x.W, (g : G) ∈ Gal N → ρ g = 1) : ∃ (ρ' : x.D →* Mat n ℂ) (N' : Fld), FiniteDimensional ℚ N' ∧
    (∀ g : x.D, (g : G) ∈ Gal N' → ρ' g = 1) ∧ ch ρ = conjRestrictCharacter x.W 1 (ch ρ') := by
  obtain ⟨N', h1, h2, h3, -⟩ := exists_normal_gal_le_gal_both hN hN
  choose w hw hw' using fun d : x.D => hW.dense x N' h1 d d.2
  have key : ∀ a b : x.W, (a : G ⧸ Gal N') = (b : G) → ρ a = ρ b := fun a b e => by
    rw [← mul_one (ρ a), ← h (a⁻¹ * b) (h3 (QuotientGroup.eq.1 e)), ← map_mul]; simp
  have hq : ∀ d, (w d : G ⧸ Gal N') = (d : G) := fun d => QuotientGroup.eq.2 (hw' d)
  refine ⟨{ toFun := fun d => ρ ⟨w d, hw d⟩
            map_one' := (key _ 1 (hq 1)).trans (map_one ρ)
            map_mul' := fun a b => (key _ (⟨w a, hw a⟩ * ⟨w b, hw b⟩) ?_).trans (map_mul ρ _ _) },
    N', h1, fun g hg => (key _ 1 ((hq g).trans ?_)).trans (map_one ρ), funext fun g => ?_⟩
  · simp [hq]
  · simpa using hg
  · by_cases hg : g ∈ x.W
    · simp only [conjRestrictCharacter, ch, extendByZero_of_mem₅ _ hg, inv_one, one_mul, mul_one, extendByZero_of_mem₅ _ ((hW.le x).2 hg)]
      exact congrArg Matrix.trace (key _ _ (hq ⟨g, _⟩).symm)
    · simp only [conjRestrictCharacter, ch, extendByZero_of_not_mem₂ _ hg]
lemma IrreducibleWeilCharacter.art (a : IrreducibleWeilCharacter x.k x.P) : ∃ (n : ℕ) (ρ : x.D →* Mat n ℂ) (N : Fld) (t : ℝ),
    FiniteDimensional ℚ N ∧ (∀ g : x.D, (g : G) ∈ Gal N → ρ g = 1) ∧
    a.1 = conjRestrictCharacter x.W 1 (ch ρ) * nrm x.k x.P (t * Complex.I) := by
  obtain ⟨n, N, t, ρ, h1, h2, -, h3⟩ := a.fin hW
  obtain ⟨ρ', N', k1, k2, k3⟩ := extend hW h1 ρ h2
  exact ⟨n, ρ', N', t, k1, k2, k3 ▸ h3⟩
lemma nrm_conj (z : ℂ) {d : G} (hd : d ∈ x.D) (g : G) : nrm x.k x.P z (d⁻¹ * g * d) = nrm x.k x.P z g := by
  simp only [nrm, (conj_D hW hd g).2]
lemma IrreducibleWeilCharacter.cls (a : IrreducibleWeilCharacter x.k x.P) {d : G} (hd : d ∈ x.D) (g : G) : a.1 (d⁻¹ * g * d) = a.1 g := by
  obtain ⟨n, ρ, N, t, -, -, e⟩ := a.art hW
  rw [e, Pi.mul_apply, Pi.mul_apply, nrm_conj hW _ hd]
  congr 1
  by_cases hg : g ∈ x.W
  · simp only [conjRestrictCharacter, extendByZero_of_mem₅ _ hg, extendByZero_of_mem₅ _ ((conj_D hW hd g).1.2 hg), inv_one, one_mul, mul_one,
      extendedCharacter_conj ρ hd]
  · simp only [conjRestrictCharacter, extendByZero_of_not_mem₂ _ hg, extendByZero_of_not_mem₂ _ (mt (conj_D hW hd g).1.1 hg)]
lemma IsBoundedSmoothWeilCharacter.cls {θ} (h : IsBoundedSmoothWeilCharacter b x.k x.P n θ) {d : G} (hd : d ∈ x.D) (g : G) : θ (d⁻¹ * g * d) = θ g := by
  rw [← h.dec hW]
  rw [multiset_map_sum_apply₂, multiset_map_sum_apply₂]
  congr 2; funext a
  rw [Pi.mul_apply, Pi.mul_apply, IrreducibleWeilCharacter.cls hW _ hd, nrm_conj hW _ hd]
end WeilGroupLocal
end
end
section
open scoped Matrix Classical Pointwise
open TB9 TC9 TotallyRealFieldSetting.Loc
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WeilGroupLocal
def sg (j : ℕ) (t : ℂˣ) : ℂ := ∑ i ∈ Finset.range (j + 1), (t : ℂ) ^ (j - i) * (t⁻¹ : ℂˣ) ^ i
lemma sign_pow_zero (t : ℂˣ) : sg 0 t = 1 := by simp [sg]
scoped[ComplementsTheory] attribute [simp] ComplementsTheory.WeilGroupLocal.sign_pow_zero
variable {n : ℕ}
def TwistedIrreducibleCharacter (x : Pt) (a : IndecomposableWeilDeligne x × ℝ) : ℂˣ → G → ℂ :=
  fun t g => (a.1.1.1 * nrm x.k x.P a.2) g * sg a.1.2 t
def Z (x : Pt) : Multiset (IndecomposableWeilDeligne x × ℝ) →+ (ℂˣ → G → ℂ) :=
  Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom (TwistedIrreducibleCharacter x))
lemma Z_eq (x : Pt) (φ) : Z x φ = (φ.map (TwistedIrreducibleCharacter x)).sum := rfl
lemma Z_single (x : Pt) (a) : Z x {a} = TwistedIrreducibleCharacter x a := by simp [Z_eq]
scoped[ComplementsTheory] attribute [simp] ComplementsTheory.WeilGroupLocal.Z_single
variable (hW : T.Weil) (x : Pt)
include hW
omit hW in
lemma IrreducibleWeilCharacter.not_mem {k P} (a : IrreducibleWeilCharacter k P) {g} (h : g ∉ WW k P) : a.1 g = 0 :=
  let ⟨_, _, h'⟩ := a.isB (b := False); h'.not_mem h
lemma nrm_nat (m : ℕ) (z g) : nrm x.k x.P (m * z) g = nrm x.k x.P z g ^ m := by
  rw [nrm, nrm, ← Complex.cpow_nat_mul]; congr 1; ring
end WeilGroupLocal
end
end
section
open scoped Matrix Classical Pointwise NumberField
open TB9 TC9 TotallyRealFieldSetting.Loc
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WeilGroupLocal
variable {n : ℕ}
lemma IsBoundedSmoothWeilCharacter.isIrr {k P θ} (h : IsBoundedSmoothWeilCharacter True k P 1 θ) : IsIrr k P θ :=
  let ⟨ρ, h1, h2, h3⟩ := h; ⟨1, ρ, h1, irred_one ρ, h2 trivial, h3⟩
lemma IsUnramifiedWeilCharacter.isB {k P} {a : IrreducibleWeilCharacter k P} (h : IsUnramifiedWeilCharacter a) : IsBoundedSmoothWeilCharacter True k P 1 a.1 := by
  obtain ⟨n, -, h'⟩ := a.isB (b := True)
  have : (n : ℂ) = 1 := h'.one.symm.trans (h 1 (one_mem _))
  exact (Nat.cast_eq_one.1 this) ▸ h'
lemma IsBoundedSmoothWeilCharacter.hom {k P θ} (h : IsBoundedSmoothWeilCharacter True k P 1 θ) : ∃ χ : WW k P →* ℂ, (∀ g, ‖χ g‖ = 1) ∧ θ = extendByZero₄ χ := by
  obtain ⟨ρ, h1, h2, rfl⟩ := h
  obtain ⟨C, hC⟩ := h2 trivial
  refine ⟨Matrix.detMonoidHom.comp ρ, norm_one_of_bdd _ C fun g => by simpa using hC g 0 0, ?_⟩
  unfold ch; congr 1; funext g; simp [Matrix.trace]
variable (hW : T.Weil) (x : Pt)
include hW
lemma IsUnramifiedWeilCharacter.val {a : IrreducibleWeilCharacter x.k x.P} (h : IsUnramifiedWeilCharacter a) {g} (hg : g ∈ x.W) :
    a.1 g = a.1 (Phi x.k x.P) ^ (-deg x.k x.P g) := by
  obtain ⟨χ, h1, h2⟩ := h.isB.hom
  have hΦ := (hW.phi x).1
  have hσ : Phi x.k x.P ^ deg x.k x.P g * g ∈ InertiaSubgroupOver x.k x.P :=
    (hW.ker x _ (mul_mem (zpow_mem hΦ _) hg)).1.1 (by
      rw [hW.mul x _ (zpow_mem hΦ _) _ hg, weil_deg_zpow₂ hW x hΦ, (hW.phi x).2.1]; simp)
  have e := h _ hσ
  rw [h2] at e ⊢
  have e2 : χ ((⟨_, hΦ⟩ : x.W) ^ deg x.k x.P g * ⟨g, hg⟩) = 1 := (extendByZero_coe₃ _ _).symm.trans e
  rw [map_mul, map_zpow' _ fun y => eq_inv_of_mul_eq_one_left (by rw [← map_mul]; simp)] at e2
  rw [extendByZero_of_mem₅ _ hg, extendByZero_of_mem₅ _ hΦ, zpow_neg]
  exact eq_inv_of_mul_eq_one_right e2
end WeilGroupLocal
end
end
section
open scoped Matrix Classical Pointwise NumberField
open TB9 TC9 TotallyRealFieldSetting.Loc
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WeilGroupLocal
variable {n : ℕ} {b : Prop}
def cjH (s : G) (H' H : Subgroup G) (h : ∀ g ∈ H', s⁻¹ * g * s ∈ H) : H' →* H where
  toFun g := ⟨s⁻¹ * g * s, h g g.2⟩
  map_one' := by ext1; simp
  map_mul' a b := by ext1; simp [mul_assoc]
lemma character_comp_conjHom {E : Type} [Field E] {s : G} {H' H : Subgroup G} (h : ∀ g ∈ H', s⁻¹ * g * s ∈ H)
    (ρ : H →* Mat n E) : ch (ρ.comp (cjH s H' H h)) = extendByZero₄ fun g : H' => ch ρ (s⁻¹ * g * s) := by
  unfold ch; congr 1; funext g; rw [extendByZero_of_mem₅ _ (h g g.2)]; rfl
lemma Smooth.cj {E : Type} [Field E] {k k' P P' s} (h1 : ∀ g ∈ WW k' P', s⁻¹ * g * s ∈ WW k P)
    (h2 : ∀ g ∈ InertiaSubgroupOver k' P', s⁻¹ * g * s ∈ InertiaSubgroupOver k P) {ρ : WW k P →* Mat n E} (h : Smooth ρ) :
    Smooth (ρ.comp (cjH s _ _ h1)) := by
  obtain ⟨N, a, h⟩ := h
  obtain ⟨M, c, d, e, -⟩ := exists_normal_gal_le_gal_both a a
  exact ⟨M, c, fun g u v => h _ (h2 g u) (e (by simpa [cjH] using d.conj_mem _ v s⁻¹))⟩
lemma IsBoundedSmoothWeilCharacter.res {k k' P P' s θ} (h1 : ∀ g ∈ WW k' P', s⁻¹ * g * s ∈ WW k P)
    (h2 : ∀ g ∈ InertiaSubgroupOver k' P', s⁻¹ * g * s ∈ InertiaSubgroupOver k P) (h : IsBoundedSmoothWeilCharacter b k P n θ) : IsBoundedSmoothWeilCharacter b k' P' n (conjRestrictCharacter (WW k' P') s θ) := by
  obtain ⟨ρ, a, c, rfl⟩ := h
  exact ⟨_, a.cj h1 h2, fun hb => (c hb).imp fun C h g => h _, (character_comp_conjHom h1 ρ).symm⟩
lemma conjRestrictCharacter_of_mem {H s θ g} (h : g ∈ H) : conjRestrictCharacter H s θ g = θ (s⁻¹ * g * s) := extendByZero_of_mem₅ _ h
lemma conjRestrictCharacter_of_not_mem {H s θ g} (h : g ∉ H) : conjRestrictCharacter H s θ g = 0 := extendByZero_of_not_mem₂ _ h
structure Ov (x y : Pt) (s : G) : Prop where
  le : x.k ≤ y.k
  mem : s ∈ Gal x.k
  eq : y.P = s • x.P
variable {x y : Pt} {s : G}
def Ov.mid (h : Ov x y s) : Pt := ⟨x.k, x.fd, x.v, y.P, y.max, (Same.under ⟨s, h.mem, h.eq⟩).symm.trans x.ov⟩
lemma Ov.mid_le (h : Ov x y s) : h.mid.FieldWithPlaceLe y := ⟨h.le, rfl⟩
lemma Ov.memI (h : Ov x y s) {g} : g ∈ InertiaSubgroupOver x.k y.P ↔ s⁻¹ * g * s ∈ InertiaSubgroupOver x.k x.P := by
  rw [h.eq, InertiaSubgroupOver, InertiaSubgroupOver, Subgroup.mem_inf, Subgroup.mem_inf, mem_Ine_smul, Subgroup.mul_mem_cancel_right _ h.mem,
    Subgroup.mul_mem_cancel_left _ (inv_mem h.mem)]
lemma Ov.leI (h : Ov x y s) : InertiaSubgroupOver y.k y.P ≤ InertiaSubgroupOver x.k y.P := inf_le_inf_left _ (Gal_anti h.le)
lemma Ov.q (h : Ov x y s) : ClassFieldAuxiliary.qq x.k y.P = x.q := by
  unfold Pt.q ClassFieldAuxiliary.qq; rw [Same.under ⟨s, h.mem, h.eq⟩]
variable (hW : T.Weil)
include hW
lemma Ov.memW (h : Ov x y s) {g} : g ∈ WW x.k y.P ↔ s⁻¹ * g * s ∈ x.W := h.eq ▸ (hW.conj x s g h.mem).1
lemma Ov.deg (h : Ov x y s) (g) : deg x.k y.P g = deg x.k x.P (s⁻¹ * g * s) := h.eq ▸ (hW.conj x s g h.mem).2
lemma Ov.eqW (h : Ov x y s) : y.W = WW x.k y.P ⊓ Gal y.k := (hW.sub _ _ h.mid_le).1
lemma Ov.leW (h : Ov x y s) : y.W ≤ WW x.k y.P := h.eqW hW ▸ inf_le_left
lemma Ov.nrm (h : Ov x y s) (z) {g} (hg : g ∈ y.W) : nrm y.k y.P z g = nrm x.k x.P z (s⁻¹ * g * s) := by
  obtain ⟨f, -, h1, h2, -⟩ := (hW.sub _ _ h.mid_le).2
  have := nrm_nat hW y
  rw [WeilGroupLocal.nrm, WeilGroupLocal.nrm, ← h.deg hW, show WeilGroupLocal.deg x.k y.P g = _ from h2 g hg, show ClassFieldAuxiliary.qq y.k y.P = _ from h1,
    show h.mid.q = _ from h.q, Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul]
  congr 1; push_cast; ring
lemma Ov.back (h : Ov x y s) {θ} (hθ : IsBoundedSmoothWeilCharacter b x.k y.P n θ) : IsBoundedSmoothWeilCharacter b x.k x.P n (conjRestrictCharacter x.W s⁻¹ θ) :=
  hθ.res (fun _ hg => (h.memW hW).2 (by simpa [mul_assoc] using hg))
    fun _ hg => h.memI.2 (by simpa [mul_assoc] using hg)
lemma Ov.reps (h : Ov x y s) : ∃ (T : Type) (_ : Fintype T) (r : T → G), Reps (WW x.k y.P) y.W r :=
  let ⟨_, _, _, _, h, _⟩ := (hW.sub _ _ h.mid_le).2; exists_reps _ _ h
lemma IsBoundedSmoothWeilCharacter.ind (h : x.FieldWithPlaceLe y) {θ} (hθ : IsBoundedSmoothWeilCharacter b y.k y.P n θ) :
    IsBoundedSmoothWeilCharacter b x.k x.P (y.W.relIndex x.W * n) (inducedCharacter₂ x.W y.W θ) := by
  have h' : Ov x y 1 := ⟨h.1, one_mem _, by simp [h.2]⟩
  obtain ⟨T, _, r, hr⟩ := h'.reps hW
  rw [← h.2] at hr
  obtain ⟨ρ, ⟨N, a, a'⟩, c, rfl⟩ := hθ
  obtain ⟨M, m1, m2, m3, m4⟩ := exists_normal_gal_le_gal_both a y.fd
  obtain ⟨σ, e, h1, h2, h3⟩ := exists_fin (inducedMatrixRep₂ hr ρ) (m := y.W.relIndex x.W * n) (by simp [hr.card])
  refine ⟨σ, ⟨M, m1, fun g u v => h2 g ?_⟩, fun hb => ?_, funext fun g => ?_⟩
  · rw [← map_one (inducedMatrixRep₂ hr ρ)]
    ext p q
    have k1 : (r p.1)⁻¹ * g * r p.1 ∈ Gal M := by simpa using m2.conj_mem _ v (r p.1)⁻¹
    have k2 : (r p.1)⁻¹ * g * r p.1 ∈ InertiaSubgroupOver y.k y.P := ⟨by
      show _ ∈ Ine y.P
      rw [← h.2, ← mem_Ine_smul, mem_Dec.1 ((hW.le x).2 (hr.mem _)).1]; exact u.1, m4 k1⟩
    have := extendByZero_mul_left ρ ⟨_, (hW.le y).1 k2⟩ ((r p.1)⁻¹ * r q.1)
    rw [a' _ k2 (m3 k1), one_mul] at this
    simp only [inducedMatrixRep₂, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.of_apply, OneMemClass.coe_one, mul_one, ← this]
    simp [mul_assoc]
  · obtain ⟨C, hC⟩ := c hb
    refine ⟨max C 0, fun g i j => ?_⟩
    simp only [h1, inducedMatrixRep₂, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.of_apply, extendByZero₄]
    split_ifs
    · exact (hC _ _ _).trans (le_max_left _ _)
    · simp
  · by_cases hg : g ∈ x.W
    · rw [inducedCharacter_eq_sum₂ hr _ (fun u _ hu => extendedCharacter_conj ρ hu) hg, show ch σ g = _ from extendByZero_of_mem₅ _ hg, h3, trace_inducedMatrixRep]
    · exact (extendByZero_of_not_mem₂ _ hg).trans (extendByZero_of_not_mem₂ _ hg).symm
lemma Ov.ind (h : Ov x y s) {θ} (hθ : IsBoundedSmoothWeilCharacter b y.k y.P n θ) : IsBoundedSmoothWeilCharacter b x.k x.P (y.W.relIndex (WW x.k y.P) * n)
    (conjRestrictCharacter x.W s⁻¹ (inducedCharacter₂ (WW x.k y.P) y.W θ)) := h.back hW (hθ.ind hW h.mid_le)
lemma Ov.ind_eq (h : Ov x y s) {T} [Fintype T] {r : T → G} (hr : Reps (WW x.k y.P) y.W r) {θ}
    (hθ : IsBoundedSmoothWeilCharacter b y.k y.P n θ) (g) : conjRestrictCharacter x.W s⁻¹ (inducedCharacter₂ (WW x.k y.P) y.W θ) g =
      ∑ τ, θ ((s⁻¹ * r τ)⁻¹ * g * (s⁻¹ * r τ)) := by
  by_cases hg : g ∈ x.W
  · rw [conjRestrictCharacter_of_mem hg, inducedCharacter_eq_sum₂ hr _ (fun u _ hu => hθ.cls hW ((hW.le y).2 hu))
      ((h.memW hW).2 (by simpa [mul_assoc] using hg))]
    simp [mul_assoc]
  · rw [conjRestrictCharacter_of_not_mem hg, Finset.sum_eq_zero fun τ _ => hθ.not_mem fun e => hg ?_]
    have := (h.memW hW).1 (mul_mem (mul_mem (hr.mem τ) (h.leW hW e)) (inv_mem (hr.mem τ)))
    simpa [mul_assoc] using this
end WeilGroupLocal
end
end
end ComplementsTheory
