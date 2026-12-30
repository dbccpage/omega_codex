import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Statement
import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.Conductors
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.HerbrandQuotients
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.LocalHerbrandQuotients
import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.IdeleInclusion
section
open scoped NumberField Pointwise Classical Topology Valued
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F IsDedekindDomain NumberField WithZero Filter
noncomputable section
namespace ClassFieldsTheory.B
variable {K : Type} [Field K] [NumberField K]
theorem val_span {E : Type} [Field E] [NumberField E] (v : Pl E) {x : 𝓞 E} (hx : x ≠ 0) :
    v.valuation E (algebraMap _ E x) = exp (-(FractionalIdeal.count E v ((Ideal.span {x} : Ideal (𝓞 E)) :
      FractionalIdeal (nonZeroDivisors (𝓞 E)) E))) := by
  rw [FractionalIdeal.count_coe E v (by simpa using hx), ← v.intValuation_if_neg hx]
  exact v.valuation_of_algebraMap x
theorem val_span' {E : Type} [Field E] [NumberField E] (v : Pl E) {a : E} (ha : a ≠ 0) : v.valuation E a =
    exp (-(FractionalIdeal.count E v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 E)) a))) := by
  obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 E) a
  have hy0 := nonZeroDivisors.ne_zero hy
  have hx : x ≠ 0 := by rintro rfl; simp at ha
  rw [map_div₀, val_span v hx, val_span v hy0, ← FractionalIdeal.spanSingleton_div_spanSingleton,
    ← FractionalIdeal.coeIdeal_span_singleton, ← FractionalIdeal.coeIdeal_span_singleton,
    div_eq_mul_inv (_ : FractionalIdeal _ E), FractionalIdeal.count_mul E v
      (FractionalIdeal.coeIdeal_ne_zero.2 (by simpa using hx))
      (inv_ne_zero (FractionalIdeal.coeIdeal_ne_zero.2 (by simpa using hy0))),
    FractionalIdeal.count_inv, ← exp_sub]
  congr 1; ring
theorem idele_fin' {E : Type} [Field E] [NumberField E] : ∃ X : Finset (FiniteAdeleRing (𝓞 E) E)ˣ, ∀ y, ∃ z ∈ X, ∃ a : Eˣ,
    ∀ v, vl v (y * (FiniteAdeleRing.unitEmbedding (𝓞 E) E a * z)⁻¹) = 1 := by
  classical
  have hT : ∀ y : (FiniteAdeleRing (𝓞 E) E)ˣ, ∃ I : (FractionalIdeal (nonZeroDivisors (𝓞 E)) E)ˣ,
      ∀ v, vl v y = exp (-(FractionalIdeal.count E v I.val)) := fun y =>
    ⟨Units.mk0 (∏ᶠ v : Pl E, (v.asIdeal : FractionalIdeal _ E) ^ (-log (vl v y))) (finprod_induction (· ≠ 0)
      one_ne_zero (fun _ _ => mul_ne_zero) fun v => zpow_ne_zero _ (FractionalIdeal.coeIdeal_ne_zero.2 v.ne_bot)),
      fun v => by
        rw [Units.val_mk0, FractionalIdeal.count_finprod E v _ ((FiniteAdeleRing.isUnit_iff.1 y.isUnit).2.mono
          fun w hw => by rw [show vl w y = 1 from hw]; simp), neg_neg, exp_log (adelicValuation_ne_zero v y)]⟩
  choose I hI using hT
  let Q := (FractionalIdeal (nonZeroDivisors (𝓞 E)) E)ˣ ⧸ (toPrincipalIdeal (𝓞 E) E).range
  have : Finite Q := Finite.of_equiv _ (ClassGroup.equiv (R := 𝓞 E) E).toEquiv
  have := Fintype.ofFinite Q
  let q : (FiniteAdeleRing (𝓞 E) E)ˣ → Q := fun y => QuotientGroup.mk (I y)
  refine ⟨Finset.univ.image (Function.invFun q), fun y => ⟨Function.invFun q (q y), by simp, ?_⟩⟩
  obtain ⟨a, ha⟩ := QuotientGroup.eq.1 (Function.invFun_eq (f := q) ⟨y, rfl⟩)
  refine ⟨a, fun v => ?_⟩
  rw [eq_inv_mul_iff_mul_eq] at ha
  rw [map_mul, map_inv, map_mul, adelicValuation_unitEmbedding, val_span' v a.ne_zero, hI, hI, ← ha, Units.val_mul,
    coe_toPrincipalIdeal, FractionalIdeal.count_mul E v (Units.ne_zero _)
      (FractionalIdeal.spanSingleton_ne_zero_iff.2 a.ne_zero), neg_add, exp_add, mul_comm (exp _),
    mul_inv_cancel₀ (mul_ne_zero exp_ne_zero exp_ne_zero)]
lemma tends_ad' {I : Type} {l : Filter I} {f : I → FiniteAdeleRing (𝓞 K) K}
    (h1 : ∀ᶠ i in l, ∀ v, Valued.v (f i v) ≤ 1) (h2 : ∀ v, Tendsto (fun i => f i v) l (𝓝 1)) : Tendsto f l (𝓝 1) := by
  let g : I → ∀ v : Pl K, (v.adicCompletionIntegers K : Set (FinitePlaceCompletion v)) := fun i v =>
    if h : Valued.v (f i v) ≤ 1 then ⟨f i v, h⟩ else ⟨1, one_mem (v.adicCompletionIntegers K)⟩
  have hg : Tendsto g l (𝓝 fun v => ⟨1, one_mem (v.adicCompletionIntegers K)⟩) :=
    tendsto_pi_nhds.2 fun v => tendsto_subtype_rng.2 ((h2 v).congr' (h1.mono fun i hi => by simp [g, hi v]))
  refine (((RestrictedProduct.isEmbedding_structureMap (𝓕 := cofinite)).continuous.tendsto _).comp hg).congr'
    (h1.mono fun i hi => DFunLike.ext _ _ fun v => ?_)
  change (g i v : FinitePlaceCompletion v) = _
  simp [g, hi v]
lemma tends_unit {I : Type} {l : Filter I} {f : I → IdeleGroup₄ K} (h0 : Tendsto (fun i => (f i).1) l (𝓝 1))
    (h1 : ∀ᶠ i in l, ∀ v, evI v (f i) ∈ CompletionUnits v) (h2 : ∀ v, Tendsto (fun i => evI v (f i)) l (𝓝 1)) :
    Tendsto f l (𝓝 1) := by
  refine (Prod.tendsto_iff _ _).2 ⟨h0, ?_⟩
  rw [Units.isInducing_embedProduct.tendsto_nhds_iff]
  refine Tendsto.prodMk_nhds (tends_ad' (h1.mono fun i hi v => (mem_completionUnits_iff_valued.1 (hi v)).le) fun v =>
    (Units.continuous_val.tendsto _).comp (h2 v)) ((MulOpposite.continuous_op.tendsto _).comp
    (tends_ad' (f := fun i => ((f i)⁻¹).2.val) (h1.mono fun i hi v => ?_) fun v => ?_))
  · rw [← coe_ideleComponent₃, map_inv]; exact (mem_completionUnits_iff_valued.1 (inv_mem (hi v))).le
  · simp only [← coe_ideleComponent₃, map_inv]
    simpa [Function.comp_def] using (Units.continuous_val.tendsto _).comp (h2 v).inv
lemma finiteComponent_localIdele (v : Pl K) (b) : evI v (atI v b) = b := (isLocalIdeleAtFinitePlace_localIdele v b).self
lemma finiteComponent_localIdele_of_ne {v w : Pl K} (h : w ≠ v) (b) : evI w (atI v b) = 1 := (isLocalIdeleAtFinitePlace_localIdele v b).ne h
lemma localIdele_fst₂ (v : Pl K) (b) : (atI v b).1 = 1 := (isLocalIdeleAtFinitePlace_localIdele v b).1
lemma continuous_localIdele₄ (v : Pl K) : Continuous (atI v) := continuous_of_continuousAt_one _ (by
  rw [ContinuousAt, map_one]
  refine tends_unit (by simp only [localIdele_fst₂]; exact tendsto_const_nhds)
    (Eventually.mono (p := (· ∈ CompletionUnits v)) ((isOpen_completionUnits v).mem_nhds (one_mem _)) fun b hb w => ?_) fun w => ?_
  · by_cases e : w = v
    · subst e; rwa [finiteComponent_localIdele]
    · rw [finiteComponent_localIdele_of_ne e]; exact one_mem _
  · by_cases e : w = v
    · subst e; simp only [finiteComponent_localIdele]; exact tendsto_id
    · simp only [finiteComponent_localIdele_of_ne e]; exact tendsto_const_nhds)
lemma realIdele_mem_positiveArchimedean_of_pos (v) {b : ℝˣ} (hb : 0 < (b : ℝ)) : atR v b ∈ C0 K := ⟨rfl, fun w => by
  change 0 < ((Pi.mulSingle (M := fun _ => ℝˣ) v b w : ℝˣ) : ℝ)
  by_cases e : w = v
  · subst e; simpa
  · simp [Pi.mulSingle_eq_of_ne e]⟩
variable {Z : Subgroup (IdeleGroup₄ K)}
lemma C0_le (h : IsOpen (Z : Set (IdeleGroup₄ K))) : C0 K ≤ Z := fun a ha => by
  let E : ({w : InfinitePlace K // w.IsReal} → ℝ) × ({w : InfinitePlace K // w.IsComplex} → ℂ) → IdeleGroup₄ K := fun x =>
    ((fun v => Units.mk0 (Real.exp (x.1 v)) (Real.exp_ne_zero _),
      fun v => Units.mk0 (Complex.exp (x.2 v)) (Complex.exp_ne_zero _)), 1)
  have c : Continuous E := by
    refine .prodMk (.prodMk (continuous_pi fun v => ?_) (continuous_pi fun v => ?_)) continuous_const <;>
    exact Units.isEmbedding_val₀.continuous_iff.2 (by simp only [Function.comp_def, Units.val_mk0]; fun_prop)
  have u := (IsClopen.preimage ⟨Z.isClosed_of_isOpen h, h⟩ c).eq_univ ⟨0, by
    have : E 0 = 1 := by simp only [E]; ext <;> simp
    simp [this]⟩
  have : E (fun v => Real.log (a.1.1 v), fun v => Complex.log (a.1.2 v)) = a :=
    Prod.ext (Prod.ext (funext fun v => Units.ext (Real.exp_log (ha.2 v)))
      (funext fun v => Units.ext (Complex.exp_log (Units.ne_zero _)))) ha.1.symm
  rw [← this]; exact Set.eq_univ_iff_forall.1 u _
lemma mem_loc (h : IsOpen (Z : Set (IdeleGroup₄ K))) (a : IdeleGroup₄ K) (h1 : ∀ v, atI v (evI v a) ∈ Z)
    (h2 : ∀ v, atR v (a.1.1 v) ∈ Z) : a ∈ Z := by
  rw [idele_eq_real_mul_complex_mul_finite₂ a]
  exact mul_mem (mul_mem (prod_mem fun v _ => h2 v) (C0_le h ⟨rfl, fun _ => by simp⟩))
    ((Z.isClosed_of_isOpen h).mem_of_tendsto (tends_prod a) (.of_forall fun S => prod_mem fun v _ => h1 v))
lemma ex_S (h : IsOpen (Z : Set (IdeleGroup₄ K))) :
    ∃ S : Finset (Pl K), ∀ a : IdeleGroup₄ K, a.1 = 1 → (∀ v, evI v a ∈ CompletionUnits v) → (∀ v ∈ S, evI v a = 1) → a ∈ Z := by
  by_contra! H
  choose a h0 h1 h2 h3 using H
  obtain ⟨S, hS⟩ := ((tendsto_idele_one₂ (l := atTop) h0 (.of_forall fun S v => mem_completionUnits_iff_valued.1 (h1 S v)) fun v =>
    (eventually_ge_atTop {v}).mono fun S hS => h2 S v (hS (by simp))).eventually (h.mem_nhds Z.one_mem)).exists
  exact h3 S hS
lemma fin_idx (h : IsOpen (Z : Set (IdeleGroup₄ K))) (hp : (principalIdele₄ K).range ≤ Z) : Z.FiniteIndex := by
  obtain ⟨X, hX⟩ := idele_fin' (E := K)
  have : T2Space (FiniteAdeleRing (𝓞 K) K) := inferInstanceAs (T2Space (RestrictedProduct _ _ _))
  have c : IsCompact {c : (FiniteAdeleRing (𝓞 K) K)ˣ | (∀ v, Valued.v (c.val v) ≤ 1) ∧
      ∀ v, Valued.v ((c⁻¹).val v) ≤ 1} :=
    (((Homeomorph.refl _).prodCongr MulOpposite.opHomeomorph.symm).isClosedEmbedding.comp
      Units.isClosedEmbedding_embedProduct).isCompact_preimage (WeilDeligneTheory.A.cpt_int.prod WeilDeligneTheory.A.cpt_int)
  have d : DiscreteTopology (IdeleGroup₄ K ⧸ Z) := QuotientGroup.discreteTopology h
  let s : ({w : InfinitePlace K // w.IsReal} → Bool) → {w : InfinitePlace K // w.IsReal} → ℝˣ :=
    fun b v => if b v then 1 else -1
  have f := (((c.prod X.finite_toSet.isCompact).prod (Set.finite_range s).isCompact).image
    (f := fun p => ((((p.2, 1), p.1.1 * p.1.2) : IdeleGroup₄ K) : IdeleGroup₄ K ⧸ Z))
    (QuotientGroup.continuous_mk.comp (by fun_prop))).finite_of_discrete
  have : Finite (IdeleGroup₄ K ⧸ Z) := Set.finite_univ_iff.1 (f.subset fun q _ => by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨z, hz, u, e⟩ := hX a.2
    let b := a * (principalIdele₄ K u)⁻¹
    refine ⟨((_, z), s fun v => 0 < (b.1.1 v : ℝ)), ⟨⟨⟨fun v => (e v).le, fun v => ?_⟩, hz⟩, _, rfl⟩, ?_⟩
    · exact ((map_inv (vl v) _).trans (by rw [e v, inv_one])).le
    · rw [QuotientGroup.eq, show a = b * principalIdele₄ K u by simp [b], ← mul_assoc]
      refine mul_mem (C0_le h ⟨?_, fun v => ?_⟩) (hp ⟨u, rfl⟩)
      · simp [b, principalIdele₄, mul_comm, mul_left_comm]
      · generalize b = b
        by_cases p : 0 < (b.1.1 v : ℝ)
        · simp [s, p]
        · simpa [s, p] using (not_lt.1 p).lt_of_ne (Units.ne_zero _))
  exact Subgroup.finiteIndex_of_finite_quotient
lemma approx (a : IdeleGroup₄ K) (S : Finset (Pl K)) (U : ∀ v : Pl K, Set (FinitePlaceCompletion v)ˣ) (hU : ∀ v, U v ∈ 𝓝 1) :
    ∃ u : Kˣ, (∀ v ∈ S, evI v (a * (principalIdele₄ K u)⁻¹) ∈ U v) ∧ ∀ v, 0 < ((a * (principalIdele₄ K u)⁻¹).1.1 v : ℝ) := by
  obtain ⟨v₀⟩ := (WeilDeligneTheory.A.infinite_heightOneSpectrum₂ (K := K)).nonempty
  let W : ∀ v : Pl K, Set (FinitePlaceCompletion v) := fun v => interior (Units.val '' {b | evI v a * b⁻¹ ∈ U v})
  have hW : ∀ v, W v ∈ 𝓝 (evI v a : FinitePlaceCompletion v) := fun v => interior_mem_nhds.2 (Units.isOpenMap_val.image_mem_nhds
    (((continuous_const.mul continuous_inv).tendsto' _ 1 (by simp)) (hU v)))
  obtain ⟨ε, h1, h2⟩ := (((eventually_all_finset (insert v₀ S)).2 fun v _ =>
    (eventually_closedBall_subset (hW v)).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)) (a := 0))).exists
  obtain ⟨q, h3, -⟩ := SymplecticTransfer.IteratedFiniteDifferences.strong_approx (fun v => if v ∈ insert v₀ S then (evI v a : FinitePlaceCompletion v) else 0)
    ((insert v₀ S).eventually_cofinite_notMem.mono fun v hv => by rw [if_neg hv]; simp) (insert v₀ S) h2
  have dn : DenseRange (mixedEmbedding K) := by
    let b := mixedEmbedding.latticeBasis K
    have := b.equivFun.symm.surjective.denseRange.comp (DenseRange.piMap fun _ => Rat.denseRange_cast (𝕜 := ℝ))
      b.equivFun.symm.toLinearMap.continuous_of_finiteDimensional
    refine this.mono ?_
    rintro _ ⟨q, rfl⟩
    refine ⟨∑ i, (q i : K) * integralBasis K i, ?_⟩
    simp only [Function.comp, Module.Basis.equivFun_symm_apply, map_sum, map_mul, b,
      mixedEmbedding.latticeBasis_apply, Pi.map_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    ext <;> simp
  obtain ⟨t, ht⟩ := dn.exists_mem_open (s := {x | ∀ v, 0 < (a.1.1 v : ℝ) * x.1 v}) (by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun v => isOpen_lt continuous_const (by fun_prop))
    ⟨(fun v => a.1.1 v, 0), fun v => mul_self_pos.2 (Units.ne_zero _)⟩
  let M : ℕ := 2 * ∏ v ∈ insert v₀ S, Ideal.absNorm v.asIdeal
  have M1 : (1 : ℝ) < M := by
    have : 0 < ∏ v ∈ insert v₀ S, Ideal.absNorm v.asIdeal := Finset.prod_pos fun v _ =>
      Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 v.ne_bot)
    exact_mod_cast (by omega : 1 < M)
  have e1 : ∀ v ∈ insert v₀ S, ∀ᶠ n in atTop, algebraMap K (FinitePlaceCompletion v) (q + M ^ n * t) ∈ W v := fun v hv => by
    have m : ‖(M : FinitePlaceCompletion v)‖ < 1 := by
      rw [Valued.toNormedField.norm_lt_one_iff, ← map_natCast (algebraMap K _), val_alg,
        ← map_natCast (algebraMap (𝓞 K) K), HeightOneSpectrum.valuation_lt_one_iff_mem]
      obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun v : Pl K => Ideal.absNorm v.asIdeal) hv
      simp only [M, hc]; push_cast
      exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.absNorm_mem _))
    have := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one m).mul_const (algebraMap K (FinitePlaceCompletion v) t)).const_add
      (algebraMap K (FinitePlaceCompletion v) q)
    rw [zero_mul, add_zero] at this
    simp only [map_add, map_mul, map_pow, map_natCast]
    refine this.eventually (isOpen_interior.mem_nhds (h1 v hv (?_ : _ ∈ _)))
    have := h3 v hv
    rw [if_pos hv] at this
    rwa [mem_closedBall_iff_norm']
  have e2 : ∀ v : {w : InfinitePlace K // w.IsReal}, ∀ᶠ n in atTop,
      0 < (a.1.1 v : ℝ) * InfinitePlace.embedding_of_isReal v.2 (q + M ^ n * t) := fun v => by
    have := (tendsto_atTop_add_const_left _ ((a.1.1 v : ℝ) * InfinitePlace.embedding_of_isReal v.2 q)
      ((tendsto_pow_atTop_atTop_of_one_lt M1).atTop_mul_const (ht v))).eventually_gt_atTop 0
    refine this.mono fun n hn => hn.trans_eq ?_
    simp only [map_add, map_mul, map_pow, map_natCast]
    change _ + _ * (_ * InfinitePlace.embedding_of_isReal v.2 t) = _
    ring
  obtain ⟨n, n1, n2⟩ := (((eventually_all_finset _).2 e1).and (eventually_all.2 e2)).exists
  have n0 : q + M ^ n * t ≠ 0 := fun e => by
    obtain ⟨b, -, hb⟩ := interior_subset (n1 v₀ (by simp))
    exact b.ne_zero (by rw [hb, e, map_zero])
  refine ⟨Units.mk0 _ n0, fun v hv => ?_, fun v => ?_⟩
  · obtain ⟨b, h4, hb⟩ := interior_subset (n1 v (by simp [hv]))
    rwa [map_mul, map_inv, show evI v (principalIdele₄ K (Units.mk0 _ n0)) = b from Units.ext hb.symm]
  · have := n2 v
    rw [mul_pos_iff, ← div_pos_iff, div_eq_mul_inv] at this
    simpa [principalIdele₄] using this
end ClassFieldsTheory.B
namespace ClassFieldsTheory
theorem openSub : T.OpenSub := fun _ _ _ _ h => ⟨B.C0_le h, B.ex_S h, B.fin_idx h, B.mem_loc h⟩
theorem wa : T.WeakApproximation₃ := fun K _ _ Z S h hp hS => eq_top_iff.2 fun a _ => by
  obtain ⟨u, h1, h2⟩ := B.approx a S (fun v => atI v ⁻¹' Z) fun v =>
    (h.preimage (B.continuous_localIdele₄ v)).mem_nhds (by simp)
  have := B.mem_loc h _ (fun v => if e : v ∈ S then h1 v e else hS v e _) fun v => B.C0_le h (B.realIdele_mem_positiveArchimedean_of_pos v (h2 v))
  simpa using mul_mem this (hp ⟨u, rfl⟩)
end ClassFieldsTheory
end
end
section
open scoped NumberField Pointwise Classical Topology Valued
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F IsDedekindDomain NumberField WithZero Filter NumberField.InfinitePlace
noncomputable section
namespace ClassFieldsTheory.B
lemma sign_norm {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    (v : {w : InfinitePlace K // w.IsReal}) {u : L} (hu : u ≠ 0) :
    0 < embedding_of_isReal v.2 (Algebra.norm K u) *
      ∏ w : {w : InfinitePlace L // w.IsReal} with w.1.comap (algebraMap K L) = v.1, embedding_of_isReal w.2 u := by
  let _ : Algebra K ℂ := v.1.embedding.toAlgebra
  have hv : ∀ a, starRingEnd ℂ (algebraMap K ℂ a) = algebraMap K ℂ a := fun a =>
    RingHom.congr_fun (isReal_iff.1 v.2) a
  let g : (L →ₐ[K] ℂ) → (L →ₐ[K] ℂ) := fun σ => ⟨(starRingEnd ℂ).comp σ, fun a => by simp [hv]⟩
  have n0 : ∀ σ : L →ₐ[K] ℂ, σ u ≠ 0 := fun σ => (map_ne_zero σ).2 hu
  have e := Algebra.norm_eq_prod_embeddings K ℂ u
  rw [← Finset.prod_filter_mul_prod_filter_not _ fun σ => g σ = σ] at e
  have e1 : ∏ σ with g σ = σ, σ u = ∏ w : {w : InfinitePlace L // w.IsReal} with w.1.comap (algebraMap K L) = v.1,
      (embedding_of_isReal w.2 u : ℂ) := by
    have r : ∀ σ, g σ = σ → ComplexEmbedding.IsReal (σ : L →+* ℂ) := fun σ h =>
      ComplexEmbedding.isReal_iff.2 (congrArg (fun x : L →ₐ[K] ℂ => (x : L →+* ℂ)) h)
    refine Finset.prod_bij (fun σ h => ⟨mk σ, σ, r σ (Finset.mem_filter.1 h).2, rfl⟩) (fun σ h => ?_)
      (fun σ h τ h' e => ?_) (fun w hw => ?_) fun σ h => ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, comap_mk, AlgHom.comp_algebraMap]
      exact mk_embedding _
    · rcases mk_eq_iff.1 (congrArg Subtype.val e) with e | e
      · exact AlgHom.coe_ringHom_injective e
      · exact (Finset.mem_filter.1 h).2.symm.trans (AlgHom.coe_ringHom_injective e)
    · have h1 : w.1.embedding.comp (algebraMap K L) = algebraMap K ℂ := by
        have := (Finset.mem_filter.1 hw).2
        rw [← mk_embedding w.1, comap_mk] at this
        rw [← embedding_mk_eq_of_isReal (φ := w.1.embedding.comp _) ((isReal_iff.1 w.2).comp _), this]; rfl
      exact ⟨⟨w.1.embedding, RingHom.congr_fun h1⟩, by
        simpa using AlgHom.coe_ringHom_injective (ComplexEmbedding.isReal_iff.1 (isReal_iff.1 w.2)),
        Subtype.ext (mk_embedding _)⟩
    · rw [embedding_of_isReal_apply, embedding_mk_eq_of_isReal (r σ (Finset.mem_filter.1 h).2)]; rfl
  have e2 : ∏ σ with ¬ g σ = σ, σ u / (‖σ u‖ : ℂ) = 1 :=
    Finset.prod_involution (fun σ _ => g σ) (fun σ _ => by
        have : (‖σ u‖ : ℂ) ≠ 0 := by simpa using n0 σ
        change _ * (starRingEnd ℂ (σ u) / (‖starRingEnd ℂ (σ u)‖ : ℝ)) = 1
        rw [RCLike.norm_conj, div_mul_div_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        field_simp; push_cast; ring)
      (fun σ h _ => (Finset.mem_filter.1 h).2)
      (fun σ h => Finset.mem_filter.2 ⟨Finset.mem_univ _, fun e => (Finset.mem_filter.1 h).2 (by
        rw [← e]; ext x; simp [g])⟩) fun σ _ => by ext x; simp [g]
  rw [Finset.prod_div_distrib, div_eq_one_iff_eq (Finset.prod_ne_zero_iff.2 fun σ _ => by simpa using n0 σ)] at e2
  rw [e1, e2, RingHom.algebraMap_toAlgebra, ← embedding_of_isReal_apply v.2] at e
  norm_cast at e
  rw [e, mul_right_comm]
  exact mul_pos (mul_self_pos.2 (Finset.prod_ne_zero_iff.2 fun w _ => (map_ne_zero _).2 hu))
    (Finset.prod_pos fun σ _ => norm_pos_iff.2 (n0 σ))
variable {k L : Fld} [NumberField k] [NumberField L] (h : k ≤ L)
def localNormAtPlace (v : Pl k) (w : Pl L) : (FinitePlaceCompletion w)ˣ →* (FinitePlaceCompletion v)ˣ := if hw : w ∈ placesOver₅ h v then
  (letI := (exT ⟨w, hw⟩).toAlgebra; Units.map (Algebra.norm (FinitePlaceCompletion v))) else 1
variable {h} {v : Pl k} {w : Pl L}
lemma coe_localUnitNorm (hw : w ∈ placesOver₅ h v) (b) : (localNormAtPlace h v w b : FinitePlaceCompletion v) = (ptV k v).nm (ptV L w) b.val := by
  rw [localNormAtPlace, dif_pos hw]; exact (localNorm_eq₂ (x := ptV k v) (y := ptV L w) h (isContinuousExtension_placesOverHom ⟨w, hw⟩) _).symm
lemma continuous_localUnitNorm : Continuous (localNormAtPlace h v w) := by
  unfold localNormAtPlace; split_ifs with hw
  exacts [Continuous.units_map _ (isContinuousExtension_placesOverHom ⟨w, hw⟩).continuous_completion_norm₂, continuous_const]
lemma localUnitNorm_mem_integerUnits {b} (hb : b ∈ CompletionUnits w) : localNormAtPlace h v w b ∈ CompletionUnits v := by
  unfold localNormAtPlace; split_ifs with hw
  exacts [mem_completionUnits_iff_valued.2 ((isContinuousExtension_placesOverHom ⟨w, hw⟩).completion_norm_unit (mem_completionUnits_iff_valued.1 hb)), one_mem _]
lemma over_of (hw : w ∈ placesOver₅ h v) : (ptV L w).P.under (𝓞 k) = v.asIdeal := by
  rw [← (mem_plOver h v).1 hw, ← show (ptV L w).P.under (𝓞 L) = w.asIdeal from (ptV L w).ov]; rfl
lemma eq_of_mem_placesOver {v'} (h1 : w ∈ placesOver₅ h v) (h2 : w ∈ placesOver₅ h v') : v = v' :=
  HeightOneSpectrum.ext (((mem_plOver h v).1 h1).symm.trans ((mem_plOver h v').1 h2))
lemma mem_integerUnits_of_localUnitNorm_mem (hw : w ∈ placesOver₅ h v) {b} (hb : localNormAtPlace h v w b ∈ CompletionUnits v) : b ∈ CompletionUnits w := by
  let x := mvP (ptV k v) _ (ptV L w).max (over_of hw)
  have l : x.IsLocalExtension (ptV L w) := ⟨h, rfl⟩
  obtain ⟨-, f, f0, hf, -⟩ := weil.sub _ _ l
  have := WeilDeligneTheory.L.ord_localNorm l f0 (hf.trans rfl) (coe_localUnitNorm hw b)
  exact (mul_eq_zero.1 (this.symm.trans (mem_completionUnits_iff_ord.1 hb))).resolve_left (by omega)
lemma ex_n (h : k ≤ L) (b : IdeleGroup₄ L) : ∃ a : IdeleGroup₄ k, a.1 = (fun v => ∏ w with reBelow h w = v, b.1.1 w, 1) ∧
    ∀ v, evI v a = ∏ w ∈ placesOver₅ h v, localNormAtPlace h v w (evI w b) := by
  obtain ⟨T, hT⟩ := R.exists_finset_ideleComponent_mem_units₂ b
  obtain ⟨S, hS⟩ := ((tends_bi (h := h)).eventually_ge_atTop T).exists
  obtain ⟨y, hy⟩ := exists_unit (E := k) (fun v => (∏ w ∈ placesOver₅ h v, localNormAtPlace h v w (evI w b) : (FinitePlaceCompletion v)ˣ))
    (fun v => Units.ne_zero _) (S.eventually_cofinite_notMem.mono fun v hv => mem_completionUnits_iff_valued.1 (prod_mem fun w hw =>
      localUnitNorm_mem_integerUnits (hT w fun n => by
        obtain ⟨v', h1, h2⟩ := Finset.mem_biUnion.1 (hS n)
        exact hv (eq_of_mem_placesOver h2 hw ▸ h1))))
  exact ⟨(_, y), rfl, fun v => Units.ext (hy v)⟩
def nI (h : k ≤ L) : IdeleGroup₄ L →* IdeleGroup₄ k := MonoidHom.mk' (fun b => (ex_n h b).choose) fun a b =>
  idele_ext₃ (by
    rw [(ex_n h _).choose_spec.1, Prod.fst_mul (ex_n h a).choose, (ex_n h a).choose_spec.1, (ex_n h b).choose_spec.1]
    ext <;> simp [Finset.prod_mul_distrib]) fun v => by
    rw [map_mul, (ex_n h _).choose_spec.2, (ex_n h a).choose_spec.2, (ex_n h b).choose_spec.2]
    simp [Finset.prod_mul_distrib]
lemma ideleNormMap_fst (b) : (nI h b).1 = (fun v => ∏ w with reBelow h w = v, b.1.1 w, 1) := (ex_n h b).choose_spec.1
lemma finiteComponent_ideleNormMap (v b) : evI v (nI h b) = ∏ w ∈ placesOver₅ h v, localNormAtPlace h v w (evI w b) := (ex_n h b).choose_spec.2 v
lemma continuous_ideleNormMap : Continuous (nI h) := continuous_of_continuousAt_one _ (by
  rw [ContinuousAt, map_one]
  refine tends_unit ?_ (Eventually.mono (p := (· ∈ IdelesUnitOutside₂ ∅)) ((isOpen_idelesUnitOutside ∅).mem_nhds (one_mem _)) fun b hb v => ?_)
    fun v => ?_
  · simp only [ideleNormMap_fst]
    exact Continuous.tendsto' (by fun_prop) _ _ (by ext <;> simp)
  · rw [finiteComponent_ideleNormMap]; exact prod_mem fun w _ => localUnitNorm_mem_integerUnits (mem_completionUnits_iff_valued.2 (mem_idelesUnitOutside₂.1 hb w (by simp)))
  · simp only [finiteComponent_ideleNormMap]
    exact (continuous_finsetProd _ fun w _ => continuous_localUnitNorm.comp (continuous_ideleComponent₄ w)).tendsto' _ _ (by simp))
lemma ideleNormMap_localIdele (hw : w ∈ placesOver₅ h v) (b) : nI h (atI w b) = atI v (localNormAtPlace h v w b) :=
  idele_ext₃ (by rw [ideleNormMap_fst, localIdele_fst₂, localIdele_fst₂]; ext <;> simp) fun v' => by
    rw [finiteComponent_ideleNormMap]
    by_cases e : v' = v
    · subst e
      rw [finiteComponent_localIdele, Finset.prod_eq_single_of_mem w hw fun w' _ e => by rw [finiteComponent_localIdele_of_ne e, map_one], finiteComponent_localIdele]
    · rw [finiteComponent_localIdele_of_ne e]
      exact Finset.prod_eq_one fun w' h' => by
        rw [finiteComponent_localIdele_of_ne (by rintro rfl; exact e (eq_of_mem_placesOver h' hw)), map_one]
lemma ideleNormMap_realIdele (w b) : nI h (atR w b) = atR (reBelow h w) b :=
  idele_ext₃ (by
    rw [ideleNormMap_fst]
    refine Prod.ext (funext fun v => ?_) rfl
    change ∏ w' with reBelow h w' = v, Pi.mulSingle (M := fun _ => ℝˣ) w b w' =
      Pi.mulSingle (M := fun _ => ℝˣ) (reBelow h w) b v
    simp [Pi.mulSingle_apply, eq_comm]) fun v => by
    rw [finiteComponent_ideleNormMap]; exact Finset.prod_eq_one fun w' _ => map_one _
lemma ideleNormMap_complex_eq_one (z) : nI h ((1, z), 1) = 1 :=
  idele_ext₃ (by rw [ideleNormMap_fst]; ext <;> simp) fun v => by rw [finiteComponent_ideleNormMap]; exact Finset.prod_eq_one fun w' _ => map_one _
lemma ideleNormMap_principal (u : Lˣ) (a : kˣ)
    (e : letI := (IntermediateField.inclusion h).toRingHom.toAlgebra; (a : k) = Algebra.norm k (u : L)) :
    nI h (principalIdele₄ L u) * (principalIdele₄ k a)⁻¹ ∈ C0 k := by
  refine ⟨congrArg Prod.snd (idele_ext₃ (a := (1, (nI h (principalIdele₄ L u) * (principalIdele₄ k a)⁻¹).2)) (b := 1) rfl fun v => ?_), fun v => ?_⟩
  · change evI v (nI h (principalIdele₄ L u) * (principalIdele₄ k a)⁻¹) = 1
    rw [map_mul, map_inv, mul_inv_eq_one, finiteComponent_ideleNormMap]
    refine Units.ext ?_
    change _ = algebraMap k _ a
    rw [e, norm_eq_prod_localNorm₂ h v, Units.coe_prod]
    exact Finset.prod_congr rfl fun w hw => coe_localUnitNorm hw _
  · let _ := (IntermediateField.inclusion h).toRingHom.toAlgebra
    have := sign_norm v u.ne_zero
    rw [← e, mul_comm, mul_pos_iff, ← div_pos_iff, div_eq_mul_inv] at this
    simp only [ideleNormMap_fst, principalIdele₄, reBelow, Subtype.ext_iff, Prod.fst_mul, Prod.fst_inv, Pi.mul_apply, Pi.inv_apply,
      Units.val_mul, Units.val_inv_eq_inv_val, Units.coe_prod]
    exact this
end ClassFieldsTheory.B
end
end
section
open scoped NumberField Pointwise Classical Topology Valued
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F IsDedekindDomain NumberField WithZero Filter NumberField.InfinitePlace
noncomputable section
namespace ClassFieldsTheory.B
variable {k L : Fld} [NumberField k] [NumberField L] {h : k ≤ L} {v : Pl k} {w w' : Pl L}
lemma range_localUnitNorm (hw : w ∈ placesOver₅ h v) : ((localNormAtPlace h v w).range : Set (FinitePlaceCompletion v)ˣ) = (ptV k v).LocalNormGroup (ptV L w) :=
  Set.ext fun _ => ⟨fun ⟨b, e⟩ => ⟨b, e ▸ coe_localUnitNorm hw b⟩, fun ⟨b, e⟩ => ⟨b, Units.ext ((coe_localUnitNorm hw b).trans e.symm)⟩⟩
lemma range_eq (hG : GalOver k L) (hw : w ∈ placesOver₅ h v) (hw' : w' ∈ placesOver₅ h v) :
    (localNormAtPlace h v w).range ≤ (localNormAtPlace h v w').range := by
  have := (ptV L w).max.isPrime
  have := (ptV L w').max.isPrime
  obtain ⟨s, hs, e⟩ := trans_primes k _ _ ((over_of hw').trans (over_of hw).symm)
  let x := mvP (ptV k v) _ (ptV L w').max (over_of hw')
  obtain ⟨y, l, e1, e2⟩ := pull_pt (x := x) (hP' := e ▸ (ptV L w).max) (ho' := e ▸ over_of hw) hs
    (y' := ptV L w) ⟨h, e.symm⟩
  have : x.LocalNormGroup y ⊆ x.LocalNormGroup (ptV L w') := Loc.localNorms_mono ⟨h, rfl⟩ l fun g hg => by
    have h1 := (e1 (s * g * s⁻¹)).2 (by simpa [mul_assoc] using hg)
    exact ⟨l.2 ▸ hg.1, show g ∈ Gal L by simpa [mul_assoc] using hG.2 s⁻¹ (inv_mem hs) _ h1.2⟩
  intro a ha
  rw [← SetLike.mem_coe, range_localUnitNorm hw] at ha
  rw [← SetLike.mem_coe, range_localUnitNorm hw']
  exact this (e2 ▸ ha)
lemma ex_w (h : k ≤ L) (v : Pl k) : ∃ w, w ∈ placesOver₅ h v :=
  (A.exists_place_above₅ (IntermediateField.inclusion h).toRingHom v).imp fun _ => (mem_plOver h v).2
lemma re_iff (hG : GalOver k L) (v : {w : InfinitePlace k // w.IsReal}) :
    (∃ w, reBelow h w = v) ↔ ∀ c, IsConjAt k v.1 c → c ∈ Gal L := by
  constructor
  · rintro ⟨w, rfl⟩ c ⟨φ, h1, h2⟩
    obtain ⟨φ₀, h0⟩ := exists_ext L w.1.embedding
    let _ : Algebra Qb ℂ := φ₀.toAlgebra
    have : IsScalarTower ℚ Qb ℂ := IsScalarTower.of_algebraMap_eq fun x => by simp
    let s : G := φ.toRatAlgHom.restrictNormal' Qb
    have hs : ∀ x, φ₀ (s x) = φ x := φ.toRatAlgHom.restrictNormal_commutes Qb
    have r := isReal_iff.1 w.2
    have e : φ.comp (algebraMap k Qb) = w.1.embedding.comp (IntermediateField.inclusion h).toRingHom := by
      have h1 : InfinitePlace.mk _ = w.1.comap (IntermediateField.inclusion h).toRingHom := h1
      rw [← mk_embedding w.1, comap_mk] at h1
      rw [← embedding_mk_eq_of_isReal (r.comp _), ← h1,
        embedding_mk_eq_of_isReal (isReal_mk_iff.1 (h1 ▸ isReal_mk_iff.2 (r.comp _)))]
    have sk : s ∈ Gal k := mem_Gal.2 fun z hz => φ₀.injective ((hs z).trans
      ((RingHom.congr_fun e ⟨z, hz⟩).trans (h0 ⟨z, h hz⟩).symm))
    refine mem_Gal.2 fun z hz => φ.injective ((h2 z).trans ?_)
    have m : s z ∈ L := mem_of_fixed fun g hg => by
      simpa using congrArg s (mem_Gal.1 (hG.2 s⁻¹ (inv_mem sk) g hg) z hz)
    rw [← hs, h0 ⟨_, m⟩]; exact RingHom.congr_fun r _
  · intro H
    obtain ⟨φ, h0⟩ := exists_ext k v.1.embedding
    obtain ⟨c, hc⟩ := exists_conj φ
    have e : mk (φ.comp (algebraMap k Qb)) = v.1 := by
      rw [show φ.comp (algebraMap k Qb) = v.1.embedding from RingHom.ext h0, mk_embedding]
    have := H c ⟨φ, e, hc⟩
    exact ⟨⟨mk (φ.comp (algebraMap L Qb)), _, RingHom.ext fun z =>
      (hc z).symm.trans (congrArg φ (mem_Gal.1 this z z.2)), rfl⟩, Subtype.ext e⟩
lemma mem_normIdeles_iff_mem_range_localNorm (hG : GalOver k L) (a : IdeleGroup₄ k) : a ∈ NmI k L ↔
    (∀ v, ∀ w ∈ placesOver₅ h v, evI v a ∈ (localNormAtPlace h v w).range) ∧ ∀ v, (∀ w, reBelow h w ≠ v) → 0 < (a.1.1 v : ℝ) := by
  refine and_congr ⟨fun H v w hw => ?_, fun H v P hP ho y l e => ?_⟩ (forall_congr' fun v => ?_)
  · rw [← SetLike.mem_coe, range_localUnitNorm hw]
    exact H v _ (ptV L w).max (over_of hw) (ptV L w) ⟨h, rfl⟩ rfl
  · subst e
    have hw : y.v ∈ placesOver₅ h v := mem_placesOverHom.2 (liesOver_inclusion_of_le l)
    have := H v _ hw
    rw [← SetLike.mem_coe, range_localUnitNorm hw] at this
    exact this
  · have := (re_iff (h := h) hG v).not
    push Not at this
    exact ⟨fun H n => let ⟨c, a, b⟩ := this.1 n; H c a b, fun H c a b => H (this.2 ⟨c, a, b⟩)⟩
lemma mem_normIdeles_iff_mem_range_sup (hG : GalOver k L) (a : IdeleGroup₄ k) : a ∈ NmI k L ↔ a ∈ (nI h).range ⊔ C0 k := by
  rw [mem_normIdeles_iff_mem_range_localNorm (h := h) hG]
  constructor
  · rintro ⟨h1, h2⟩
    choose W hW using ex_w h
    choose b hb using fun v => h1 v _ (hW v)
    let u : Pl L → Pl k := A.und (IntermediateField.inclusion h).toRingHom
    have hu : ∀ w, w ∈ placesOver₅ h (u w) := fun w => mem_placesOverHom.2 (A.liesOver_placeBelow₂ _ w)
    let B : ∀ w, (FinitePlaceCompletion w)ˣ := fun w => if e : W (u w) = w then e ▸ b (u w) else 1
    have hB : ∀ v, B (W v) = b v := fun v => by
      have e := eq_of_mem_placesOver (hu (W v)) (hW v)
      have : ∀ v', v' = v → ∀ e : W v' = W v, e ▸ b v' = b v := by rintro _ rfl _; rfl
      simp only [B, dif_pos (congrArg W e)]
      exact this _ e _
    have hB' : ∀ v, ∀ w ∈ placesOver₅ h v, w ≠ W v → B w = 1 := fun v w hw n =>
      dif_neg fun e => n (by rw [← e, eq_of_mem_placesOver (hu w) hw])
    obtain ⟨T, hT⟩ := R.exists_finset_ideleComponent_mem_units₂ a
    obtain ⟨y, hy⟩ := exists_unit (E := L) (fun w => B w) (fun w => Units.ne_zero _)
      ((T.image W).eventually_cofinite_notMem.mono fun w hw => mem_completionUnits_iff_valued.1 (by
        by_cases e : w = W (u w)
        · rw [e, hB]
          exact mem_integerUnits_of_localUnitNorm_mem (hW _) (hb _ ▸ hT _ fun n => hw (e ▸ Finset.mem_image_of_mem W n))
        · rw [hB' _ _ (hu w) e]; exact one_mem _))
    rw [idele_eq_real_mul_complex_mul_finite₂ a]
    refine mul_mem (mul_mem (prod_mem fun v _ => ?_) (Subgroup.mem_sup_right ⟨rfl, fun _ => by simp⟩))
      (Subgroup.mem_sup_left ⟨(1, y), idele_ext₃ (by rw [ideleNormMap_fst]; ext <;> simp) fun v => ?_⟩)
    · by_cases e : ∃ w, reBelow h w = v
      · obtain ⟨w, rfl⟩ := e
        exact Subgroup.mem_sup_left ⟨_, ideleNormMap_realIdele w _⟩
      · exact Subgroup.mem_sup_right (realIdele_mem_positiveArchimedean_of_pos v (h2 v (not_exists.1 e)))
    · have : ∀ w, evI w ((1, y) : IdeleGroup₄ L) = B w := fun w => Units.ext (hy w)
      rw [finiteComponent_ideleNormMap, Finset.prod_eq_single_of_mem _ (hW v) fun w hw n => by rw [this, hB' v w hw n, map_one],
        this, hB, hb]; rfl
  · intro H
    obtain ⟨_, ⟨b, rfl⟩, c, hc, rfl⟩ := Subgroup.mem_sup.1 H
    refine ⟨fun v w hw => ?_, fun v n => ?_⟩
    · rw [map_mul, show evI v c = 1 from Units.ext (by rw [coe_ideleComponent₃, hc.1]; rfl), mul_one, finiteComponent_ideleNormMap]
      exact prod_mem fun w' h' => range_eq hG h' hw ⟨_, rfl⟩
    · simpa [ideleNormMap_fst, Finset.filter_false_of_mem fun w _ => n w] using hc.2 v
lemma isN (h : k ≤ L) : T.IsIdeleNorm h (nI h) := ⟨continuous_ideleNormMap, ideleNormMap_principal, fun _ _ hw b _ e =>
  (ideleNormMap_localIdele hw b).trans (congrArg _ (Units.ext ((coe_localUnitNorm hw b).trans e.symm))), ideleNormMap_realIdele, ideleNormMap_complex_eq_one, mem_normIdeles_iff_mem_range_sup⟩
lemma closure_ideleNorms_eq_range_sup (hG : GalOver k L) : Subgroup.closure (NmI k L) = (nI hG.1).range ⊔ C0 k := by
  rw [show NmI k L = ((nI hG.1).range ⊔ C0 k : Subgroup _) from Set.ext (mem_normIdeles_iff_mem_range_sup hG), Subgroup.closure_eq]
lemma isOpen_normIdeles₂ (hU : T.LocUnr) (hG : GalOver k L) : IsOpen (NmI k L) := by
  have h := hG.1
  obtain ⟨n, n0, hn⟩ := ram_finite L
  have f : ∀ᶠ v : Pl k in cofinite, v.valuation k (n : k) = 1 := val_one_ae (by exact_mod_cast n0)
  let S := (eventually_cofinite.1 f).toFinset
  rw [show NmI k L = ((nI hG.1).range ⊔ C0 k : Subgroup _) from Set.ext (mem_normIdeles_iff_mem_range_sup hG)]
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
  choose W hW using ex_w h
  have e1 : ∀ᶠ a : IdeleGroup₄ k in 𝓝 1, ∀ v ∈ S, evI v a ∈ (localNormAtPlace h v (W v)).range := (eventually_all_finset S).2 fun v _ =>
    ((continuous_ideleComponent₄ v).tendsto' 1 1 (map_one _)).eventually (IsOpen.mem_nhds (show IsOpen ((localNormAtPlace h v (W v)).range : Set (FinitePlaceCompletion v)ˣ) by
      rw [range_localUnitNorm (hW v)]
      exact Loc.isOpen_localNorms (x := mvP (ptV k v) _ (ptV L (W v)).max (over_of (hW v))) ⟨h, rfl⟩) (one_mem (localNormAtPlace h v (W v)).range))
  have e2 : ∀ᶠ a : IdeleGroup₄ k in 𝓝 1, ∀ v, 0 < (a.1.1 v : ℝ) := eventually_all.2 fun v =>
    (isOpen_lt continuous_const (by fun_prop)).mem_nhds (by simp)
  filter_upwards [e1, e2, (isOpen_idelesUnitOutside ∅).mem_nhds (one_mem _)] with a a1 a2 a3
  refine (mem_normIdeles_iff_mem_range_sup hG a).1 ((mem_normIdeles_iff_mem_range_localNorm (h := h) hG a).2 ⟨fun v w hw => ?_, fun v _ => a2 v⟩)
  by_cases hv : v ∈ S
  · exact range_eq hG (hW v) hw (a1 v hv)
  · rw [← SetLike.mem_coe, range_localUnitNorm hw]
    refine hU (mvP (ptV k v) _ (ptV L w).max (over_of hw)) (ptV L w) ⟨h, rfl⟩ (fun g hg => ⟨Ideal.inertia_le_stabilizer _ hg.1,
      hn _ (fun m => hv ((Set.Finite.mem_toFinset _).2 (ne_of_lt ?_))) hg.1⟩) _ (mem_completionUnits_iff_valued.2 (mem_idelesUnitOutside₂.1 a3 v (by simp)))
    rw [← map_natCast (algebraMap (𝓞 k) k), HeightOneSpectrum.valuation_lt_one_iff_mem, ← over_of hw]
    simpa [Ideal.under, Ideal.mem_comap] using m
end ClassFieldsTheory.B
namespace ClassFieldsTheory
theorem existsIdeleNorm_holds : T.ExistsIdeleNorm := fun _ _ _ _ h => ⟨_, B.isN h⟩
theorem normGroup_properties (hU : T.LocUnr) : T.NormGroupProperties := fun k L _ hL hG => by
  have : NumberField L := { to_finiteDimensional := hL }
  have e : (Subgroup.closure (NmI k L) : Set (IdeleGroup₄ k)) = NmI k L := by
    rw [B.closure_ideleNorms_eq_range_sup hG]; exact Set.ext fun a => (B.mem_normIdeles_iff_mem_range_sup hG a).symm
  refine ⟨Subgroup.isOpen_mono le_sup_left (by rw [e]; exact B.isOpen_normIdeles₂ hU hG), fun a => ⟨fun H => ?_, fun ⟨u, b, hb, e⟩ =>
    e ▸ mul_mem (Subgroup.mem_sup_right ⟨u, rfl⟩) (Subgroup.mem_sup_left (Subgroup.subset_closure hb))⟩⟩
  obtain ⟨b, hb, _, ⟨u, rfl⟩, rfl⟩ := Subgroup.mem_sup.1 H
  exact ⟨u, b, e.subset hb, mul_comm _ _⟩
end ClassFieldsTheory
end
end
section
open scoped NumberField Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F ClassFieldsTheory.K IsDedekindDomain NumberField Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace ClassFieldsTheory.S
variable {k L L' : Fld} [NumberField k] {A B : Type} [CommGroup A] [CommGroup B]
lemma artinMap_eq_of_ker_le (H : Hyp) {χ : Gal k →* A} {ω} {χ' : Gal k →* B} {ω'} (h : IsArtinMapAlmostEverywhere k χ ω) (h' : IsArtinMapAlmostEverywhere k χ' ω') (o : Op χ)
    (o' : Op χ') (l : ∀ g, χ g = 1 → χ' g = 1) {a g} (e : ω a = χ g) : ω' a = χ' g := by
  obtain ⟨μ, hμ, r⟩ := (o.prod o').art H
  obtain ⟨t, ht⟩ := r.le ⟨a, rfl⟩
  have e1 : χ t = ω a := by rw [h.uniq H (hμ.comp (MonoidHom.fst _ _))]; exact congrArg Prod.fst ht
  have e2 : χ' t = ω' a := by rw [h'.uniq H (hμ.comp (MonoidHom.snd _ _))]; exact congrArg Prod.snd ht
  have := l (t⁻¹ * g) (by rw [map_mul, map_inv, e1, e, inv_mul_cancel])
  rwa [map_mul, map_inv, inv_mul_eq_one, e2] at this
def RepresentsArtinSymbol₂ (L : Fld) (a : IdeleGroup₄ k) (g : Gal k) : Prop := ∀ (A : Type) [CommGroup A] (χ : Gal k →* A) (ω),
  (∀ t : Gal k, (t : G) ∈ Gal L → χ t = 1) → IsArtinMapAlmostEverywhere k χ ω → ω a = χ g
def RepresentsArtinSymbol (a : IdeleGroup₄ k) (g : Gal k) : Prop := ∀ L, AbG k L → RepresentsArtinSymbol₂ L a g
lemma artinRelation_iff_character_eq (H : Hyp) (hL : AbG k L) {χ : Gal k →* A} {ω} (c : Cut χ L) (h : IsArt k χ ω) {a g} :
    RepresentsArtinSymbol₂ L a g ↔ ω a = χ g := ⟨fun r => r A χ ω (fun t => (c t).2) (isArt_w h (c.op hL)), fun e _ _ _ _ l h' =>
  artinMap_eq_of_ker_le H (isArt_w h (c.op hL)) h' (c.op hL) ⟨L, hL.2.1, l⟩ (fun t e => l t ((c t).1 e)) e⟩
lemma RepresentsArtinSymbol₂.mono (l : L ≤ L') {a : IdeleGroup₄ k} {g} (h : RepresentsArtinSymbol₂ L' a g) : RepresentsArtinSymbol₂ L a g :=
  fun A _ χ ω e => h A χ ω fun t ht => e t (Gal_anti l ht)
lemma RepresentsArtinSymbol₂.mul {a b : IdeleGroup₄ k} {g t} (h : RepresentsArtinSymbol₂ L a g) (h' : RepresentsArtinSymbol₂ L b t) : RepresentsArtinSymbol₂ L (a * b) (g * t) :=
  fun A _ χ ω e w => by rw [map_mul, map_mul, h A χ ω e w, h' A χ ω e w]
lemma RepresentsArtinSymbol₂.inv {a : IdeleGroup₄ k} {g} (h : RepresentsArtinSymbol₂ L a g) : RepresentsArtinSymbol₂ L a⁻¹ g⁻¹ :=
  fun A _ χ ω e w => by rw [map_inv, map_inv, h A χ ω e w]
lemma RepresentsArtinSymbol₂.congr {a : IdeleGroup₄ k} {g t} (h : RepresentsArtinSymbol₂ L a g) (m : ((g⁻¹ * t : Gal k) : G) ∈ Gal L) : RepresentsArtinSymbol₂ L a t :=
  fun A _ χ ω e w => by rw [h A χ ω e w, ← inv_mul_eq_one, ← map_inv, ← map_mul, e _ m]
lemma RepresentsArtinSymbol₂.ker (H : Hyp) (hL : AbG k L) {a : IdeleGroup₄ k} {g} (h : RepresentsArtinSymbol₂ L a g) : (g : G) ∈ Gal L ↔ a ∈ IdeleNormGroup k L := by
  obtain ⟨A, _, _, χ, ω, -, -, c, w, n⟩ := exists_artinMap_of_abelian H hL
  rw [← c, ← (artinRelation_iff_character_eq H hL c w).1 h, ← n]; rfl
lemma RepresentsArtinSymbol₂.uniq (H : Hyp) (hL : AbG k L) {a : IdeleGroup₄ k} {g t} (h : RepresentsArtinSymbol₂ L a g) (h' : RepresentsArtinSymbol₂ L a t) :
    ((g⁻¹ * t : Gal k) : G) ∈ Gal L := ((h.inv.mul h').ker H hL).2 (by simp [one_mem])
lemma artinRelation_one_of_mem_ideleNormGroup (H : Hyp) (hL : AbG k L) {a : IdeleGroup₄ k} (h : a ∈ IdeleNormGroup k L) : RepresentsArtinSymbol₂ L a 1 := by
  obtain ⟨A, _, _, χ, ω, -, -, c, w, n⟩ := exists_artinMap_of_abelian H hL
  rw [artinRelation_iff_character_eq H hL c w, map_one, ← MonoidHom.mem_ker, n]; exact h
lemma abelianExtension_self : AbG k k := ⟨le_rfl, inferInstance, fun _ a _ b =>
  mul_mem (mul_mem (mul_mem a b) (inv_mem a)) (inv_mem b)⟩
lemma abelianExtension_sup (h : AbG k L) (h' : AbG k L') : AbG k (L ⊔ L') := by
  have := h.2.1; have := h'.2.1
  exact ⟨h.1.trans le_sup_left, inferInstance, fun a x b y => mem_Gal_sup.2 ⟨h.2.2 a x b y, h'.2.2 a x b y⟩⟩
lemma exists_representsArtinSymbol_of_isClosed {C : Set (Gal k)} (hC : IsClosed C) {a : IdeleGroup₄ k} (h : ∀ L, AbG k L → ∃ g ∈ C, RepresentsArtinSymbol₂ L a g) :
    ∃ g ∈ C, RepresentsArtinSymbol a g := by
  have : CompactSpace (Gal k) := isCompact_iff_compactSpace.1 (isClosed_Gal k).isCompact
  have : Nonempty {L // AbG k L} := ⟨⟨k, abelianExtension_self⟩⟩
  have cl : ∀ L : {L // AbG k L}, IsClosed (C ∩ {g | RepresentsArtinSymbol₂ L.1 a g}) := fun L => hC.inter (by
    have := L.2.2.1
    refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun g hg => mem_of_superset
      (((isOpen_Gal L.1).preimage (f := fun t : Gal k => ((t⁻¹ * g : Gal k) : G)) (by fun_prop)).mem_nhds
        (by simp [one_mem])) fun t ht r => hg (RepresentsArtinSymbol₂.congr r ht)))
  obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    (fun L : {L // AbG k L} => C ∩ {g | RepresentsArtinSymbol₂ L.1 a g}) (fun L L' => ⟨⟨_, abelianExtension_sup L.2 L'.2⟩,
      fun g h => ⟨h.1, h.2.mono le_sup_left⟩, fun g h => ⟨h.1, h.2.mono le_sup_right⟩⟩) (fun L => h L.1 L.2)
    (fun L => (cl L).isCompact) cl
  rw [Set.mem_iInter] at hg
  exact ⟨g, (hg ⟨k, abelianExtension_self⟩).1, fun L hL => (hg ⟨L, hL⟩).2⟩
lemma exists_representsArtinSymbol (H : Hyp) (a : IdeleGroup₄ k) : ∃ g, RepresentsArtinSymbol a g := (exists_representsArtinSymbol_of_isClosed isClosed_univ fun L hL => by
  obtain ⟨A, _, _, χ, ω, s, -, c, w, -⟩ := exists_artinMap_of_abelian H hL
  obtain ⟨g, e⟩ := s (ω a)
  exact ⟨g, trivial, (artinRelation_iff_character_eq H hL c w).2 e.symm⟩).imp fun _ h => h.2
lemma inv_mul_mem_galois_of_abelianization_eq (hL : AbG k L) {g t : Gal k} (e : toAb g = toAb t) : ((g⁻¹ * t : Gal k) : G) ∈ Gal L :=
  have := hL.2.1; mem_of_toAb (N := L) inf_le_right hL.2.2 e
lemma eq_of_ab {g t : Gal k} (h : ∀ L, AbG k L → ((g⁻¹ * t : Gal k) : G) ∈ Gal L) : toAb g = toAb t := by
  rw [← inv_mul_eq_one, ← toAb_inv, ← toAb_mul]
  by_contra n
  obtain ⟨V, N, _, h1, h2, h3, h4⟩ := sep n
  obtain ⟨L, a, b, c, d⟩ := exists_fld' (k := k) le_rfl h1 h2
  exact h4 (d _ h1 inf_le_left ⟨(g⁻¹ * t).2, h L ⟨b, a, fun x hx y hy => c (h3 x hx y hy)⟩⟩)
lemma RepresentsArtinSymbol.iff (H : Hyp) {a : IdeleGroup₄ k} {g t} (h : RepresentsArtinSymbol a g) : toAb g = toAb t ↔ RepresentsArtinSymbol a t :=
  ⟨fun e L hL => (h L hL).congr (inv_mul_mem_galois_of_abelianization_eq hL e), fun h' => eq_of_ab fun L hL => (h L hL).uniq H hL (h' L hL)⟩
lemma RepresentsArtinSymbol.mul {a b : IdeleGroup₄ k} {g t} (h : RepresentsArtinSymbol a g) (h' : RepresentsArtinSymbol b t) : RepresentsArtinSymbol (a * b) (g * t) :=
  fun L hL => (h L hL).mul (h' L hL)
def pG (H : Hyp) (k : Fld) [NumberField k] : IdeleGroup₄ k →* Ab (Gal k) :=
  MonoidHom.mk' (fun a => toAb (exists_representsArtinSymbol H a).choose) fun a b => ((exists_representsArtinSymbol H _).choose_spec.iff H).2
    ((exists_representsArtinSymbol H a).choose_spec.mul (exists_representsArtinSymbol H b).choose_spec)
lemma globalReciprocity_eq_iff_representsArtinSymbol (H : Hyp) {a : IdeleGroup₄ k} {g} : pG H k a = toAb g ↔ RepresentsArtinSymbol a g := (exists_representsArtinSymbol H a).choose_spec.iff H
lemma globalReciprocity_eq_one_of_universalNorm (H : Hyp) {a : IdeleGroup₄ k} (h : ∀ L, AbG k L → a ∈ IdeleNormGroup k L) : pG H k a = 1 :=
  (globalReciprocity_eq_iff_representsArtinSymbol H (g := 1)).2 fun L hL => artinRelation_one_of_mem_ideleNormGroup H hL (h L hL)
lemma globalReciprocity_eq_one_of_positiveArchimedean (H : Hyp) {a : IdeleGroup₄ k} (h : a ∈ C0 k) : pG H k a = 1 :=
  globalReciprocity_eq_one_of_universalNorm H fun L hL => B.C0_le (H.ng k L hL.2.1 (galois_of_abelian hL)).1 h
lemma continuous_globalReciprocity₂ (H : Hyp) : Continuous (pG H k) := continuous_of_continuousAt_one _ fun s hs => by
  rw [map_one] at hs
  obtain ⟨t, ht, l⟩ := (mem_nhds_subtype _ _ _).1 (((cont_toAb (Gal k)).tendsto' 1 1 rfl) hs)
  obtain ⟨N, hN, l'⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb t).1 ht
  let q := QuotientGroup.mk' (((Gal N).subgroupOf (Gal k)).map (QuotientGroup.mk' (commutator (Gal k)).topologicalClosure))
  obtain ⟨L, hL, c⟩ := Op.cut (χ := q.comp (QuotientGroup.mk' _)) ⟨N, hN, fun g hg =>
    (QuotientGroup.eq_one_iff _).2 ⟨g, hg, rfl⟩⟩
  refine mem_map.2 <| mem_of_superset ((H.ng k L hL.2.1 (galois_of_abelian hL)).1.mem_nhds (one_mem _)) fun a ha => ?_
  obtain ⟨g, e⟩ := toAb_surj (pG H k a)
  obtain ⟨u, hu, e'⟩ := (QuotientGroup.eq_one_iff _).1 ((c g).2 ((((globalReciprocity_eq_iff_representsArtinSymbol H).1 e L hL).ker H hL).2 ha))
  change pG H k a ∈ s
  rw [e.trans e'.symm]; exact l (a := u) (l' hu)
end ClassFieldsTheory.S
end
end
section
open scoped NumberField Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F ClassFieldsTheory.K IsDedekindDomain NumberField Filter WithZero
noncomputable section
namespace ClassFieldsTheory.S
structure Hy : Prop extends Hyp where
  lg : T.LocGlob
  rg : T.RealGlob
  ge : GlobEx
  ch : Chevalley
variable {x y z : Pt} {L : Fld}
def iD (x : Pt) : x.D →* Gal x.k := Subgroup.inclusion loc_le
def up (x : Pt) (hL : AbG x.k L) : Pt := ptP L hL.2.1 x.P x.max
lemma up_le (hL : AbG x.k L) : x.IsLocalExtension (up x hL) := ⟨hL.1, rfl⟩
lemma up_D (hL : AbG x.k L) : (up x hL).D = x.D ⊓ Gal L := ab_D (up_le hL)
lemma up_ab (hL : AbG x.k L) : x.Ab (up x hL) := ⟨up_le hL, fun a ha b hb =>
  ⟨(ab_self x).2 a ha b hb |>.1, hL.2.2 a ha.2 b hb.2⟩⟩
lemma loc_a (H : Hy) (l : x.IsLocalExtension y) (hL : AbG x.k y.k) (b) : atI x.v b ∈ IdeleNormGroup x.k y.k ↔ b ∈ x.LocalNormGroup y := by
  obtain ⟨A, _, _, χ, ω, -, -, c, w, n⟩ := exists_artinMap_of_abelian H.1 hL
  rw [← n]; exact (H.lg x y l hL A χ ω c w).1 b
lemma loc_b (H : Hy) (hL : AbG x.k L) (b) : ∃ g : x.D, RepresentsArtinSymbol₂ L (atI x.v b) (iD x g) := by
  obtain ⟨A, _, _, χ, ω, -, -, c, w, n⟩ := exists_artinMap_of_abelian H.1 hL
  obtain ⟨g, h, e⟩ := ((H.lg x _ (up_le hL) hL A χ ω c w).2 _).1 ⟨b, rfl⟩
  exact ⟨⟨g, h⟩, (artinRelation_iff_character_eq H.1 hL c w).2 e.symm⟩
lemma loc_c (H : Hy) (hL : AbG x.k L) (g : x.D) : ∃ b, RepresentsArtinSymbol₂ L (atI x.v b) (iD x g) := by
  obtain ⟨A, _, _, χ, ω, -, -, c, w, n⟩ := exists_artinMap_of_abelian H.1 hL
  obtain ⟨b, e⟩ := ((H.lg x _ (up_le hL) hL A χ ω c w).2 _).2 ⟨iD x g, g.2, rfl⟩
  exact ⟨b, (artinRelation_iff_character_eq H.1 hL c w).2 e⟩
lemma loc_d (H : Hy) (b) : ∃ g : x.D, RepresentsArtinSymbol (atI x.v b) (iD x g) := by
  have c : IsClosed (Dec x.P : Set G) := by
    rw [show (Dec x.P : Set G) = ⋂ a : Zb, {g | ¬ (g • a ∈ x.P ↔ a ∈ x.P)}ᶜ from Set.ext fun g => by
      simpa using ⟨fun h a => smul_mem_iff_of_Dec h a, mem_Dec_of⟩]
    exact isClosed_iInter fun a => (isOpen_smul a fun y => ¬ (y ∈ x.P ↔ a ∈ x.P)).isClosed_compl
  obtain ⟨g, h, r⟩ := exists_representsArtinSymbol_of_isClosed (C := {g : Gal x.k | (g : G) ∈ Dec x.P}) (c.preimage continuous_subtype_val)
    (a := atI x.v b) fun L hL => let ⟨g, h⟩ := loc_b H hL b; ⟨iD x g, g.2.1, h⟩
  exact ⟨⟨g, h, g.2⟩, r⟩
lemma ex_glob (H : Hy) (U : Subgroup x.Kˣ) (o : IsOpen (U : Set x.Kˣ)) (f : U.index ≠ 0) :
    ∃ L, ∃ hL : AbG x.k L, x.LocalNormGroup (up x hL) ⊆ U := by
  obtain ⟨T, d, hT⟩ := H.ch x.k {x.v} {x.v} _ (Nat.pos_of_ne_zero f)
  let V : Subgroup (IdeleGroup₄ x.k) := U.comap (evI x.v) ⊓ IdelesUnitOutside₂ {x.v} ⊓ ⨅ t ∈ T, (PrincipalUnits₅ t (-1)).comap (evI t)
  have oV : IsOpen (V : Set (IdeleGroup₄ x.k)) := by
    simp only [V, Subgroup.coe_inf, Subgroup.coe_iInf]
    exact ((o.preimage (continuous_ideleComponent₄ _)).inter (isOpen_idelesUnitOutside _)).inter
      (isOpen_biInter_finset fun t _ => (isOpen_principalUnits₃ t _).preimage (continuous_ideleComponent₄ t))
  have o' := Subgroup.isOpen_mono (le_sup_right : V ≤ (principalIdele₄ x.k).range ⊔ V) oV
  obtain ⟨L, hL, e⟩ := H.ge x.k _ o' (B.fin_idx o' le_sup_left) le_sup_left
  refine ⟨L, hL, fun b hb => ?_⟩
  obtain ⟨_, ⟨u, rfl⟩, c, ⟨⟨c1, c2⟩, c3⟩, ec⟩ := Subgroup.mem_sup.1 ((e _).2
    (((H.ng x.k L hL.2.1 (galois_of_abelian hL)).2 _).1 ((loc_a H (up_le hL) hL b).2 hb)))
  have k : ∀ w, w ≠ x.v → (evI w c⁻¹ : FinitePlaceCompletion w) = algebraMap x.k _ u := fun w hw => by
    have := congrArg (evI w) ec
    rw [map_mul, B.finiteComponent_localIdele_of_ne hw, mul_eq_one_iff_eq_inv] at this
    rw [map_inv, ← this]; rfl
  obtain ⟨r, -, rfl⟩ := hT u (fun w hw => by
      rw [← val_alg, ← k w (by simpa using hw)]; exact mem_idelesUnitOutside₂.1 (inv_mem c2) w (by simpa using hw))
    fun t ht => by
      rw [← val_alg, map_sub, map_one, ← k t fun e => Finset.disjoint_left.1 d ht (by simp [e]), map_inv]
      exact (inv_mem (Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 c3 t) ht : evI t c ∈ PrincipalUnits₅ t (-1))).2.trans_lt (by rw [← exp_zero, exp_lt_exp]; omega)
  have := congrArg (evI x.v) ec
  rw [map_mul, B.finiteComponent_localIdele, map_pow, map_pow] at this
  exact this ▸ mul_mem (U.pow_index_mem _) c1
lemma localNorm_injective₂ (l : x.IsLocalExtension y) (e : y.D = x.D) : Function.Injective (x.nm y) := fun a b h => by
  obtain ⟨f, hf⟩ := (ext x y l).exists
  have d := locDeg l hf
  rw [e, Subgroup.relIndex_self] at d
  rw [localNorm_eq₂ l.1 ((isExt_iff l.1).1 hf), localNorm_eq₂ l.1 ((isExt_iff l.1).1 hf)] at h
  let _ := f.toAlgebra
  rw [← A.norm_one d a, h, A.norm_one d b]
lemma mem_localNorms_iff_of_eq_norm {x' y' : Pt} (l : x.IsLocalExtension x') (e : x'.D = x.D) (l' : x'.IsLocalExtension y') (ly : x.IsLocalExtension y) (ey : y'.D = y.D)
    {a : x.Kˣ} {b : x'.Kˣ} (h : (a : x.K) = x.nm x' b) : a ∈ x.LocalNormGroup y ↔ b ∈ x'.LocalNormGroup y' :=
  ⟨fun m => let ⟨c, hc⟩ := Loc.localNorms_mono (Loc.le_tr l l') ly ey.ge m
    ⟨c, localNorm_injective₂ l e (h.symm.trans (hc.trans (WeilDeligneTheory.L.localNorm_trans₂ l l' _).symm))⟩,
  fun ⟨c, hc⟩ => Loc.localNorms_mono ly (Loc.le_tr l l') ey.le ⟨c, by rw [h, hc, WeilDeligneTheory.L.localNorm_trans₂ l l']⟩⟩
lemma model {N : Fld} (hN : FiniteDimensional ℚ N) [(Gal N).Normal] (m : y.k ≤ N) :
    ∃ y', y.IsLocalExtension y' ∧ y'.D = y.D ∧ Gal y'.k = y.D ⊔ Gal N := by
  obtain ⟨K, hK, e⟩ := fld_of_sub (y.D ⊔ Gal N) hN le_sup_right
  have h : Gal K ≤ Gal y.k := e ▸ sup_le loc_le (Gal_anti m)
  exact ⟨ptP K hK y.P y.max, ⟨fun a ha => mem_of_fixed fun g hg => mem_Gal.1 (h hg) a ha, rfl⟩,
    le_antisymm (fun g hg => ⟨hg.1, h hg.2⟩) fun g hg => ⟨hg.1, e.ge (Subgroup.mem_sup_left hg)⟩, e⟩
lemma model_ab {N : Fld} [(Gal N).Normal] {x' y' : Pt} (h : x.Ab y) (l : x.IsLocalExtension x') (ly : y.IsLocalExtension y')
    (e : Gal x'.k = x.D ⊔ Gal N) (ey : Gal y'.k = y.D ⊔ Gal N) : x'.IsLocalExtension y' ∧ AbG x'.k y'.k := by
  have m : x'.k ≤ y'.k := fun a ha => mem_of_fixed fun g hg =>
    mem_Gal.1 (e.ge (sup_le_sup_right (WeilDeligneTheory.L.D_le h.1) _ (ey.le hg))) a ha
  refine ⟨⟨m, l.2.symm.trans (h.1.2.trans ly.2)⟩, m, y'.fd, fun a ha b hb => ?_⟩
  obtain ⟨u, hu, n, hn, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 (e.le ha)
  obtain ⟨v, hv, n', hn', rfl⟩ := Subgroup.mem_sup_of_normal_right.1 (e.le hb)
  have := comm_mod (M := Gal N) (a := u * n) (b := v * n') (u := u) (v := v) (by simpa) (by simpa)
  simpa only [mul_inv_cancel_left] using ey.ge (mul_mem (Subgroup.mem_sup_left (h.2 u hu v hv)) (Subgroup.mem_sup_right this))
lemma ord_rev (H : Hy) (hy : x.Ab y) (hz : x.Ab z) (h : x.LocalNormGroup z ⊆ x.LocalNormGroup y) : z.D ≤ y.D := fun g hg => by
  obtain ⟨N, hN, le, nm⟩ := exists_normal (y.k ⊔ z.k)
  have : (Gal N).Normal := ⟨fun x hx g => nm g x hx⟩
  obtain ⟨x', x1, x2, x3⟩ := model hN (hy.1.1.trans (le_sup_left.trans le))
  obtain ⟨y', y1, y2, y3⟩ := model (y := y) hN (le_sup_left.trans le)
  obtain ⟨z', z1, z2, z3⟩ := model (y := z) hN (le_sup_right.trans le)
  obtain ⟨y4, y5⟩ := model_ab hy x1 y1 x3 y3
  obtain ⟨z4, z5⟩ := model_ab hz x1 z1 x3 z3
  obtain ⟨b, r⟩ := loc_c H (abelianExtension_sup y5 z5) ⟨g, x2.ge (WeilDeligneTheory.L.D_le hz.1 hg)⟩
  obtain ⟨n, hn⟩ := exists_localNorm_hom x1
  have m := (loc_a H z4 z5 b).1 (((r.mono le_sup_right).ker H.1 z5).1 (z2.ge hg).2)
  have m' := (mem_localNorms_iff_of_eq_norm x1 x2 y4 hy.1 y2 (hn b)).1 (h ((mem_localNorms_iff_of_eq_norm x1 x2 z4 hz.1 z2 (hn b)).2 m))
  exact y2.le ⟨(y1.2.symm.trans (hy.1.2.symm.trans hz.1.2)).symm ▸ hg.1,
    ((r.mono le_sup_left).ker H.1 y5).2 ((loc_a H y4 y5 b).2 m')⟩
lemma glob (H : Hy) (hy : x.Ab y) : ∃ L, ∃ hL : AbG x.k L, (up x hL).D = y.D := by
  obtain ⟨L, hL, h⟩ := ex_glob H (NmS x y) (Loc.coe_localNormSubgroup₂ hy.1 ▸ Loc.isOpen_localNorms hy.1) (locAb herbrandQuotientProperties_holds x y hy).2
  have l := ord_rev H hy (up_ab hL) (Loc.coe_localNormSubgroup₂ hy.1 ▸ h)
  obtain ⟨A, _, _, χ, -, c⟩ := ex_char hL
  let q := QuotientGroup.mk' ((y.D.subgroupOf (Gal x.k)).map χ)
  obtain ⟨L', hL', c'⟩ := ((c.op hL).comp q).cut
  refine ⟨L', hL', le_antisymm (fun g hg => ?_) fun g hg => ?_⟩
  · rw [up_D] at hg
    obtain ⟨d, hd, e⟩ := (QuotientGroup.eq_one_iff _).1 ((c' ⟨g, hg.1.2⟩).2 hg.2)
    have := (c (d⁻¹ * ⟨g, hg.1.2⟩)).1 (by rw [map_mul, map_inv, e, inv_mul_cancel])
    simpa using mul_mem (show (d : G) ∈ y.D from hd) (l ((up_D hL).ge
      ⟨x.D.mul_mem (x.D.inv_mem (WeilDeligneTheory.L.D_le hy.1 hd)) hg.1, this⟩))
  · have m := WeilDeligneTheory.L.D_le hy.1 hg
    exact (up_D hL').ge ⟨m, (c' ⟨g, m.2⟩).1 ((QuotientGroup.eq_one_iff _).2 ⟨⟨g, m.2⟩, hg, rfl⟩)⟩
end ClassFieldsTheory.S
end
end
section
open scoped NumberField Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F ClassFieldsTheory.K IsDedekindDomain NumberField Filter WithZero
noncomputable section
namespace ClassFieldsTheory.S
variable {x y : Pt}
lemma abelianization_eq_iff_representsArtinSymbol_local (H : Hy) {b} {g t : x.D} (h : RepresentsArtinSymbol (atI x.v b) (iD x g)) : toAb g = toAb t ↔ RepresentsArtinSymbol (atI x.v b) (iD x t) := by
  refine ⟨fun e L hL => (h L hL).congr ((up_D hL).le (ab_mem (up_ab hL) e)).2, fun h' => ?_⟩
  rw [← inv_mul_eq_one, ← toAb_inv, ← toAb_mul]
  by_contra n
  obtain ⟨y, hy, m⟩ := exists_abelian_not_mem_of_toAb_ne_one₂ n
  obtain ⟨L, hL, e⟩ := glob H hy
  exact m (e.le ((up_D hL).ge ⟨(g⁻¹ * t).2, (h L hL).uniq H.1 hL (h' L hL)⟩))
def pL (H : Hy) (x : Pt) : x.Kˣ →* Ab x.D :=
  MonoidHom.mk' (fun b => toAb (loc_d H b).choose) fun a b => (abelianization_eq_iff_representsArtinSymbol_local H (loc_d H _).choose_spec).2 (by
    rw [map_mul, map_mul]; exact (loc_d H a).choose_spec.mul (loc_d H b).choose_spec)
lemma localReciprocity_eq_iff_representsArtinSymbol (H : Hy) {b} {g : x.D} : pL H x b = toAb g ↔ RepresentsArtinSymbol (atI x.v b) (iD x g) := abelianization_eq_iff_representsArtinSymbol_local H (loc_d H b).choose_spec
lemma isLocalReciprocity_localReciprocity (H : Hy) (x : Pt) : IsPhiL x (pL H x) := by
  refine ⟨fun π g hπ e => ?_, fun y hy => ?_⟩
  · have := x.max
    obtain ⟨φ, hφ⟩ := ex_frob x.k x.P
    have hD : φ ∈ x.D := frob_loc hφ
    refine frob_iff.2 ((isDeg_iff hφ).2 ⟨mem_Ine.2 fun a => ?_, (Gal x.k).mul_mem ((Gal x.k).inv_mem (zpow_mem hφ.1 _)) g.2.2⟩)
    let V : Subgroup G :=
      { carrier := {d | d ∈ x.D ∧ d • a - a ∈ x.P}
        one_mem' := ⟨one_mem _, by simp⟩
        mul_mem' := fun {c d} hc hd => ⟨mul_mem hc.1 hd.1, by
          have := add_mem ((smul_mem_iff_of_Dec hc.1.1 _).2 hd.2) hc.2
          rwa [smul_sub, sub_add_sub_cancel, ← mul_smul] at this⟩
        inv_mem' := fun {c} hc => ⟨inv_mem hc.1, by
          have := neg_mem ((smul_mem_iff_of_Dec (inv_mem hc.1.1) _).2 hc.2)
          rwa [smul_sub, inv_smul_smul, neg_sub] at this⟩ }
    have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {(a : Qb)}) :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
    obtain ⟨y, l, ey⟩ := exists_pt x (V := V) (N := IntermediateField.adjoin ℚ {(a : Qb)}) (fun _ h => h.1)
      fun d hd => ⟨hd.1, by
        rw [show d • a = a from Subtype.ext (mem_Gal_adjoin.1 hd.2), sub_self]; exact zero_mem _⟩
    have i : LocalInertiaGroup x.k x.P ≤ y.D := fun d hd => ey.ge ⟨(weil.le x).2 ((weil.le x).1 hd), hd.1 a⟩
    obtain ⟨L, hL, eL⟩ := glob H (Loc.unr_ab l i)
    obtain ⟨A, _, _, χ, ω, -, -, c, w, -⟩ := exists_artinMap_of_abelian H.1 hL
    have h1 := w.2 x.v x.P x.max x.ov (fun d hd => (c d).2 ((up_D hL).le (eL.ge (i ⟨hd, d.2⟩))).2) ⟨φ, hφ.1⟩ hφ π
    rw [(artinRelation_iff_character_eq H.1 hL c w).1 ((localReciprocity_eq_iff_representsArtinSymbol H).1 e L hL), completion_ord_eq_iff.2 hπ, ← inv_mul_eq_one, ← inv_inj, mul_inv_rev, inv_inv,
      inv_one, ← map_zpow, ← map_inv, ← map_mul, c] at h1
    exact (ey.le (eL.le ((up_D hL).ge ⟨x.D.mul_mem (x.D.inv_mem (zpow_mem hD _)) g.2, h1⟩))).2
  · obtain ⟨L, hL, e⟩ := glob H hy
    refine ⟨fun a g h => ?_, fun g => ?_⟩
    · rw [← e, up_D, Set.Subset.antisymm (Loc.localNorms_mono (up_le hL) hy.1 e.ge) (Loc.localNorms_mono hy.1 (up_le hL) e.le),
        ← loc_a H (up_le hL) hL]
      exact (and_iff_right g.2).trans (((localReciprocity_eq_iff_representsArtinSymbol H).1 h L hL).ker H.1 hL)
    · obtain ⟨b, r⟩ := loc_c H hL g
      obtain ⟨t, ht⟩ := loc_d H b
      exact ⟨b, t, (localReciprocity_eq_iff_representsArtinSymbol H).2 ht, e.le ((up_D hL).ge ⟨(t⁻¹ * g).2, (ht L hL).uniq H.1 hL r⟩)⟩
lemma phi_uniq {φ ψ} (h : IsPhiL x φ) (h' : IsPhiL x ψ) : φ = ψ := by
  have := x.max
  have u : ∀ π, od π = 1 → φ π = ψ π := fun π e => by
    obtain ⟨g, eg⟩ := toAb_surj (φ π)
    obtain ⟨t, et⟩ := toAb_surj (ψ π)
    rw [eg, et]
    exact WeilDeligneTheory.L.toAb_eq_of_isDeg h (fun z hz m => ((h'.2 z hz).1 π t et).2 (((h.2 z hz).1 π g eg).1 m)) one_pos
      (frob_iff.1 (h.1 π g (completion_ord_eq_iff.1 e) eg)) (frob_iff.1 (h'.1 π t (completion_ord_eq_iff.1 e) et))
  obtain ⟨π, hπ⟩ := ex_pi x.v
  ext a
  have := u (a * π ^ (1 - od a)) (by rw [completion_ord_mul, completion_ord_zpow, hπ]; ring)
  rwa [map_mul, map_mul, map_zpow, map_zpow, u π hπ, mul_left_inj] at this
theorem locRec (H : Hy) : LocRec := fun x => ⟨_, isLocalReciprocity_localReciprocity H x, fun _ h => phi_uniq h (isLocalReciprocity_localReciprocity H x)⟩
lemma localReciprocity_eq_construction (H : Hy) (x : Pt) : localArtinMap₂ x = pL H x := phi_uniq (phi_spec (locRec H) x) (isLocalReciprocity_localReciprocity H x)
theorem locEx (H : Hy) : LocEx := fun x U => by
  refine ⟨fun ⟨y, hy, e⟩ => ⟨e ▸ Loc.isOpen_localNorms hy.1, ⟨?_⟩⟩, fun ⟨o, f⟩ => ?_⟩
  · rw [show U = NmS x y from SetLike.coe_injective (e.trans (Loc.coe_localNormSubgroup₂ hy.1).symm)]
    exact (locAb herbrandQuotientProperties_holds x y hy).2
  obtain ⟨L, hL, h⟩ := ex_glob H U o f.1
  obtain ⟨A, _, _, χ, ω, -, -, c, w, n⟩ := exists_artinMap_of_abelian H.1 hL
  let V := (((U.map (ω.comp (atI x.v))).comap (χ.comp (iD x))).map x.D.subtype)
  have := hL.2.1
  have l : x.D ⊓ Gal L ≤ V := fun g hg => ⟨⟨g, hg.1⟩, ⟨1, one_mem _, by
    rw [map_one]; exact ((c _).2 hg.2).symm⟩, rfl⟩
  obtain ⟨y, ly, e⟩ := exists_pt x (V := V) (Subgroup.map_subtype_le _) l
  have hy : x.Ab y := ⟨ly, fun a ha b hb => e.ge (l ((up_D hL).le ((up_ab hL).2 a ha b hb)))⟩
  refine ⟨y, hy, Set.ext fun a => ?_⟩
  obtain ⟨g, r⟩ := loc_d H a
  have r' := (artinRelation_iff_character_eq H.1 hL c w).1 (r L hL)
  rw [← ((isLocalReciprocity_localReciprocity H x).2 y hy).1 a g ((localReciprocity_eq_iff_representsArtinSymbol H).2 r), e]
  refine ⟨fun m => ⟨g, ⟨a, m, r'⟩, rfl⟩, fun ⟨t, ⟨b, m, eb⟩, et⟩ => ?_⟩
  obtain rfl : t = g := Subtype.ext et
  have : b⁻¹ * a ∈ U := h ((loc_a H (up_le hL) hL _).1 (n.le (show ω (atI x.v (b⁻¹ * a)) = 1 by
    rw [map_mul, map_inv, map_mul, map_inv, r', inv_mul_eq_one]; exact eb)))
  simpa using mul_mem m this
variable {k : Fld} [NumberField k]
lemma neg_split (v : {w : InfinitePlace k // w.IsReal}) {b : ℝˣ} (h : (b : ℝ) < 0) :
    ∃ c ∈ C0 k, atR v b = atR v (-1) * c := ⟨atR v (-b), B.realIdele_mem_positiveArchimedean_of_pos v (by simpa), by rw [← map_mul]; simp⟩
lemma isGlobalReciprocity_globalReciprocity (H : Hy) : IsPhiG k (pG H.1 k) := by
  refine ⟨continuous_globalReciprocity₂ _, fun v P hP ho b a g h e => ?_, fun v b => ⟨fun h => globalReciprocity_eq_one_of_positiveArchimedean _ (B.realIdele_mem_positiveArchimedean_of_pos v h), fun h c hc => ?_⟩,
    fun z => globalReciprocity_eq_one_of_positiveArchimedean _ ⟨rfl, fun _ => by simp⟩⟩
  · rw [localReciprocity_eq_construction H, localReciprocity_eq_iff_representsArtinSymbol] at e
    rw [isLocalIdeleAtFinitePlace_unique h (isLocalIdeleAtFinitePlace_localIdele v b)]
    exact (globalReciprocity_eq_iff_representsArtinSymbol _).2 e
  · obtain ⟨t, ht, e⟩ := neg_split v h
    change pG H.1 k (atR v b) = _
    rw [e, map_mul, globalReciprocity_eq_one_of_positiveArchimedean _ ht, mul_one, globalReciprocity_eq_iff_representsArtinSymbol]
    intro L hL
    obtain ⟨A, _, _, χ, ω, -, -, c', w, -⟩ := exists_artinMap_of_abelian H.1 hL
    exact (artinRelation_iff_character_eq H.1 hL c' w).2 (H.rg k L hL A χ ω c' w v c hc)
lemma globalReciprocity_unique {φ ψ} (h : IsPhiG k φ) (h' : IsPhiG k ψ) : φ = ψ := MonoidHom.ext fun a => by
  change a ∈ φ.eqLocus ψ
  rw [idele_eq_real_mul_complex_mul_finite₂ a]
  refine mul_mem (mul_mem (prod_mem fun v _ => ?_) ((h.2.2.2 _).trans (h'.2.2.2 _).symm))
    ((isClosed_eq h.1 h'.1).mem_of_tendsto (tends_prod a) (.of_forall fun S =>
      (prod_mem fun v _ => ?_ : _ ∈ φ.eqLocus ψ)))
  · rcases lt_or_gt_of_ne (a.1.1 v).ne_zero with l | l
    · obtain ⟨f, h0⟩ := exists_ext k v.1.embedding
      obtain ⟨c, hc⟩ := exists_conj f
      have e : IsConjAt k v.1 c := ⟨f, by
        rw [show f.comp (algebraMap k Qb) = v.1.embedding from RingHom.ext h0, InfinitePlace.mk_embedding], hc⟩
      exact ((h.2.2.1 v _).2 l ⟨c, WeilDeligneTheory.B.conj_mem v.2 e⟩ e).trans ((h'.2.2.1 v _).2 l ⟨c, _⟩ e).symm
    · exact ((h.2.2.1 v _).1 l).trans ((h'.2.2.1 v _).1 l).symm
  · obtain ⟨g, e⟩ := toAb_surj (localArtinMap₂ (ptV k v) (evI v a))
    exact (h.2.1 v _ (ptV k v).max (ptV k v).ov _ _ g (isLocalIdeleAtFinitePlace_localIdele v _) e).trans
      (h'.2.1 v _ (ptV k v).max (ptV k v).ov _ _ g (isLocalIdeleAtFinitePlace_localIdele v _) e).symm
theorem globRec (H : Hy) : GlobRec := fun k _ => by
  have e : globalArtinMap₂ k = pG H.1 k := globalReciprocity_unique (Classical.epsilon_spec ⟨_, isGlobalReciprocity_globalReciprocity H⟩) (isGlobalReciprocity_globalReciprocity H)
  rw [e]
  refine ⟨⟨_, isGlobalReciprocity_globalReciprocity H, fun _ h => globalReciprocity_unique h (isGlobalReciprocity_globalReciprocity H)⟩, fun u => globalReciprocity_eq_one_of_universalNorm _ fun L _ =>
    Subgroup.mem_sup_right ⟨u, rfl⟩, fun L hL => ⟨fun a g h => ?_, fun g => ?_⟩⟩
  · rw [← (H.ng k L hL.2.1 (galois_of_abelian hL)).2]; exact ((globalReciprocity_eq_iff_representsArtinSymbol _).1 h L hL).ker H.1 hL
  · obtain ⟨A, _, _, χ, ω, -, s, c, w, -⟩ := exists_artinMap_of_abelian H.1 hL
    obtain ⟨a, ea⟩ := s (χ g)
    obtain ⟨t, ht⟩ := exists_representsArtinSymbol H.1 a
    exact ⟨a, t, (globalReciprocity_eq_iff_representsArtinSymbol _).2 ht, (ht L hL).uniq H.1 hL ((artinRelation_iff_character_eq H.1 hL c w).2 ea)⟩
end ClassFieldsTheory.S
end
end
section
open scoped NumberField Classical Pointwise
open NumberField IsDedekindDomain WeilDeligneTheory WeilDeligneTheory.F CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace ClassFieldsTheory.I
variable {k L : Fld}
abbrev alg (h : k ≤ L) : Algebra k L := (IntermediateField.inclusion h).toRingHom.toAlgebra
lemma ab_over (h : AbG k L) : GalOver k L := ⟨h.1, fun g hg n hn => by
  simpa using mul_mem (h.2.2 g hg n (Gal_anti h.1 hn)) hn⟩
lemma map_mem (h : GalOver k L) (g : Gal k) (x : L) : (g : G) x ∈ L := mem_of_fixed fun n hn => by
  have := mem_Gal.1 (h.2 _ (inv_mem g.2) n hn) x x.2
  simpa [AlgEquiv.symm_apply_eq] using this
variable [NumberField k] [NumberField L]
lemma gal_res (h : GalOver k L) : letI := alg h.1; IsGalois k L ∧ ∃ r : Gal k →* (L ≃ₐ[k] L),
    Function.Surjective r ∧ (∀ g x, (r g x : Qb) = (g : G) x) ∧ ∀ g, r g = 1 ↔ (g : G) ∈ Gal L := by
  let _ := alg h.1
  let f : Gal k → L →ₐ[k] L := fun g =>
    { toRingHom := ((g : G).toRingEquiv.toRingHom.comp (algebraMap L Qb)).codRestrict L (map_mem h g)
      commutes' := fun a => Subtype.ext (mem_Gal.1 g.2 _ a.2) }
  have : FiniteDimensional k L := Module.Finite.of_restrictScalars_finite ℚ k L
  let r : Gal k →* (L ≃ₐ[k] L) := MonoidHom.mk' (fun g => AlgEquiv.ofBijective (f g) (f g).bijective)
    fun _ _ => AlgEquiv.ext fun _ => rfl
  have rk : ∀ g, r g = 1 ↔ (g : G) ∈ Gal L := fun g => ⟨fun e => mem_Gal.2 fun x hx =>
    congrArg Subtype.val (AlgEquiv.congr_fun e ⟨x, hx⟩), fun e => AlgEquiv.ext fun x => Subtype.ext (mem_Gal.1 e x x.2)⟩
  have h1 : Nat.card r.range = Module.finrank k L := by
    rw [← Subgroup.index_ker, ← index_Gal h.1, show r.ker = (Gal L).subgroupOf (Gal k) from Subgroup.ext rk]; rfl
  have h2 := r.range.card_le_card_group
  have h3 : Nat.card (L ≃ₐ[k] L) ≤ Module.finrank k L := by
    rw [Nat.card_eq_fintype_card]; exact AlgEquiv.card_le
  exact ⟨IsGalois.of_card_aut_eq_finrank _ _ (by omega), r,
    MonoidHom.range_eq_top.1 (Subgroup.eq_top_of_card_eq _ (by omega)), fun _ _ => rfl, rk⟩
lemma gal_gen (h : GalOver k L) (c : IsCyclicQuotient₂ (Gal k) (Gal L)) :
    letI := alg h.1; ∃ g : L ≃ₐ[k] L, ∀ x, x ∈ Subgroup.zpowers g := by
  let _ := alg h.1
  obtain ⟨-, r, rs, -, rk⟩ := gal_res h
  obtain ⟨σ, hσ, c⟩ := c
  refine ⟨r ⟨σ, hσ⟩, fun x => ?_⟩
  obtain ⟨g, rfl⟩ := rs x
  obtain ⟨n, hn⟩ := c g g.2
  have := (rk (((⟨σ, hσ⟩ : Gal k) ^ n)⁻¹ * g)).2 (by simpa using hn)
  rw [map_mul, map_inv, map_zpow, inv_mul_eq_one] at this
  exact ⟨n, this⟩
omit [NumberField k] [NumberField L] in
lemma loc_ab {x y : Pt} (l : x.IsLocalExtension y) (h : AbG x.k y.k) : x.Ab y := ⟨l, fun a ha b hb => by
  rw [ab_D l]
  exact Subgroup.mem_inf.2 ⟨mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb), h.2.2 a ha.2 b hb.2⟩⟩
omit [NumberField k] [NumberField L] in
lemma loc_cyc {x y : Pt} (l : x.IsLocalExtension y) (h : GalOver x.k y.k) (c : IsCyclicQuotient₂ (Gal x.k) (Gal y.k)) : IsCyclicQuotient₂ x.D y.D := by
  let _ := alg h.1
  obtain ⟨-, r, -, -, rk⟩ := gal_res h
  have : IsCyclic (y.k ≃ₐ[x.k] y.k) := ⟨gal_gen h c⟩
  let χ := r.comp (Subgroup.inclusion (loc_le : x.D ≤ _))
  obtain ⟨⟨_, σ, rfl⟩, hσ⟩ := IsCyclic.exists_generator (α := χ.range)
  refine ⟨σ, σ.2, fun g hg => ?_⟩
  obtain ⟨n, hn⟩ := hσ ⟨_, ⟨g, hg⟩, rfl⟩
  refine ⟨n, ?_⟩
  rw [ab_D l]
  refine Subgroup.mem_inf.2 ⟨mul_mem (inv_mem (zpow_mem σ.2 n)) hg, ?_⟩
  have : χ ((σ ^ n)⁻¹ * ⟨g, hg⟩) = 1 := by
    rw [map_mul, map_inv, map_zpow, inv_mul_eq_one]
    exact congrArg Subtype.val hn
  have := (rk _).1 this
  rwa [Subgroup.coe_inclusion, Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_zpow] at this
variable (L) in
def yV (v : Pl k) : Pt := ptP L inferInstance (ptV k v).P (ptV k v).max
variable (L) in
def LocalNormGroupAt (v : Pl k) : Subgroup (FinitePlaceCompletion v)ˣ := NmS (ptV k v) (yV L v)
omit [NumberField L] in
lemma localNorms_eq_localNormGroupAt (h : GalOver k L) [NumberField L] (v : Pl k) {P hP ho} {y : Pt}
    (l : Pt.IsLocalExtension ⟨k, inferInstance, v, P, hP, ho⟩ y) (e : y.k = L) :
    Pt.LocalNormGroup ⟨k, inferInstance, v, P, hP, ho⟩ y = (LocalNormGroupAt L v : Set (FinitePlaceCompletion v)ˣ) := by
  have l0 : (ptV k v).IsLocalExtension (yV L v) := ⟨h.1, rfl⟩
  have := (ptV k v).max
  obtain ⟨s, hs, rfl⟩ := trans_primes k (ptV k v).P P ((ptV k v).ov.trans ho.symm)
  obtain ⟨y1, l1, h1, h2⟩ := pull_pt (x := ptV k v) hs l
  have : y1.D = (yV L v).D := Subgroup.ext fun g => by
    have := h1 (s * g * s⁻¹)
    rw [show s⁻¹ * (s * g * s⁻¹) * s = g by group, ab_D l, e] at this
    rw [← this, ab_D l0, Subgroup.mem_inf, Subgroup.mem_inf]
    exact and_congr ((mem_D_smul (x := ptV k v) (hP' := hP) (ho' := ho) hs).trans
      (by rw [show s⁻¹ * (s * g * s⁻¹) * s = g by group])) ⟨fun a => show g ∈ Gal L by simpa [mul_assoc] using h.2 _ (inv_mem hs) _ a, h.2 _ hs _⟩
  exact h2.symm.trans ((Loc.localNorms_mono l0 l1 this.le).antisymm (Loc.localNorms_mono l1 l0 this.ge) |>.trans
    (Loc.coe_localNormSubgroup₂ l0).symm)
lemma localNormGroupAt_card_of_cyclic (h : AbG k L) (c : IsCyclicQuotient₂ (Gal k) (Gal L)) (v : Pl k) : letI := alg h.1;
    (LocalNormGroupAt L v).index * (PlacesOverHom (algebraMap k L) v).card = Module.finrank k L := by
  let _ := alg h.1
  rw [← finrank_sum (c := algebraMap k L) v, mul_comm, ← smul_eq_mul, ← Fintype.card_coe, ← Finset.card_univ,
    ← Finset.sum_const]
  refine Finset.sum_congr rfl fun w _ => ?_
  have ho : (ptV L w.1).P.under (𝓞 k) = v.asIdeal := by
    rw [← mem_placesOverHom.1 w.2, show w.1.asIdeal = _ from (ptV L w.1).ov.symm]; ext; rfl
  let x : Pt := ⟨k, inferInstance, v, _, (ptV L w.1).max, ho⟩
  have l : x.IsLocalExtension (ptV L w.1) := ⟨h.1, rfl⟩
  rw [show LocalNormGroupAt L v = NmS x (ptV L w.1) from SetLike.ext' ((localNorms_eq_localNormGroupAt (ab_over h) v l rfl).symm.trans
    (Loc.coe_localNormSubgroup₂ l).symm)]
  exact (locCyc ClassFieldsTheory.herbrandQuotientProperties_holds _ _ (loc_ab l h) (loc_cyc l (ab_over h) c)).trans
    (locDeg l ((isExt_iff (x := x) (y := ptV L w.1) h.1).2 (isContinuousExtension_placesOverHom w))).symm
lemma unr_iff (h : GalOver k L) {v : InfinitePlace k} (hv : v.IsReal) : letI := alg h.1;
    v.IsUnramifiedIn L ↔ ∀ c, IsConjAt k v c → c ∈ Gal L := by
  let _ := alg h.1
  obtain ⟨-, r, -, re, rk⟩ := gal_res h
  constructor
  · rintro u c ⟨φ, rfl, hc⟩
    have ck : c ∈ Gal k := mem_Gal.2 fun x hx => φ.injective ((hc x).trans
      (RingHom.congr_fun (InfinitePlace.isReal_mk_iff.1 hv) ⟨x, hx⟩))
    have : ComplexEmbedding.IsConj (φ.comp (algebraMap L Qb)) (r ⟨c, ck⟩) := RingHom.ext fun x =>
      (hc x).symm.trans (congrArg φ (re ⟨c, ck⟩ x).symm)
    exact (rk _).1 (this.isUnramified_mk_iff.1 (u _ rfl))
  · rintro u w rfl
    let φ := ComplexEmbedding.lift Qb w.embedding
    obtain ⟨c, hc⟩ := exists_conj φ
    have e : ∀ x : L, φ x = w.embedding x := ComplexEmbedding.lift_algebraMap_apply Qb w.embedding
    have := u c ⟨φ, by
      refine Eq.trans ?_ (congrArg (·.comap (algebraMap k L)) w.mk_embedding); rw [InfinitePlace.comap_mk]; congr 1; ext x; exact e (algebraMap k L x), hc⟩
    refine InfinitePlace.IsReal.isUnramified _ (InfinitePlace.isReal_iff.2 (RingHom.ext fun x => ?_))
    rw [← e, ComplexEmbedding.conjugate_coe_eq, ← e, ← hc, mem_Gal.1 this x x.2]
def RealPlaceNormGroup (h : k ≤ L) (v : {w : InfinitePlace k // w.IsReal}) : Subgroup ℝˣ :=
  letI := alg h; if v.1.IsUnramifiedIn L then ⊤ else Units.posSubgroup ℝ
lemma realPlaceNormGroup_prod (h : k ≤ L) : letI := alg h; ∏ v, (RealPlaceNormGroup h v).index = ∏ v : InfinitePlace k, eI L v := by
  let _ := alg h
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ InfinitePlace.IsReal, Finset.prod_eq_one (s := Finset.filter (¬ InfinitePlace.IsReal ·) _),
    mul_one, Finset.prod_subtype (p := InfinitePlace.IsReal) (F := inferInstance) _ (by simp)]
  · refine Finset.prod_congr rfl fun v _ => ?_
    unfold RealPlaceNormGroup eI
    split_ifs
    · exact Subgroup.index_top
    · exact Units.index_posSubgroup ℝ
  · intro v hv
    refine if_pos fun w e => InfinitePlace.isUnramified_iff.2 (.inr ?_)
    rw [e]; exact InfinitePlace.not_isReal_iff_isComplex.1 (Finset.mem_filter.1 hv).2
lemma mem_normIdeles_iff_localNormGroupAt (h : GalOver k L) (a : IdeleGroup₄ k) :
    a ∈ NmI k L ↔ (∀ v, evI v a ∈ LocalNormGroupAt L v) ∧ ∀ v, a.1.1 v ∈ RealPlaceNormGroup h.1 v := by
  refine and_congr (forall_congr' fun v => ⟨fun H => ?_, fun H P hP ho y l e => ?_⟩) (forall_congr' fun v => ?_)
  · exact (Set.ext_iff.1 (localNorms_eq_localNormGroupAt h v (hP := (ptV k v).max) (ho := (ptV k v).ov) (y := yV L v) ⟨h.1, rfl⟩ rfl) _).1
      (H _ (ptV k v).max (ptV k v).ov (yV L v) ⟨h.1, rfl⟩ rfl)
  · exact (Set.ext_iff.1 (localNorms_eq_localNormGroupAt h v l e) _).2 H
  · unfold RealPlaceNormGroup
    split_ifs with u
    · exact iff_of_true (fun c a b => (b ((unr_iff h v.2).1 u c a)).elim) trivial
    · rw [unr_iff h v.2] at u
      push Not at u
      obtain ⟨c, a, b⟩ := u
      exact ⟨fun H => H c a b, fun H _ _ _ => H⟩
lemma unit_ae (h : GalOver k L) : ∃ S : Set (Pl k), S.Finite ∧ ∀ v ∉ S, CompletionUnits v ≤ LocalNormGroupAt L v := by
  obtain ⟨n, n0, hn⟩ := ram_finite L
  refine ⟨_, Ideal.finite_factors (I := Ideal.span {(n : 𝓞 k)}) (by simpa using n0), fun v hv u hu => ?_⟩
  have l0 : (ptV k v).IsLocalExtension (yV L v) := ⟨h.1, rfl⟩
  refine Subgroup.subset_closure (locUnr ClassFieldsTheory.herbrandQuotientProperties_holds _ _ l0 (fun g hg => ?_) u hu)
  rw [ab_D l0]
  refine ⟨⟨Ine_le_Dec _ hg.1, hg.2⟩, hn _ (fun e => hv ?_) hg.1⟩
  rw [Set.mem_setOf_eq, Ideal.dvd_span_singleton, show v.asIdeal = _ from (ptV k v).ov.symm]
  exact Ideal.mem_comap.2 ((map_natCast (algebraMap (𝓞 k) Zb) n).symm ▸ e)
end ClassFieldsTheory.I
end
end
section
open scoped NumberField Classical Pointwise
open NumberField IsDedekindDomain WeilDeligneTheory WeilDeligneTheory.F CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace ClassFieldsTheory.I
lemma mem_of {A : Type} [CommGroup A] {U : Subgroup A} {x y : A} (h : x * y⁻¹ ∈ U) (h' : x ∈ U) : y ∈ U := by
  simpa using mul_mem (inv_mem h) h'
lemma mem_of' {A : Type} [CommGroup A] {U : Subgroup A} {x y z t : A} (h : x⁻¹ * y ∈ U) (h' : z ∈ U)
    (h'' : x * t⁻¹ ∈ U) : y * z * t⁻¹ ∈ U := by
  have := mul_mem (mul_mem h h') h''
  rwa [mul_assoc x⁻¹, mul_mul_mul_comm, inv_mul_cancel, one_mul] at this
lemma abs_idx {A B : Type} [CommGroup A] [CommGroup B] (p : B →* A) (N U : Subgroup A) (V W : Subgroup B)
    (hV : ∀ a, a ∈ V ↔ p a ∈ U) (hU : ∀ a, ∃ u, (p u)⁻¹ * a ∈ U) (hN : ∀ b ∈ N, ∃ β, p β ∈ N ∧ b * (p β)⁻¹ ∈ U)
    (l : W ≤ N.comap p ⊓ V) {n : ℕ} (gl : W.relIndex V * n = N.relIndex U) (z : N.relIndex U ≠ 0) :
    W.relIndex (N.comap p ⊓ V) ≠ 0 ∧ (N ⊔ p.range).index = n * W.relIndex (N.comap p ⊓ V) := by
  have i2 : (N ⊔ p.range).index = (N ⊔ p.range).relIndex U := by
    rw [← Subgroup.relIndex_sup_right, show U ⊔ (N ⊔ p.range) = ⊤ from eq_top_iff.2 fun a _ => ?_,
      Subgroup.relIndex_top_right]
    obtain ⟨u, hu⟩ := hU a
    simpa using mul_mem (Subgroup.mem_sup_right (Subgroup.mem_sup_right ⟨u, rfl⟩ : _ ∈ N ⊔ p.range) :
      _ ∈ U ⊔ (N ⊔ p.range)) (Subgroup.mem_sup_left hu)
  have l' : V.map p ≤ U := by rintro _ ⟨a, ha, rfl⟩; exact (hV a).1 ha
  have i3 : (N ⊔ p.range) ⊓ U = V.map p ⊔ N ⊓ U := by
    refine le_antisymm (fun a ha => ?_) (sup_le (le_inf ((V.map_le_range p).trans le_sup_right) l')
      (inf_le_inf_right _ le_sup_left))
    obtain ⟨b, hb, _, ⟨u, rfl⟩, rfl⟩ := Subgroup.mem_sup.1 ha.1
    obtain ⟨β, b1, b2⟩ := hN b hb
    refine Subgroup.mem_sup.2 ⟨_, ⟨u * β, (hV _).2 ?_, rfl⟩, _, Subgroup.mem_inf.2 ⟨mul_mem hb (inv_mem b1), b2⟩, ?_⟩
    · simpa [mul_comm, mul_left_comm, mul_assoc] using U.mul_mem ha.2 (U.inv_mem b2)
    · simp [mul_comm, mul_left_comm]
  have i4 : N.relIndex U = (N.comap p).relIndex V * (N ⊔ p.range).index := by
    rw [i2, ← Subgroup.inf_relIndex_right N, ← Subgroup.inf_relIndex_right (N ⊔ p.range),
      ← Subgroup.relIndex_mul_relIndex (N ⊓ U) ((N ⊔ p.range) ⊓ U) U (inf_le_inf_right _ le_sup_left) inf_le_right,
      Subgroup.relIndex_comap]
    congr 1
    rw [i3, Subgroup.relIndex_sup_right, ← Subgroup.inf_relIndex_right, inf_assoc, inf_eq_right.2 l',
      Subgroup.inf_relIndex_right]
  have i5 := Subgroup.relIndex_mul_relIndex _ _ V l inf_le_right
  rw [Subgroup.inf_relIndex_right] at i5
  rw [← i5] at gl
  refine ⟨fun e => z (by rw [← gl, e, zero_mul, zero_mul]), ?_⟩
  rw [i4] at gl z
  apply mul_left_cancel₀ (left_ne_zero_of_mul z)
  rw [← gl]; ring
section
variable {K : Type} [Field K] [NumberField K] {T : Set (Pl K)}
lemma mem_US' {a : IdeleGroup₄ K} : a ∈ IdelesUnitOutside₂ T ↔ ∀ v ∉ T, od (evI v a) = 0 := by
  simp only [mem_idelesUnitOutside₂, ← mem_completionUnits_iff_ord, mem_completionUnits_iff_valued]
lemma Big.exists_principal_inv_mul_mem_sIdeles (h : Big T) (a : IdeleGroup₄ K) : ∃ u, (principalIdele₄ K u)⁻¹ * a ∈ IdelesUnitOutside₂ T := by
  obtain ⟨u, hu⟩ := h.div (fun v => od (evI v a))
    ((FiniteAdeleRing.isUnit_iff.1 a.2.isUnit).2.mono fun v hv => mem_completionUnits_iff_valued.2 hv)
  refine ⟨u, mem_US'.2 fun v hv => ?_⟩
  rw [map_mul, map_inv, completion_ord_mul, ← zpow_neg_one, completion_ord_zpow, ← hu v hv, og]; ring
lemma mem_sIdeles_of_finitePart_eq_one {a : IdeleGroup₄ K} (h : a.2 = 1) : a ∈ IdelesUnitOutside₂ T := mem_idelesUnitOutside₂.2 fun v _ => by rw [coe_ideleComponent₃, h]; exact map_one _
lemma localIdele_mem_sIdeles {v : Pl K} {b} (h : v ∉ T → b ∈ CompletionUnits v) : atI v b ∈ IdelesUnitOutside₂ T := mem_idelesUnitOutside₂.2 fun w hw => by
  by_cases e : w = v
  · subst e; rw [(isLocalIdeleAtFinitePlace_localIdele w b).self]; exact mem_completionUnits_iff_valued.1 (h hw)
  · rw [(isLocalIdeleAtFinitePlace_localIdele v b).ne e]; exact map_one _
def jS (S : Finset (Pl K)) : IdeleGroup₄ K →* (∀ v : S, (FinitePlaceCompletion v.1)ˣ) × ({w : InfinitePlace K // w.IsReal} → ℝˣ) :=
  (MonoidHom.pi fun v : S => evI v.1).prod ((MonoidHom.fst _ _).comp (MonoidHom.fst _ _))
lemma map_sIdeles_eq_top (S : Finset (Pl K)) : (IdelesUnitOutside₂ (S : Set (Pl K))).map (jS S) = ⊤ := by
  refine eq_top_iff.2 fun ⟨b, r⟩ _ => ⟨((r, 1), 1) * ∏ v : S, atI v.1 (b v),
    mul_mem (mem_sIdeles_of_finitePart_eq_one rfl) (prod_mem fun v _ => localIdele_mem_sIdeles fun h => (h v.2).elim), Prod.ext (funext fun w => ?_) ?_⟩
  · change evI w.1 _ = b w
    rw [map_mul, show evI w.1 (((r, 1), 1) : IdeleGroup₄ K) = 1 from Units.ext rfl, one_mul, map_prod,
      Finset.prod_eq_single w (fun v _ h => (isLocalIdeleAtFinitePlace_localIdele _ _).ne fun e => h (Subtype.ext e.symm)) (by simp),
      (isLocalIdeleAtFinitePlace_localIdele _ _).self]
  · change r * (∏ v : S, atI v.1 (b v)).1.1 = r
    rw [Prod.fst_prod, Finset.prod_eq_one fun v _ => (isLocalIdeleAtFinitePlace_localIdele _ _).1]; simp
lemma idx_pi {I : Type} [Fintype I] {A : I → Type} [∀ i, CommGroup (A i)] (H : ∀ i, Subgroup (A i)) :
    (Subgroup.pi Set.univ H).index = ∏ i, (H i).index := by
  simp_rw [Subgroup.index, ← Nat.card_pi]
  refine Nat.card_congr ((Quotient.congrRight (fun x y ↦ ?_)).trans (Setoid.piQuotientEquiv _).symm)
  rw [QuotientGroup.leftRel_pi]
lemma relIndex_sIdeles_eq_prod_index (S : Finset (Pl K)) (A : ∀ v : Pl K, Subgroup (FinitePlaceCompletion v)ˣ) (R : {w : InfinitePlace K // w.IsReal} → Subgroup ℝˣ) :
    (((Subgroup.pi Set.univ fun v : S => A v.1).prod (Subgroup.pi Set.univ R)).comap (jS S)).relIndex (IdelesUnitOutside₂ S) =
      (∏ v, (R v).index) * ∏ v ∈ S, (A v).index := by
  rw [Subgroup.relIndex_comap, map_sIdeles_eq_top, Subgroup.relIndex_top_right, Subgroup.index_prod, mul_comm,
    ← Finset.prod_coe_sort S fun v => (A v).index, idx_pi R]
  exact congrArg _ (idx_pi (A := fun v : S => (FinitePlaceCompletion v.1)ˣ) fun v => A v.1)
end
variable {k L : Fld} [NumberField k] [NumberField L]
lemma ideleNorm_sIdeles {h : k ≤ L} {n} (hn : T.IsIdeleNorm h n) (S : Set (Pl k)) {a} :
    letI := alg h; a ∈ IdelesUnitOutside₂ (bl k ⁻¹' S) → n a ∈ IdelesUnitOutside₂ S := by
  let _ := alg h
  intro ha
  refine (openSub L ((IdelesUnitOutside₂ S).comap n) ((isOpen_idelesUnitOutside S).preimage hn.1)).2.2.2 a (fun w => ?_) fun w => ?_
  · let w' : PlacesOverHom (algebraMap k L) (bl k w) := ⟨w, mem_Tv'.2 rfl⟩
    let _ := (exT w').toAlgebra
    rw [Subgroup.mem_comap, hn.2.2.1 (bl k w) w w'.2 (evI w a) (Units.map (Algebra.norm (FinitePlaceCompletion (bl k w))) (evI w a))
      (localNorm_eq₂ (x := ptV k (bl k w)) (y := ptV L w) h (isContinuousExtension_placesOverHom w') _).symm]
    exact localIdele_mem_sIdeles fun e => mem_completionUnits_iff_valued.2 ((isContinuousExtension_placesOverHom w').completion_norm_unit (mem_idelesUnitOutside₂.1 ha w e))
  · rw [Subgroup.mem_comap, hn.2.2.2.1]; exact mem_sIdeles_of_finitePart_eq_one rfl
theorem master (h : AbG k L) (c : IsCyclicQuotient₂ (Gal k) (Gal L)) (S₀ : Set (Pl k)) (h0 : S₀.Finite) : letI := alg h.1
    ∃ S : Set (Pl k), S₀ ⊆ S ∧ ∃ m, m ≠ 0 ∧ (IdeleNormGroup k L).index = (Gal L).relIndex (Gal k) * m ∧
      (m = 1 → ∀ a ∈ S.unit k, principalIdele₄ k a ∈ NmI k L → a ∈ SUnitNorms₂ L S) := by
  let _ := alg h.1
  have hG := ab_over h
  have := (gal_res hG).1
  obtain ⟨g, hg⟩ := gal_gen hG c
  obtain ⟨S1, f1, b1⟩ := exists_big k
  obtain ⟨S2, f2, b2⟩ := exists_big L
  obtain ⟨S3, f3, b3⟩ := unr_ae k L
  obtain ⟨S4, f4, b4⟩ := unit_ae hG
  obtain ⟨S, hS⟩ := ((((h0.union f1).union (f2.image (bl k))).union f3).union f4).exists_finset_coe
  have B1 : Big (S : Set (Pl k)) := b1.mono fun v hv => hS ▸ by simp [hv]
  have B2 : Big (bl k ⁻¹' S : Set (Pl L)) := b2.mono fun v hv =>
    show bl k v ∈ (S : Set (Pl k)) from hS ▸ .inl (.inl (.inr ⟨v, hv, rfl⟩))
  have gl := glob hg ClassFieldsTheory.herbrandQuotientProperties_holds S B1 (fun w hw => b3 w fun e => hw (show _ ∈ (S : Set (Pl k)) from hS ▸ by simp [e]))
    (fun v => (LocalNormGroupAt L v).index) fun v _ => localNormGroupAt_card_of_cyclic h c v
  have B4 : ∀ v ∉ S, CompletionUnits v ≤ LocalNormGroupAt L v := fun v hv => b4 v fun e => hv (show _ ∈ (S : Set (Pl k)) from hS ▸ by simp [e])
  obtain ⟨n, hn⟩ := existsIdeleNorm_holds k L h.1
  let N := n.range ⊔ C0 k
  have hN : ∀ a, a ∈ NmI k L ↔ a ∈ N := hn.2.2.2.2.2 hG
  have hNG : IdeleNormGroup k L = N ⊔ (principalIdele₄ k).range := by
    rw [IdeleNormGroup, show NmI k L = (N : Set _) from Set.ext hN, Subgroup.closure_eq]
  let U := IdelesUnitOutside₂ (S : Set (Pl k))
  let V := (S : Set (Pl k)).unit k
  have hV : ∀ a, a ∈ V ↔ principalIdele₄ k a ∈ U := fun a => mem_unit.trans mem_US'.symm
  have C0U : C0 k ≤ U := fun a ha => mem_sIdeles_of_finitePart_eq_one ha.1
  have np : ∀ β : Lˣ, n (principalIdele₄ L β) * (principalIdele₄ k (Units.map (Algebra.norm k : L →* k) β))⁻¹ ∈ C0 k :=
    fun β => hn.2.1 β _ rfl
  have np' : ∀ β : Lˣ, principalIdele₄ k (Units.map (Algebra.norm k : L →* k) β) ∈ N := fun β =>
    mem_of (Subgroup.mem_sup_right (np β)) (Subgroup.mem_sup_left ⟨principalIdele₄ L β, rfl⟩)
  have i1 : N.relIndex U = (∏ v : InfinitePlace k, eI L v) * ∏ v ∈ S, (LocalNormGroupAt L v).index := by
    have : N ⊓ U = (((Subgroup.pi Set.univ fun v : S => LocalNormGroupAt L v.1).prod (Subgroup.pi Set.univ (RealPlaceNormGroup h.1))).comap
        (jS S)) ⊓ U := Subgroup.ext fun a => and_congr_left fun ha => by
      refine ((hN a).symm.trans (mem_normIdeles_iff_localNormGroupAt hG a)).trans
        (and_congr ⟨fun H v _ => H v, fun H v => ?_⟩ ⟨fun H v _ => H v, fun H v => H v trivial⟩)
      by_cases e : v ∈ S
      · exact H ⟨v, e⟩ trivial
      · exact B4 v e (mem_US'.1 ha v e)
    rw [← Subgroup.inf_relIndex_right, this, Subgroup.inf_relIndex_right, relIndex_sIdeles_eq_prod_index, realPlaceNormGroup_prod]
  have l : SUnitNorms₂ L S ≤ N.comap (principalIdele₄ k) ⊓ V := by
    rintro _ ⟨β, hβ, rfl⟩
    refine ⟨np' β, (hV _).2 ?_⟩
    exact mem_of (C0U (np β)) (ideleNorm_sIdeles hn _ (mem_US'.2 (mem_unit.1 hβ)))
  have n0 : Module.finrank k L ≠ 0 := Module.finrank_pos.ne'
  have z : N.relIndex U ≠ 0 := by
    rw [i1]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun v _ z => n0 (by rw [← infiniteLocalDegree_mul_card_eq_finrank v, z, zero_mul]))
      (Finset.prod_ne_zero_iff.2 fun v _ z => n0 (by rw [← localNormGroupAt_card_of_cyclic h c v, z, zero_mul]))
  obtain ⟨r1, r2⟩ := abs_idx (principalIdele₄ k) N U V _ hV B1.exists_principal_inv_mul_mem_sIdeles (fun b hb => by
    obtain ⟨_, ⟨B, rfl⟩, z, hz, rfl⟩ := Subgroup.mem_sup.1 hb
    obtain ⟨β, hβ⟩ := B2.exists_principal_inv_mul_mem_sIdeles B
    refine ⟨_, np' β, ?_⟩
    exact mem_of' (map_inv n _ ▸ map_mul n _ _ ▸ ideleNorm_sIdeles hn _ hβ) (C0U hz) (C0U (np β))) l (gl.trans i1.symm) z
  refine ⟨S, fun v hv => hS ▸ by simp [hv], _, r1, by rw [hNG, r2, index_Gal h.1],
    fun e a ha hb => Subgroup.relIndex_eq_one.1 e (Subgroup.mem_inf.2 ⟨(hN _).1 hb, ha⟩)⟩
end ClassFieldsTheory.I
namespace ClassFieldsTheory
open I
theorem firstInequality_holds : T.FirstInequality := fun k L _ h c => by
  have : NumberField L := { to_finiteDimensional := h.2.1 }
  obtain ⟨S, -, m, m0, e, -⟩ := master h c ∅ Set.finite_empty
  rw [e]; exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero m0)
theorem hasseF : T.HasseF := fun k L _ _ _ h c i a ha => by
  obtain ⟨S, hS, m, m0, e, H⟩ := master h c _ (Filter.eventually_cofinite.1 (orderAtPlace_eventually_eq_zero a))
  have n0 : (Gal L).relIndex (Gal k) ≠ 0 := by
    let _ := alg h.1
    have : FiniteDimensional k L := Module.Finite.of_restrictScalars_finite ℚ k L
    rw [index_Gal h.1]; exact Module.finrank_pos.ne'
  have : m = 1 := by
    rw [e] at i
    have := Nat.le_of_mul_le_mul_left (i.trans (mul_one _).ge) (Nat.pos_of_ne_zero n0)
    omega
  obtain ⟨b, -, rfl⟩ := H this a (mem_unit.2 fun v hv => not_not.1 (mt (@hS v) hv)) ha
  exact ⟨b, rfl⟩
end ClassFieldsTheory
end
end
