import Gln.GaussianModel.ArthurParameters.Spectrum.HeckeDoubleCosetSum
import Gln.GaussianModel.ArthurParameters.ChevalleyGroup.Product

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters.Spectrum
open NumberField IsDedekindDomain MeasureTheory Chevalley Filter Topology
open scoped AdeleRing ENNReal

section
variable {A B D : Type} [Group A] [Group B] [Group D] {I : Subgroup A} {J : Subgroup B} {K : Subgroup D} (e : A × B ≃* D)
  (mem : ∀ x, e x ∈ K ↔ x.1 ∈ I ∧ x.2 ∈ J)
include mem

theorem exists_cosets : ∃ ε : (A ⧸ I) × (B ⧸ J) ≃ D ⧸ K, ∀ a b, ε (QuotientGroup.mk a, QuotientGroup.mk b) = ↑(e (a, b)) :=
  ⟨(QuotientGroup.prodEquiv I J).symm.trans (Quotient.congr e.toEquiv fun x y => by
    rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply, Subgroup.mem_prod, ← mem]; simp), fun _ _ => rfl⟩

theorem cosetSum_prod {a : A} {b : B} (p : (MulAction.orbit I (a : A ⧸ I)).Finite) (q : (MulAction.orbit J (b : B ⧸ J)).Finite) {f f' F}
    (h : ∀ y, ∀ k ∈ I, f (y * k) = f y) (h' : ∀ y, ∀ k ∈ J, f' (y * k) = f' y) (mul : ∀ a b, F (e (a, b)) = f a * f' b) :
    cosetSum K (e (a, b)) F = cosetSum I a f * cosetSum J b f' := by
  obtain ⟨ε, mk⟩ := exists_cosets e mem
  have : MulAction.orbit K (e (a, b) : D ⧸ K) = ε '' ↑(p.toFinset ×ˢ q.toFinset) := by
    simp only [Finset.coe_product, Set.Finite.coe_toFinset]
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨⟨k, m⟩, rfl⟩
      obtain ⟨k, rfl⟩ := e.surjective k
      exact ⟨(↑(k.1 * a), ↑(k.2 * b)), ⟨⟨⟨_, ((mem k).1 m).1⟩, rfl⟩, ⟨_, ((mem k).1 m).2⟩, rfl⟩, (mk _ _).trans (congrArg _ (map_mul e k (a, b)))⟩
    · rintro _ ⟨⟨_, _⟩, ⟨⟨k, rfl⟩, l, rfl⟩, rfl⟩
      exact ⟨⟨_, (mem (k, l)).2 ⟨k.2, l.2⟩⟩, ((mk _ _).trans (congrArg _ (map_mul e (k.1, l.1) (a, b)))).symm⟩
  unfold cosetSum
  rw [this, finsum_mem_image ε.injective.injOn, finsum_mem_coe_finset, Finset.sum_product, finsum_mem_eq_finite_toFinset_sum _ p,
    finsum_mem_eq_finite_toFinset_sum _ q, Finset.sum_mul_sum]
  congr! 2 with x _ y _
  rw [← mul, ← apply_out (J := K) (f := F) (x := e _), ← mk, QuotientGroup.out_eq', QuotientGroup.out_eq']
  refine e.surjective.forall.2 fun k m => ?_
  rw [mem] at m
  rw [← map_mul, Prod.mul_def, mul, mul, h _ _ m.1, h' _ _ m.2]

end

theorem eLpNorm_tensor {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y) [SFinite ν] {f : X → ℂ} {g : Y → ℂ}
    (p : Measurable f) (q : Measurable g) : eLpNorm (fun z : X × Y => f z.1 * g z.2) 2 (μ.prod ν) = eLpNorm f 2 μ * eLpNorm g 2 ν := by
  refine (ENNReal.pow_right_strictMono two_ne_zero).injective ?_
  simp (disch := fun_prop) only [mul_pow, eLpNorm_sq, enorm_mul]
  exact lintegral_prod_mul (f := (‖f ·‖ₑ ^ 2)) (g := (‖g ·‖ₑ ^ 2)) (by fun_prop) (by fun_prop)

theorem eLpNorm_tensor_le {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y) [SFinite ν] {f d : X → ℂ}
    {f' d' : Y → ℂ} (p : Measurable f) (p' : Measurable f') (q : Measurable d) (q' : Measurable d') (a a' : ℂ) :
    eLpNorm (fun z : X × Y => d z.1 * d' z.2 + (a • f) z.1 * d' z.2 + d z.1 * (a' • f') z.2) 2 (μ.prod ν) ≤
      eLpNorm d 2 μ * eLpNorm d' 2 ν + ‖a‖ₑ * eLpNorm f 2 μ * eLpNorm d' 2 ν + eLpNorm d 2 μ * (‖a'‖ₑ * eLpNorm f' 2 ν) := by
  rw [← eLpNorm_const_smul, ← eLpNorm_const_smul, ← eLpNorm_tensor μ ν q q', ← eLpNorm_tensor μ ν (p.const_smul a) q',
    ← eLpNorm_tensor μ ν q (p'.const_smul a')]
  exact (eLpNorm_add_le one_le_two).trans (add_le_add (eLpNorm_add_le one_le_two) le_rfl)

variable {ι ι' n n' E : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [Fintype ι'] [DecidableEq ι'] [Fintype n'] [DecidableEq n']
  [Field E] [NumberField E] {C : Cartan ι} {C' : Cartan ι'} (G : Chevalley C n) (G' : Chevalley C' n') (v : HeightOneSpectrum (𝓞 E))

def pairs (R : Type) [CommRing R] : G.points R × G'.points R ≃* (G.times G').points R :=
  .ofBijective ((pair.comp ((Subgroup.subtype _).prodMap (Subgroup.subtype _))).codRestrict _ fun x => (pair_mem_points G G').2 ⟨x.1.2, x.2.2⟩)
    ⟨fun x y e => Subtype.val_injective.prodMap Subtype.val_injective (pair_injective congr($e.1)), fun x => by
      obtain ⟨y, m, e⟩ := (times_points G G').le x.2
      exact ⟨(⟨_, m.1⟩, ⟨_, m.2⟩), Subtype.ext e⟩⟩

theorem coe_pairs {R : Type} [CommRing R] (x) : (pairs G G' R x).1 = pair (x.1.1, x.2.1) := rfl

theorem place_pairs (x y) : (G.times G').place v (pairs G G' _ (x, y)) = pairs G G' _ (G.place v x, G'.place v y) := by
  refine Subtype.ext (Units.ext (Matrix.ext ?_))
  simp [coe_place, coe_pairs, Arithmetic.matrixAt_apply]

theorem pairs_mem_integral (x) : pairs G G' _ x ∈ (G.times G').integral v ↔ x.1 ∈ G.integral v ∧ x.2 ∈ G'.integral v := by
  simp [mem_integral_iff, coe_pairs]

variable (E) in
theorem exists_spaces : ∃ ε : G.Space E × G'.Space E ≃ (G.times G').Space E, MeasurableEmbedding ε ∧
    ∀ a b ω, pairs G G' 𝔸[E] (a, b) • ε ω = ε (a • ω.1, b • ω.2) := by
  obtain ⟨ε, mk⟩ := exists_cosets (I := G.rational E) (J := G'.rational E) (K := (G.times G').rational E) (pairs G G' _) fun x => by
    simp [mem_rational, coe_pairs, -RingHom.mem_range]
  have : Continuous ε := by
    rw [← (QuotientGroup.isOpenQuotientMap_mk.prodMap QuotientGroup.isOpenQuotientMap_mk).continuous_comp_iff]
    have : Continuous (pairs G G' 𝔸[E]) := continuous_induced_rng.2 (continuous_pair.comp (continuous_subtype_val.prodMap continuous_subtype_val))
    exact (QuotientGroup.continuous_mk.comp this).congr fun x => (mk _ _).symm
  refine ⟨ε, this.measurable.measurableEmbedding ε.injective, fun a b ⟨x, y⟩ => ?_⟩
  induction x using QuotientGroup.induction_on
  induction y using QuotientGroup.induction_on
  simp only [mk, MulAction.Quotient.smul_mk, smul_eq_mul, ← map_mul, Prod.mk_mul_mk]

variable {G G' v} {g : ι → ℂˣ} {g' : ι' → ℂˣ}

theorem exists_isPlaneWave_times {f f'} (h : G.IsPlaneWave v g f) (h' : G'.IsPlaneWave v g' f') :
    ∃ F, (G.times G').IsPlaneWave v (Sum.elim g g') F ∧ ∀ a b, F (pairs G G' _ (a, b)) = f a * f' b := by
  refine ⟨fun x => f ((pairs G G' _).symm x).1 * f' ((pairs G G' _).symm x).2, fun x u μ ϖ k m un val e => ?_, by simp⟩
  obtain ⟨x, rfl⟩ := (pairs G G' _).surjective x
  obtain ⟨k, rfl⟩ := (pairs G G' _).surjective k
  obtain ⟨⟨u, u'⟩, -, rfl⟩ := (times_points G G').le un.1
  rw [pairs_mem_integral] at m
  rw [isUnipotent_pair] at un
  simp only [coe_pairs, times_cochar, ← map_mul, pair_injective.eq_iff, Prod.mk_mul_mk, Prod.mk.injEq] at e
  simp [h _ _ _ _ _ m.1 un.1 val e.1, h' _ _ _ _ _ m.2 un.2 val e.2]

set_option maxHeartbeats 800000 in
theorem _root_.ArthurParameters.Chevalley.InSpectrum.times (h : G.InSpectrum v g) (h' : G'.InSpectrum v g') : (G.times G').InSpectrum v (Sum.elim g g') := by
  obtain ⟨m, f, _, _, wave, h⟩ := h
  obtain ⟨m', f', _, _, wave', h'⟩ := h'
  obtain ⟨F, w, mul⟩ := exists_isPlaneWave_times wave wave'
  obtain ⟨j, emb, equi⟩ := exists_spaces E G G'
  refine ⟨(m.prod m').map j, F, ⟨by simp [emb.map_apply]⟩, ⟨(pairs G G' _).surjective.forall.2 fun ⟨a, b⟩ s ms => ?_⟩, w, fun S ε pos => ?_⟩
  · rw [emb.map_apply, emb.map_apply, ← ((measurePreserving_smul a m).prod (measurePreserving_smul b m')).measure_preimage
      (emb.measurable ms).nullMeasurableSet]
    simp only [Set.preimage_preimage, equi]
    rfl
  obtain ⟨S, rfl⟩ := (pairs G G' _).toEquiv.finsetCongr.surjective S
  obtain ⟨δ, small, pos⟩ : ∃ δ : ℝ≥0∞, (∀ x ∈ S, δ * δ + ‖G.hecke v x.1 f‖ₑ * δ + δ * ‖G'.hecke v x.2 f'‖ₑ < ε) ∧ 0 < δ := by
    refine (Eventually.and (f := 𝓝[>] 0) (nhdsWithin_le_nhds (S.eventually_all.2 fun x _ => ?_)) self_mem_nhdsWithin).exists
    have t := tendsto_id (x := 𝓝 (0 : ℝ≥0∞))
    exact (((ENNReal.Tendsto.mul t (by simp) t (by simp)).add (ENNReal.Tendsto.const_mul t (.inr enorm_ne_top))).add
      (ENNReal.Tendsto.mul_const t (.inr enorm_ne_top))).eventually_lt_const (by simpa)
  classical
  obtain ⟨φ, mφ, one, fixed, near⟩ := h (S.image Prod.fst) δ pos
  obtain ⟨φ', mφ', one', fixed', near'⟩ := h' (S.image Prod.snd) δ pos
  obtain ⟨Φ, mΦ, e⟩ := emb.exists_measurable_extend (g := fun ω => φ ω.1 * φ' ω.2) ((mφ.comp measurable_fst).mul (mφ'.comp measurable_snd)) fun _ => ⟨0⟩
  have at' (ω) : Φ (j ω) = φ ω.1 * φ' ω.2 := congrFun e ω
  refine ⟨Φ, mΦ, by rw [emb.eLpNorm_map_measure, e, eLpNorm_tensor _ _ mφ mφ', one, one', mul_one],
    (pairs G G' _).surjective.forall.2 fun ⟨k, l⟩ m => j.surjective.forall.2 fun ω => ?_, Finset.forall_mem_map.2 fun ⟨x, y⟩ mem => ?_⟩
  · rw [pairs_mem_integral] at m
    rw [place_pairs, equi, at', at', fixed _ m.1, fixed' _ m.2]
  have sum := @cosetSum_prod _ _ _ _ _ _ _ _ _ _ (pairs_mem_integral G G' v) x y (finite_cosets _ (G.isCompact_integral v) (G.isOpen_integral v) _)
    (finite_cosets _ (G'.isCompact_integral v) (G'.isOpen_integral v) _)
  have le := eLpNorm_tensor_le m m' mφ mφ' (measurable_error G v f mφ x) (measurable_error G' v f' mφ' y) (G.hecke v x f) (G'.hecke v y f')
  rw [one, one', mul_one, mul_one] at le
  have p : eLpNorm (error G v f φ x) 2 m ≤ δ := (near x (Finset.mem_image_of_mem _ mem)).le
  have q : eLpNorm (error G' v f' φ' y) 2 m' ≤ δ := (near' y (Finset.mem_image_of_mem _ mem)).le
  rw [emb.eLpNorm_map_measure]
  refine (((congrArg (eLpNorm · 2 _) (funext fun ω => ?_)).trans_le le).trans (by dsimp only; gcongr)).trans_lt (small _ mem)
  change cosetSum ((G.times G').integral v) (pairs G G' _ (x, y)) (fun y => Φ ((G.times G').place v y⁻¹ • j ω)) -
    cosetSum ((G.times G').integral v) (pairs G G' _ (x, y)) F * Φ (j ω) = _
  rw [sum (isPlaneWave_mul_of_mem_integral wave) (isPlaneWave_mul_of_mem_integral wave') mul, at', sum (f := fun y => φ (G.place v y⁻¹ • ω.1)) (f' := fun y => φ' (G'.place v y⁻¹ • ω.2))]
  · simp only [error, hecke, cosetSum, Pi.smul_apply, smul_eq_mul]
    ring
  · exact fun y k m => by rw [mul_inv_rev, map_mul, mul_smul, fixed _ (inv_mem m)]
  · exact fun y k m => by rw [mul_inv_rev, map_mul, mul_smul, fixed' _ (inv_mem m)]
  · exact fun a b => by rw [← map_inv (pairs G G' _), Prod.inv_mk, place_pairs, equi, at']

end ArthurParameters.Spectrum
