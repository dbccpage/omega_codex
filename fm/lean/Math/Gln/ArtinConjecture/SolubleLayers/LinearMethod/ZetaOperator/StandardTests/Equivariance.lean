import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.StandardTests.GelfandTrick
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.Existence
noncomputable section
open Matrix Filter Topology NumberField IsDedekindDomain
namespace ArtinSoluble.L.Op.StandardTests
open ArtinGalois.Z (FiniteAdeles₈ FiniteAdelicGeneralLinear₂ cpt finitePlaceInclusion₂)
open Loc (ext0 nebentypusIndicator)
open AdelicRules Classical
variable {R : Type} [CommRing R]

section
variable {M : Type} [Monoid M] {U : Subgroup Mˣ} (ϰ : U →* Rˣ)

theorem ext0_nebentypusIndicator_val (u : U) : ext0 (nebentypusIndicator U ϰ) u.1.val = ((ϰ u)⁻¹).val := (Units.val_injective.extend_apply ..).trans (Subtype.val_injective.extend_apply ..)
theorem ext0_nebentypusIndicator_eq_zero {x : M} (h : ¬ ∃ u : U, u.1.val = x) : ext0 (nebentypusIndicator U ϰ) x = 0 := by
  obtain ⟨u, rfl⟩ | n := Classical.em (∃ u : Mˣ, u = x)
  · exact (Units.val_injective.extend_apply ..).trans (Function.extend_apply' _ _ _ fun ⟨v, e⟩ => h ⟨v, by rw [e]⟩)
  · exact Function.extend_apply' _ _ _ n

theorem extendZero_nebentypusIndicator_mul_mul (u v : U) (x : M) : ext0 (nebentypusIndicator U ϰ) (u.1.val * x * v.1.val) = ((ϰ u)⁻¹).val * ((ϰ v)⁻¹).val * ext0 (nebentypusIndicator U ϰ) x := by
  obtain ⟨x, rfl⟩ | n := Classical.em (∃ u : U, u.1.val = x)
  · exact (ext0_nebentypusIndicator_val ϰ (u * x * v)).trans (by simp [ext0_nebentypusIndicator_val]; ring)
  · rw [ext0_nebentypusIndicator_eq_zero ϰ n, ext0_nebentypusIndicator_eq_zero ϰ fun ⟨y, e⟩ => n ⟨u⁻¹ * y * v⁻¹, by simp [e, mul_assoc]⟩, mul_zero]

theorem isLocallyConstant_ext0_nebentypusIndicator [TopologicalSpace M] [ContinuousMul M] [T2Space M] (o : IsOpen (U : Set Mˣ)) (k : IsCompact (U : Set Mˣ)) (s : IsLocallyConstant ϰ)
    (f : M →* M) (c : Continuous f) (ff : ∀ x, f (f x) = f x) (t : Tendsto f (𝓝 1) ((𝓝 1).map Units.val)) : IsLocallyConstant fun x => ext0 (nebentypusIndicator U ϰ) (f x) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
  obtain ⟨u, e⟩ | n := Classical.em (∃ u : U, u.1.val = f x)
  · have l := (c.tendsto x).const_mul u.1⁻¹.val
    rw [← e, Units.inv_mul] at l
    filter_upwards [t.comp l (image_mem_map (o.isOpenMap_subtype_val.image_mem_nhds (s.eventually_eq 1)))]
    rintro y ⟨_, ⟨v, hv : ϰ v = ϰ 1, rfl⟩, h⟩
    have : (u * v).1.val = f y := by rw [Subgroup.coe_mul, Units.val_mul, h, e, ← ff x, Function.comp_apply, ← f.map_mul, ← e, Units.mul_inv_cancel_left, ff]
    rw [← this, ← e, ext0_nebentypusIndicator_val, ext0_nebentypusIndicator_val, ϰ.map_mul, hv, ϰ.map_one, mul_one]
  · filter_upwards [(k.image Units.continuous_val).isClosed.preimage c |>.compl_mem_nhds (x := x) fun ⟨u, m, e⟩ => n ⟨⟨u, m⟩, e⟩] with y h
    rw [ext0_nebentypusIndicator_eq_zero ϰ n, ext0_nebentypusIndicator_eq_zero ϰ fun ⟨u, e⟩ => h ⟨u, u.2, e⟩]

theorem tendsto_val_mul [TopologicalSpace M] [ContinuousMul M] {l : Filter M} {f g : M → M} (a : Tendsto f l ((𝓝 1).map Units.val))
    (b : Tendsto g l ((𝓝 1).map Units.val)) : Tendsto (fun x => f x * g x) l ((𝓝 1).map Units.val) := fun V h => by
  obtain ⟨W, m, s⟩ := exists_nhds_one_split (mem_map.1 h)
  refine mem_map.2 (mem_of_superset (inter_mem (mem_map.1 (a (image_mem_map m))) (b (image_mem_map m))) fun x ⟨⟨u, hu, e⟩, v, hv, f⟩ => ?_)
  simpa [e, f] using s u hu v hv
end

section
variable {V : Type} [AddCommGroup V] {c : ℕ} {H : AddSubgroup V} {φ : V → R}
variable (c H φ) in
def IsKilledAway : Prop := H ≤ away c (Tm.per φ) ∧ Tm.HasVanishingTranslateSum c φ H

theorem IsKilledAway.sum {I : Type} {φ : I → V → R} (h : ∀ i, IsKilledAway c H (φ i)) (s : Finset I) : IsKilledAway c H fun x => ∑ i ∈ s, φ i x := by
  rw [← Finset.sum_fn]
  refine Finset.sum_induction _ _ (fun φ ψ a b => ⟨fun v h => ?_, a.2.add b.2⟩)
    ⟨fun _ _ => ⟨0, fun _ => rfl⟩, Unit, inferInstance, 0, 0, dvd_rfl, fun _ => zero_mem _, by simp⟩ fun i _ => h i
  obtain ⟨n, a⟩ := a.1 h
  obtain ⟨m, b⟩ := b.1 h
  exact ⟨n + m, Function.Periodic.add (Tm.mem_of_dvd a (pow_dvd_pow c le_self_add)) (Tm.mem_of_dvd b (pow_dvd_pow c le_add_self))⟩

theorem IsKilledAway.left {V : Type} [Ring V] {H : AddSubgroup V} {φ : V → R} (h : IsKilledAway c H φ) (m : ∀ a, ∀ v ∈ H, a * v ∈ H) (r : R) (a : Vˣ) : IsKilledAway c H fun x => r * φ (a * x) := by
  obtain ⟨per, I, _, v, n, d, hv, z⟩ := h
  refine ⟨fun v h => (per (m a v h)).imp fun n h x => ?_, I, _, fun i => a⁻¹.val * v i, n, d, fun i => m _ _ (hv i), by simp [← Finset.mul_sum, mul_add, z]⟩
  simp only [mul_add, mul_smul_comm]; exact congrArg _ (h _)
end

variable {p : ℕ} [hp : Fact p.Prime] {K : IntermediateField ℚ Qb} [NumberField K] {N : ℕ} {S : Set (RamanujanSelberg.Pl K)} {v w : RamanujanSelberg.Pl K}

theorem map_single_map_eval_self (z : Matrix (Fin N) (Fin N) _) : (z.map (sg w)).map (ev w) = z := Matrix.ext fun _ _ => ev_adeleSingle_self _
theorem map_single_map_eval_of_ne (h : v ≠ w) (z : Matrix (Fin N) (Fin N) _) : (z.map (sg w)).map (ev v) = 0 := Matrix.ext fun _ _ => ev_adeleSingle_of_ne h _
theorem ev_add (x y : AdelicMatrix K N) : (x + y).map (ev w) = x.map (ev w) + y.map (ev w) := rfl

theorem tendsto_proj_of_finite (h : S.Finite) : Tendsto (pr (A := AdelicMatrix K N) S) (𝓝 1) ((𝓝 1).map Units.val) := by
  induction S, h using Set.Finite.induction_on with
  | empty => exact (tendsto_map.comp tendsto_const_nhds).congr fun x => (adelicProj_empty x).symm
  | @insert w S n _ ih =>
    refine (tendsto_val_mul (fun V h => mem_map.2 ?_) ih).congr fun x => (pr_union_of_disjoint (Set.disjoint_singleton_left.2 n) x).symm
    have a := (@isOpenMap_gl (w.adicCompletion K) (Valued.toNontriviallyNormedField _ _) N _).image_mem_nhds
      ((continuous_localEmbedding₅ w).tendsto' 1 1 (by rw [← (cpt w).map_one, localEmbedding_cpt_eq_part, MonoidHom.map_one]) (mem_map.1 h))
    filter_upwards [(continuous_id.matrix_map (continuous_ev w)).tendsto' (1 : AdelicMatrix K N) 1 (ev w).mapMatrix.map_one a]
    rintro x ⟨g, m, e⟩
    refine Set.mem_of_eq_of_mem (s := V) (mat_ext fun v => ?_) m
    rw [map_pr, ← val_cpt]
    obtain rfl | n := eq_or_ne v w
    exacts [by simp [e], by simp [cpt_jF_of_ne n, n]]

theorem outside_eq (x : AdelicMatrix K N) :
    (outside p S w x : R) = if ∀ v ∈ tame p K \ insert w S, x.map (ev v) ∈ IntegralMatrixRing _ N then smoothing w (x.map (ev w)) else 0 := if_congr .rfl rfl rfl

theorem outside_mul {a b : FiniteAdelicGeneralLinear₂ K N} (ha : ∀ w, cpt w a ∈ RamanujanSelberg.KO w N) (hb : ∀ w, cpt w b ∈ RamanujanSelberg.KO w N) (x) :
    (outside p S w (a.val * x * b.val) : R) = outside p S w x := by
  simp only [outside_eq, Matrix.map_mul, ← val_cpt, fun w => mul_iff (mem_maximalCompact_iff_val_and_inv_mem.1 (ha w)), fun w => mul_iff (mem_maximalCompact_iff_val_and_inv_mem.1 (hb w)),
    bi_smoothing.left _ (ha w), bi_smoothing.right _ (hb w)]

theorem outside_add {y : AdelicMatrix K N} (h : ∀ v, y.map (ev v) ∈ IntegralMatrixRing _ N) (x) : (outside p S w (x + y) : R) = outside p S w x := by
  have (i : ℕ) (x) : T (RamanujanSelberg.blockScalarDiagonal i (pi w))⁻¹ one (x + y.map (ev w)) = T (RamanujanSelberg.blockScalarDiagonal i (pi w))⁻¹ one x := Finset.sum_congr rfl fun g m => if_congr (by
    obtain ⟨u, hu, v, hv, e⟩ := memDoubleCoset_out_inv_of_mem_orbit_inv m
    rw [mul_add, e, Units.val_mul, Units.val_mul]
    refine add_mem_cancel_right (mul_mem ?_ (h w))
    rw [(mul_iff hv _).2, (mul_iff hu _).1, mem_integralMatrixRing_iff]
    intro a b
    simp only [RamanujanSelberg.blockScalarDiagonal, diagonal_apply]
    split_ifs; exacts [(lt_iff.2 le_rfl).le, by simp, by simp]) rfl rfl
  simp only [outside_eq, ev_add, smoothing_eq, this, fun v x => add_mem_cancel_right (y := x) (h v)]

theorem outside_smooth : IsLocallyConstant (outside p S w : AdelicMatrix K N → R) := (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
  filter_upwards [(continuous_sub_right x).tendsto' x 0 (sub_self x) ((Z.K.Ad.isOpen_integral_finiteAdeles₂ (k := K)).matrix.mem_nhds fun _ _ => Subring.zero_mem _)] with y h
  rw [← outside_add (y := y - x) (fun v i j => mem_integralAdeles_iff.1 (h i j) v) x, add_sub_cancel]

variable (A : Aux p K)

theorem not_dvd : ¬ p ∣ A.cut.c := fun h => A.cut.coprime (h.trans A.cut.dvd)

theorem q_tame : A.q' ∈ tame p K := fun h => by
  obtain ⟨a, b, e⟩ := (hp.1.coprime_iff_not_dvd.2 (not_dvd A)).cast (R := 𝓞 K)
  exact A.q'.isPrime.one_notMem (e ▸ add_mem (Ideal.mul_mem_left _ _ h) (Ideal.mul_mem_left _ _ A.freq))

theorem norm_dvd : ∃ n, Ideal.absNorm A.q'.asIdeal ∣ A.cut.c ^ n := by
  have := Ideal.absNorm_dvd_norm_of_mem A.freq
  rw [← map_natCast (algebraMap ℤ (𝓞 K)), Algebra.norm_algebraMap, ← Nat.cast_pow, Int.natCast_dvd_natCast] at this; exact ⟨_, this⟩

variable (R) in
theorem isUnit_norm [Algebra (Witt p) R] : IsUnit (Ideal.absNorm A.q'.asIdeal : R) := by
  rw [← map_natCast (algebraMap (Witt p) R)]
  exact (isUnit_witt fun h => not_dvd A (hp.1.dvd_of_dvd_pow (h.trans (norm_dvd A).choose_spec))).map _

def line (w : RamanujanSelberg.Pl K) (r : Fin N → FiniteAdeles₈ K) : AddSubgroup (AdelicMatrix K N) := (AddMonoidHom.mk' (vecMulVec · (ind {w} • r)) fun _ _ => add_vecMulVec ..).range

theorem fq [Algebra (Witt p) R] {U : Subgroup (FiniteAdelicGeneralLinear₂ K N)} (ϰ : U →* Rˣ) {r : Fin N → FiniteAdeles₈ K} (r0 : ind {A.q'} • r ≠ 0) : IsKilledAway A.cut.c (line A.q' r) (A.fn ϰ) := by
  have z (y : Fin N → FiniteAdeles₈ K) {v} (h : v ≠ A.q') : (vecMulVec y (ind {A.q'} • r)).map (ev v) = 0 :=
    Matrix.ext fun i j => show ev v (y i * (_ * r j)) = 0 by simp [h]
  have e (y : Fin N → FiniteAdeles₈ K) : (vecMulVec y (ind {A.q'} • r)).map (ev A.q') = vecMulVec (fun i => ev _ (y i)) (ev _ ∘ r) :=
    Matrix.ext fun i j => show ev _ (y i * (_ * r j)) = _ by simp [vecMulVec_apply]
  have P (x : AdelicMatrix K N) (y) : pr A.S (x + vecMulVec y (ind {A.q'} • r)) = pr A.S x := mat_ext fun v => by
    rw [map_pr, map_pr]; exact ite_congr rfl (fun h => by rw [ev_add, z y (h.ne_of_notMem A.notMem), add_zero]) fun _ => rfl
  constructor
  · rintro _ ⟨y, rfl⟩
    have l : ‖(A.cut.c : A.q'.adicCompletion K)‖ < 1 := by simpa only [map_natCast] using alg_lt.2 A.freq
    obtain ⟨n, h⟩ := (eventually_all.2 fun i => eventually_all.2 fun j =>
      ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one l).mul_const (ev _ (y i) * ev _ (r j))).norm.eventually_le_const (u := 1) (by simp)).exists
    refine ⟨n, fun x => ?_⟩
    rw [← AddMonoidHom.map_nsmul, AddMonoidHom.mk'_apply, Aux.fn, P, outside_add fun v => ?_, Aux.fn]
    obtain rfl | n := eq_or_ne v A.q'
    · simpa only [e, mem_integralMatrixRing_iff, vecMulVec_apply, Pi.smul_apply, nsmul_eq_mul (α := FiniteAdeles₈ K), RingHom.map_mul, map_natCast, ← Nat.cast_pow, mul_assoc, Function.comp_apply] using h
    · rw [z _ n]; exact zero_mem _
  obtain ⟨I, _, y, c, k⟩ := smoothing_kill (isUnit_norm R A) (r := ev _ ∘ r) fun h => r0 <| funext fun i => ev_ext fun v => by
    change ev v (_ * r i) = 0
    obtain rfl | n := eq_or_ne v A.q'
    exacts [by simpa using congrFun h i, by simp [n]]
  obtain ⟨n, d⟩ := norm_dvd A
  refine ⟨I, ‹_›, fun a => vecMulVec (fun i => sg _ (y a i)) (ind {A.q'} • r), n * N, by rw [c, pow_mul]; exact pow_dvd_pow_of_dvd d _, fun _ => ⟨_, rfl⟩, fun x => ?_⟩
  have z (y v) (h : v ∈ tame p K \ insert A.q' A.S) := z y (v := v) fun e => h.2 (.inl e)
  simp +contextual only [Aux.fn, P, outside_eq, ev_add, z, e, ev_adeleSingle_self, ← Finset.mul_sum, Finset.sum_ite_irrel, k, Finset.sum_const_zero, ite_self, mul_zero]

theorem IsKilledAway.kill {c} {r : Fin N → FiniteAdeles₈ K} {φ : AdelicMatrix K N → R} (h : IsKilledAway c (line w r) φ) :
    Kill c (.span K (.range fun y : Fin N → FiniteAdeles₈ K => vecMulVec y (ind {w} • r))) φ :=
  Tm.kill_iff.2 (h.2.mono (le_inf (fun _ m => Submodule.subset_span m) h.1))

variable {A} {δ : Type} [Fintype δ] [DecidableEq δ] {L : Level K N R δ} {ϰ : L.U →* Rˣ} (h : L.IsStd p A.S ϰ)

def pt (T : Set (RamanujanSelberg.Pl K)) (u : L.U) : L.U := ⟨part T u.1, h.prod T _ u.2⟩
theorem coe_pt (T u) : (pt h T u).1 = part T u.1 := rfl
theorem pt_one (T) : pt h T 1 = 1 := Subtype.ext (part T).map_one

theorem fn_mul (u v : L.U) (x) : A.fn ϰ (u.1.val * x * v.1.val) = ((ϰ (pt h A.S u))⁻¹).val * ((ϰ (pt h A.S v))⁻¹).val * A.fn ϰ x := by
  rw [Aux.fn, Aux.fn, outside_mul (h.le _ u.2) (h.le _ v.2), ← mul_assoc, ← extendZero_nebentypusIndicator_mul_mul, MonoidHom.map_mul, MonoidHom.map_mul]; rfl
theorem fn_left (u : L.U) (x) : A.fn ϰ (u.1.val * x) = ((ϰ (pt h A.S u))⁻¹).val * A.fn ϰ x := by simpa [pt_one] using fn_mul h u 1 x
theorem fn_right (u : L.U) (x) : A.fn ϰ (x * u.1.val) = ((ϰ (pt h A.S u))⁻¹).val * A.fn ϰ x := by simpa [pt_one] using fn_mul h 1 u x

theorem part_compl {B : Type} [Ring B] [Algebra (FiniteAdeles₈ K) B] (x : Bˣ) : part A.Sᶜ x = part (tame p K \ A.S) x * part (tame p K)ᶜ x := by
  rw [← part_mul_compl (tame p K) (part A.Sᶜ x), part_part, part_part, Set.inter_eq_left.2 (Set.compl_subset_compl.2 A.sub), Set.diff_eq]

theorem σ_split (u : L.U) : L.σ u = (ϰ (pt h A.S u)).val • L.σ (pt h (tame p K)ᶜ u) := by
  obtain ⟨v, e, k⟩ := h.full u (h.le _ u.2)
  have : u = pt h A.S u * (v * pt h (tame p K)ᶜ u) := Subtype.ext (by rw [Subgroup.coe_mul, Subgroup.coe_mul, coe_pt, coe_pt, e, ← part_compl, part_mul_compl])
  rw [congrArg L.σ this, L.σ.map_mul, L.σ.map_mul, h.σ_eq v (by rw [e, part_part, Set.inter_eq_right.2 Set.diff_subset]), k,
    h.σ_eq (pt h A.S u) (by rw [coe_pt, part_part, Set.inter_eq_right.2 A.sub])]
  simp

theorem χ_split {χ : (FiniteAdeles₈ K)ˣ →* R} (hχ : IsTwist p A.S χ) (u : L.U) : χ (part A.Sᶜ u.1.det) = χ (pt h (tame p K)ᶜ u).1.det := by
  rw [part_compl, χ.map_mul, hχ.unr _ fun w => ?_, one_mul, coe_pt, det_part]
  have l {g} (m : g ∈ RamanujanSelberg.KO w N) : ‖g.det.val‖ ≤ 1 := by
    obtain ⟨g, rfl⟩ := m
    rw [GeneralLinearGroup.map_det]; exact Valued.toNormedField.norm_le_one_iff.2 g.det.val.2
  have k := l (inv_mem (h.le _ u.2 w))
  rw [MonoidHom.map_inv, Units.val_inv_eq_inv_val, norm_inv, inv_le_one₀ (Units.norm_pos _)] at k
  rw [← ev_apply, ev_det]; exact (l (h.le _ u.2 w)).antisymm k

include h in
theorem isReg [Algebra (Witt p) R] : IsReg A.cut A.S (A.fn ϰ) := by
  have ex {x} (n : A.fn ϰ x ≠ 0) := Not.imp_symm (ext0_nebentypusIndicator_eq_zero ϰ) (left_ne_zero_of_mul n)
  refine ⟨A.finite, A.sub, .mul (isLocallyConstant_ext0_nebentypusIndicator ϰ L.neat.isOpen L.neat.compact h.smooth _ (continuous_adelicProj₂ A.S) (fun x => by rw [adelicProj_adelicProj, Set.inter_self])
    (tendsto_proj_of_finite A.finite)) outside_smooth, fun x => ?_, ?_, fun x n => let ⟨u, e⟩ := ex n; ⟨u, e⟩, A.supp, A.q', A.notMem, fun r r0 => (fq A ϰ r0).kill⟩
  · simp +contextual only [Aux.fn, adelicProj_adelicProj, Set.inter_eq_left.2 A.sub, outside_eq, map_pr, q_tame, Set.mem_diff, if_true]
  refine ⟨_, (Z.K.Ad.isCompact_integral_finiteAdeles (k := K)).matrix.image (continuous_id.matrix_map (continuous_const_mul (idele _ (pi A.q'))⁻¹.val)), fun x n =>
    ⟨(pr (tame p K) x).map ((idele _ (pi A.q')).val * ·), fun i j => mem_integralAdeles_iff.2 fun v => ?_, Matrix.ext fun _ _ => Units.inv_mul_cancel_left _ _⟩⟩
  obtain ⟨a, b⟩ := ite_ne_right_iff.1 ((outside_eq x).symm.trans_ne (right_ne_zero_of_mul n))
  suffices ev v (idele _ (pi A.q')).val • (pr (tame p K) x).map (ev v) ∈ IntegralMatrixRing _ N by rw [map_apply, RingHom.map_mul]; exact this i j
  rw [map_pr]
  obtain rfl | q := eq_or_ne v A.q'
  · rw [if_pos (q_tame A), ev_idele]; exact Not.imp_symm smoothing_zero b
  rw [ev_idele_ne q, one_smul]
  split_ifs with t
  swap; exact one_mem _
  by_cases s : v ∈ A.S
  · obtain ⟨u, e⟩ := ex n
    simpa only [val_cpt, e, map_pr, if_pos s] using (mem_maximalCompact_iff_val_and_inv_mem.1 (h.le _ u.2 v)).1
  · exact a v ⟨t, not_or.2 ⟨q, s⟩⟩

end ArtinSoluble.L.Op.StandardTests
