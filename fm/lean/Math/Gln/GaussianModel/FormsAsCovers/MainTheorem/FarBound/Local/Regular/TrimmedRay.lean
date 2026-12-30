import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Regular.SystemComparison
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Regular.ShortSystems

noncomputable section

namespace FormsAsCovers.Summit.Far.Regular

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Set Filter Topology Diagonal Diagonal.Seeds Model
open GaussianFoundations.TestsBoundedBy (even odd)
open Toric (points seg)
open scoped Pointwise

variable {P : Type} [Divisors P] {d n : ℕ} {X : Model P d} {B : Fibration X} {D : P → ℝ} {γ δ r s : ℝ} {V : Set X.F}

variable (X) in
theorem exists_few_tensor_of_not_few : ∃ C > 0, ∀ θ > 0, ∃ η > 0, ∀ ⦃A V W : Set X.F⦄ ⦃r v w τ⦄, A.Finite → V.Finite → W.Finite → 0 ≤ r → ¬HasFewFunctions X.k 2⁻¹ r A →
    HasFewFunctions X.k η w (tens A W) → HasFewFunctions X.k η v (tens A V) → v < τ * r → HasFewFunctions X.k θ (C * τ * w) (tens V W) :=
  ⟨3, by simp, fun _ p => (triangle X.k X.F Unit (n := 2) (δ := 2⁻¹) (C := 3) (by simp) one_pos (by norm_num) p).imp fun _ h =>
    ⟨h.1, fun A V _ _ _ _ _ a v w z no k few => h.2.plain a v w z no k (by simpa [copies] using! few.of ((Under.move even a).tens_right V))⟩⟩

theorem Terms.exists_dom {T : Terms} {M} (fin : ∀ᶠ q in T.l, (M q : Set X.F).Finite) (h : ∀ δ > 0, T.Row X.k M δ r X.first) :
    ∃ C > 0, ∀ ⦃D⦄, IsConvex D → ∀ δ > 0, T.Row X.k M δ (C * X.vol (D + X.first)) D := by
  obtain ⟨⟨C, C0, crude⟩, Q, q⟩ := And.intro (exists_few_tensor_of_not_few X) (X.exists_near X.isConvex_first)
  have v0 := X.vol_first; have r0 := (h 1 one_pos).nonneg
  refine ⟨C * 9 / X.vol X.first * (r + 1), by positivity, fun D c δ p => ?_⟩
  obtain ⟨η, η0, crude⟩ := crude δ p
  have pos := v0.trans_le (vol_le_add q.1 c)
  filter_upwards [pad_absorbs q v0 c (lt_two_mul_self pos) η0, systems_finite D] with V few f
  obtain ⟨i, few, no, h⟩ := (few.and ((pad_low (δ := 2⁻¹) (r := X.vol X.first / 4) q (by linarith)).and
    (q.tendsto_pad.eventually ((h η η0).weaken le_rfl (lt_add_one r).le)))).exists
  have := tailChartUnit_pos (X := X) i; have g : (X.tailChartSectionSet Q i).Finite := (X.chart _).variety.finite_pad ..
  filter_upwards [h, fin] with k h fin
  exact (crude (τ := 9 * X.vol (D + X.first) / X.vol X.first) g f fin (by positivity) no h (few.of (.comm g f)) (by field_simp; norm_num)).weaken le_rfl (le_of_eq (by ring))

variable (X) in
theorem exists_universal : ∃ (D : _) (N : ℕ → _), IsConvex D ∧ 0 ≤ D ∧ Tendsto N late (X.systems D) ∧ ∀ ε > 0, ∀ᶠ V in X.systems X.first, ∀ᶠ m in late, Under X.k ε V (N m) :=
  have ⟨c, z, _⟩ := X.isBig_first; have ⟨N, _, lim, h⟩ := X.exists_universal c
  ⟨_, N, Divisors.add_mem (Divisors.add_mem c c) c, add_nonneg (add_nonneg z z) z, lim.mono_left Nat.hyperfilter_le_atTop, fun ε p => ((h ε p).and (systems_finite _)).mono
    fun _ h => Nat.hyperfilter_le_atTop <| h.1.mono fun _ k => let ⟨_, _, sub, u, _⟩ := k.exists_part h.2; u.right (.of_span sub)⟩

variable (B)

abbrev terms {κ : ℕ → ℕ} (p : ∀ m, 0 < κ m) : Terms := ⟨ℕ × ℕ, iteratedPairUltrafilter, fun q => κ q.1 * B.chart.κ q.2, fun q => mod_cast mul_pos (p _) (B.chart.κ_pos _)⟩

abbrev polar : P → ℝ := (X.chart B.stage).H ∘ X.val B.stage

def box (b : ℝ) (G : Val (X.E B.stage)) : ℝ := (b • B.cube) (G.comp B.exp)

theorem isPolytope_box {b : ℚ} (p : 0 ≤ b) : IsPolytope (box B b) := (B.isPolytope_cube.ratCast_smul p).comp B.exp

theorem box_val (b) : box B b ∘ X.val B.stage = b • B.Z := by ext p; simp [box, Fibration.Z, seg]

theorem tens_scalars (n S) (A : Set X.F) : tens ((X.chart n).x '' S) A = od '' ((X.chart n).x '' S * A) := by
  rw [tens, image_mul, image_image, image_image]
  exact congrArg (· * _) (image_congr' fun φ => ((X.chart n).variety.ev_x φ).trans ((X.chart n).variety.oddEmbedding_variety_scalar φ).symm)

def basePad (b : ℝ) (i : ℕ) : Set X.F := emb B.Ω X.F '' B.chart.variety.pad (b • B.cube) i

theorem finite_basePad (b i) : (basePad B b i).Finite := (B.chart.variety.finite_pad ..).image _

theorem base_tiles {b : ℚ} (p : 0 ≤ b) (z : 0 < n) :
    ∃ W, (∀ ε > 0, X.IsSystem ε ((n * b : ℝ) • B.Z) W) ∧ ∀ᶠ i in late, Under X.k 0 (basePad B (n * b) i) (tens W (basePad B b i)) := by
  refine ⟨(X.chart B.stage).x '' range fun j : Fin B.e → Fin n => B.exp (∑ i, (j i).1 • b • B.box i), fun ε ε0 => ?_,
    (eventually_tiles B.chart.variety.toPads .zero (b • B.box ·) z).mono fun i h => ?_⟩
  · rw [← box_val]
    refine isSystem_scalars (by simpa using isPolytope_box B (mul_nonneg n.cast_nonneg p)) (finite_range _) (range_subset_iff.2 fun j G => ?_) ε0
    simp only [box, Toric.lin_apply, map_sum, map_nsmul, map_rat_smul, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum, nsmul_eq_mul, Rat.smul_def, mul_assoc]
    have : (0 : ℝ) ≤ b := mod_cast p
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg (mod_cast (j i).2.le) (by gcongr; exact le_max_left ..) (by simp) (mul_nonneg this (le_max_right ..))
  simp only [Toric.seg_smul p, zero_add, ← Finset.smul_sum, smul_smul] at h
  rw [tens_scalars]
  refine (Under.under_move_image odd (finite_basePad ..)).left (.of_subset (image_mono ((image_mono h).trans ((image_mul _).le.trans (mul_subset_mul_right ?_)))))
  exact image_subset_iff.2 (range_subset_iff.2 fun j => ⟨_, ⟨j, rfl⟩, (B.maps.x _).symm⟩)

theorem eventually_one_sub_le_excess_pad (z : 0 < n) (p : 0 < δ) : ∀ᶠ i in late, 1 - δ ≤ excess X.k (B.count n i) (B.chart.variety.pad ((n : ℝ) • B.cube) i) ∅ :=
  Blur.True.stable_lower (B.chart.even _ (B.isPolytope_cube.natCast_smul n)) (mul_pos (by positivity) B.vol_box) (B.vol_cube n).ge (by linarith)

theorem few_of_eventually_few_tens_pad (z : 0 < n) (f : V.Finite) (l : r < s) (h : ∀ᶠ i in late, HasFewFunctions X.k δ (r * B.count n i) (tens V (B.pad n i))) : HasFewFunctions B.Ω δ s V := by
  obtain ⟨η, η0, l⟩ := exists_pos_mul_lt (sub_pos.2 l) V.ncard
  obtain ⟨i, h, rich⟩ := (h.and (eventually_one_sub_le_excess_pad B z η0)).exists
  exact (HasFewFunctions.of_long B.tower (B.chart.variety.finite_pad ..) f (B.count_pos z i) rich (mul_comm r _ ▸ h.of (.comm (B.finite_pad n i) f))).weaken le_rfl (by linarith)

theorem exists_volume : B.e ≤ d ∧ ∃ c > 0, ∀ T b : ℕ, c * T ^ d * b ^ B.e ≤ X.vol ((T : ℝ) • polar B + ((T * b : ℕ) : ℝ) • B.Z) := by
  obtain ⟨⟨f, -, e⟩, c, c0, big⟩ := And.intro (X.mono B.stage.zero_le) B.big
  obtain ⟨⟨s, -, top⟩, cv, z, -⟩ := And.intro (isPolytope_iff.1 ((X.chart 0).polytope.comp f)) (isBig_chart X B.stage)
  obtain ⟨K, one, le⟩ := ((eventually_ge_atTop (1 : ℝ)).and ((s.eventually_all (p := fun φ K => ∀ G : Val _, G φ ≤ K * (X.chart B.stage).H G)).2 fun φ _ =>
    let ⟨k, _, h⟩ := (X.chart B.stage).absorbs φ
    (eventually_ge_atTop k).mono fun _ l G => (h G).trans (mul_le_mul_of_nonneg_right l ((X.chart B.stage).variety.H_nonneg G)))).exists
  have sum (b) := Divisors.add_mem cv (B.isConvex_Z b)
  have scale {b k : ℕ} {t : ℝ} (l : K ≤ t) (m : b ≤ t * k) : c * b ^ B.e ≤ t ^ d * X.vol (polar B + (k : ℝ) • B.Z) := by
    rw [← Free.vol_smul X (sum k) (by linarith)]
    refine (big b).trans (Free.vol_mono X (Divisors.add_mem X.isConvex_first (B.isConvex_Z b)) (Divisors.smul_mem (by linarith) (sum k)) fun p => ?_)
    obtain ⟨φ, mem, eq⟩ := top (X.val B.stage p)
    have : X.first p ≤ K * polar B p := (eq.trans (congrArg _ (e p))).ge.trans (le φ mem _)
    change X.first p + b * B.Z p ≤ t * (polar B p + k * B.Z p)
    linarith [mul_le_mul_of_nonneg_right l (z p), mul_le_mul_of_nonneg_right m (B.Z_nonneg p)]
  refine ⟨not_lt.1 fun lt => ?_, c / K ^ d, by positivity, fun T b => ?_⟩
  · obtain ⟨b, l⟩ := exists_nat_gt (max K (X.vol (polar B + ((1 : ℕ) : ℝ) • B.Z) / c))
    rw [max_lt_iff, div_lt_iff₀ c0] at l
    have := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one.trans l.1.le) lt) c0.le).trans (scale (k := 1) l.1.le (by simp))
    rw [pow_succ] at this; nlinarith [pow_pos (show (0 : ℝ) < b by linarith) d]
  rw [Nat.cast_mul, mul_smul, ← smul_add, Free.vol_smul X (sum b) T.cast_nonneg]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left ((div_le_iff₀' (by positivity)).2 (scale le_rfl (le_mul_of_one_le_left b.cast_nonneg one))) (by positivity))

structure Ray (γ : ℝ) where
  A : ℕ → Set X.F
  κ : ℕ → ℕ
  pos : ∀ m, 0 < κ m
  shapes : ∃ D, IsConvex D ∧ Shapes D A
  rich : ∃ μ > 0, ∀ᶠ m in late, ¬HasFewFunctions B.Ω (1 - γ) (μ * κ m) (A m)
  row : ∃ C > 0, ∀ ⦃D⦄, IsConvex D → ∀ δ > 0, (terms B pos).Row X.k (fun q => tens (A q.1) (B.pad 1 q.2)) δ (C * X.vol (D + X.first)) D

variable {B}

theorem nonempty_ray {Q} (G : B.Grows Q) (p : 0 < γ) (one : γ ≤ 1) : Nonempty (Ray B γ) := by
  obtain ⟨γ, rfl⟩ : ∃ x, γ = 7 * x := ⟨γ / 7, by ring⟩
  replace p : 0 < γ := by linarith
  obtain ⟨D, N, c, z, lim, univ⟩ := exists_universal X
  obtain ⟨A₀, κ, pos, ⟨E, e, shape⟩, ⟨K, K0, like⟩, absorbs⟩ := G.exists_absorbs univ_mem p (by linarith) (fun _ => c) fun _ => lim
  obtain ⟨A, ⟨E, e, shape⟩, trim, θ, θ0, sharp⟩ := B.exists_trims_sharp pos (Divisors.sup_mem c e) (le_sup_of_le_left z) (lim.mono_right (systems_mono le_sup_left))
    (fun η z => (shape η z).mono fun _ h => h.mono le_rfl le_sup_right) (absorbs 0).choose_spec one_pos p
  obtain ⟨b, s, bound, -⟩ := sharp A (.of_forall fun _ => ⟨.of_subset le_rfl, (Under.of_subset le_rfl).weaken θ0.1.le⟩)
  have poly : IsPolytope ((b : ℝ) • B.cube + ((1 : ℕ) : ℝ) • B.cube + (1 : ℝ) • B.chart.H) :=
    ((B.isPolytope_cube.natCast_smul b).add (B.isPolytope_cube.natCast_smul 1)).add (by simpa using B.chart.polytope)
  obtain ⟨v, base⟩ : ∃ v, ∀ δ > 0, ∀ᶠ W in B.chart.variety.sections ((b : ℝ) • B.cube), ∀ᶠ i in late, HasFewFunctions X.k δ (B.chart.κ i * (v + 2)) (tens (emb B.Ω X.F '' W) (B.pad 1 i)) := by
    refine ⟨B.chart.variety.vol ((b : ℝ) • B.cube + ((1 : ℕ) : ℝ) • B.cube + (1 : ℝ) • B.chart.H), fun δ p => ?_⟩
    obtain ⟨ε, z, l⟩ := exists_between (lt_min (half_pos p) one_pos)
    rw [lt_min_iff] at l
    refine (B.chart.variety.eventually_excess _ (((1 : ℕ) : ℝ) • B.cube) one_pos (half_pos z)).mono fun W h => (h.and (eventually_hasFewFunctions_of_isPolytope B.chart poly z)).mono fun i h => ?_
    have := ((h.2.of (.move odd (B.chart.variety.finite_pad ..))).close (.of_excess (μ := B.chart.κ i) (by positivity) (h.1.trans_lt (half_lt_self z)))).map
      (.id _) (emb B.Ω X.F).toRingHom B.tower
    exact (this.of (.of_subset (image_tens ..).ge)).weaken (by linarith) (by nlinarith [(B.chart.κ i).cast_nonneg (α := ℝ)])
  refine ⟨A, κ, pos, ⟨E, e, shape⟩, ⟨γ / K, by positivity, (like.and trim).mono fun m ⟨⟨R, _, _, μ, _, le, rich, u, _⟩, t⟩ few => ?_⟩,
    Terms.exists_dom (r := (v + 2) * s) ((tendsto_fst_pairFilter.eventually (shape 1 one_pos)).mono fun _ h => finite_tens h.finite (B.finite_pad ..)) fun δ p => ?_⟩
  · have μ0 : 0 < μ := pos_of_mul_pos_right (le.trans_lt' (mod_cast pos m)) K0.le
    linarith [((few.up B.le).under ((u.trans t.2).up B.ground_le)).excess_le μ0, show γ / K * κ m / μ ≤ γ by field_simp; exact le]
  have z : 0 < δ / 3 := by positivity
  refine (univ _ z).mono fun V u => eventually_pair_iff_eventually_eventually.2 ((u.and (bound _ z _ ((base _ z).and (B.chart.variety.eventually_finite _)))).mono
    fun m ⟨u, W, ⟨h, fW⟩, t, f, size, k⟩ => h.mono fun i h => ?_)
  exact ((size.tens h).under ((Under.assoc ..).left (((((u.tens_right _).trans k).right (.comm (fW.image _) f)).tens_right _).right (.assoc' ..)))).weaken
    (by linarith) (by dsimp; linarith)

namespace Ray

variable (R : Ray B γ)

theorem finite : ∀ᶠ m in late, (R.A m).Finite := let ⟨_, _, h⟩ := R.shapes; (h 1 one_pos).mono fun _ => Shaped.finite

include R in
theorem absorbs (l : γ < 1) (c : IsConvex D) : ∃ C > 0, ∀ θ > 0, ∀ᶠ N in X.systems D, N ⊆ range (emb B.Ω X.F) →
    ∀ᶠ i in late, HasFewFunctions X.k θ (C * B.chart.κ i) (tens N (B.pad 1 i)) := by
  obtain ⟨⟨μ, μ0, rich⟩, C, C0, row⟩ := And.intro R.rich R.row
  have zero := (Near.zero (X := X)).1; have w0 : 0 < B.chart.variety.vol B.cube := B.vol_box
  have v0 := X.vol_first.trans_le (vol_le_add X.isConvex_first c); have := X.vol_first
  refine ⟨4 * (C * X.vol (D + X.first) / μ), by positivity, fun θ θ0 => ?_⟩
  obtain ⟨η, η0, short⟩ := few_of_short_tensor B.tower (C := 2 * C * X.vol X.first / B.chart.variety.vol B.cube / μ) (sub_pos.2 l) (by positivity) θ0
  obtain ⟨ε, ε0, low⟩ := (hasBasis_systems 0).eventually_iff.1 (row zero η η0)
  filter_upwards [row c η η0, systems_finite D] with N few f sub
  obtain ⟨N, -, fN, rfl⟩ := f.exists_subset_finite_image_eq (sub.trans image_univ.ge)
  obtain ⟨m, rich, fA, few, low⟩ := (rich.and (R.finite.and ((eventually_pair_iff_eventually_eventually.1 few).and (eventually_pair_iff_eventually_eventually.1 (low (isSystem_one ε0)))))).exists
  have := R.pos m
  refine few.mono fun i few => ?_
  have := B.chart.κ_pos i
  refine (((short (τ := C * X.vol (D + X.first) / μ * B.chart.κ i) (finite_tens fN (B.chart.variety.finite_pad (((1 : ℕ) : ℝ) • B.cube) i)) fA (by positivity) (by positivity)
    (few_of_eventually_few_tens_pad B (r := C * X.vol X.first / B.chart.variety.vol B.cube * R.κ m) one_pos fA (by field_simp; simp) (low.mono fun i h => ?_)) rich ?_).map (.id _)
    (emb B.Ω X.F).toRingHom B.tower).of (.of_subset (image_tens ..).ge)).weaken le_rfl (by linarith)
  · exact (h.of ((Under.under_move_image odd (finite_tens fA (B.finite_pad ..))).left (.of_subset one_tens.ge))).weaken le_rfl
      (le_of_eq (by simp only [Fibration.count, zero_add, Nat.cast_one, one_pow]; field_simp))
  rw [image_tens]
  exact (few.of ((Under.assoc' ..).left ((Under.comm (B.finite_pad 1 i) fA).tens_left _))).weaken le_rfl (le_of_eq (by dsimp only; field_simp))

theorem exists_net (p : 0 < γ) : ∃ c > 0, ∀ T : ℕ, 0 < T → ∃ S ⊆ points ((T : ℝ) • (X.chart B.stage).H), S.Finite ∧
    ∀ᶠ m in late, ¬HasFewFunctions B.Ω (1 - 6 * γ) (c * (T ^ (d - B.e) * R.κ m)) (tens ((X.chart B.stage).x '' S) (R.A m)) := by
  obtain ⟨⟨⟨μ, μ0, rich⟩, D, cD, shape⟩, le, c, c0, large⟩ := And.intro (And.intro R.rich R.shapes) (exists_volume B)
  obtain ⟨⟨Q, q⟩, F, first⟩ := And.intro (X.exists_near cD) (X.exists_near X.isConvex_first)
  have cv := Divisors.add_mem (q.add first).1 (isBig_chart X B.stage).1; have w0 : 0 < B.chart.variety.vol B.cube := B.vol_box
  obtain ⟨v, lt⟩ := exists_gt (X.vol (D + X.first + polar B + ((2 : ℕ) : ℝ) • B.Z))
  have v0 := (Free.vol_nonneg X (Divisors.add_mem cv (B.isConvex_Z 2))).trans_lt lt
  refine ⟨γ ^ 2 * μ * c / (16 * v), by positivity, fun T T0 => ?_⟩
  obtain ⟨S, sub, net⟩ := (X.chart B.stage).variety.exists_cover ((T : ℝ) • (X.chart B.stage).H) one_pos
  obtain ⟨ε, ε0, frac⟩ := (hasBasis_systems D).eventually_iff.1 (systems_frac q first X.vol_first (half_pos p))
  refine ⟨S, sub, S.finite_toSet, (rich.and (shape ε ε0)).mono fun m ⟨rich, shape⟩ few => ?_⟩
  have κ0 := R.pos m; have fA := shape.finite; have fS := S.finite_toSet.image (X.chart B.stage).x; have poly := (X.chart B.stage).polytope
  obtain ⟨b, b0, few⟩ := ((eventually_gt_atTop 0).and ((tendsto_id.const_mul_atTop' T0).eventually
    (few.eventually_long B.tower B.chart B.ratio (finite_tens fS fA) p B.isPolytope_cube (lt_two_mul_self (by positivity))))).exists
  replace large := (large T b).trans' (show c * T ^ (d - B.e) * (T * b : ℕ) ^ B.e ≤ _ by rw [← pow_sub_mul_pow (T : ℝ) le]; push_cast; ring_nf; rfl)
  have n0 := mul_pos T0 b0
  rw [id] at few
  generalize T * b = n at few large n0
  have side : IsPolytope (box B n) := isPolytope_box B n.cast_nonneg
  obtain ⟨W, w, gen⟩ := exists_generated ((poly.natCast_smul T).add side) (poly.add side) S.finite_toSet fun ψ m => by
    obtain ⟨a, i, b, j, rfl⟩ := Toric.points_add (poly.natCast_smul T) side ▸ m
    exact (net a i).imp fun φ h => ⟨h.1, by rw [add_sub_right_comm]; exact Toric.add_mem_points (fun G => (h.2 G).trans (one_mul _).le) j⟩
  rw [Pi.add_comp, box_val] at w gen
  obtain ⟨β, β0, absorbs⟩ := (hasBasis_systems _).eventually_iff.1 <| pad_absorbs (r := n ^ B.e * v) w
    (by rw [add_comm]; exact (isBig_chart X _).3.trans_le (vol_le_add (isBig_chart X _).1 (B.isConvex_Z n))) (Divisors.add_mem (q.add first).1 (B.isConvex_Z n))
    (lt_of_eq_of_lt (congrArg _ (by push_cast; module)) ((B.vol_tiles cv 2 n0).trans_lt (by gcongr))) (half_pos p)
  obtain ⟨N, system, under⟩ : ∃ N, X.IsSystem (β / 2) (D + X.first) N ∧ Under X.k (γ / 2) (R.A m) N := by
    obtain ⟨A, l, g, -, s, -, e⟩ := shape
    obtain ⟨i, frac, h⟩ := ((frac s).and (tendsto_systems.1 (q.add first).tendsto_pad _ (half_pos β0))).exists
    obtain ⟨_, -, sub, u, -⟩ := frac.exists_part s.1
    exact ⟨_, h, e ▸ (Under.lmul l A).left (u.right (.of_span sub))⟩
  refine rich (few_of_eventually_few_tens_pad B n0 fA (half_lt_self (by positivity)) ?_)
  filter_upwards [few, tendsto_systems.1 (B.tendsto_pad n) _ (half_pos β0)] with i few pad
  obtain ⟨j, absorbs, gen⟩ := ((absorbs ((system.tens pad).mono (add_halves β).le)).and (gen (δ := 1 - γ) (r := γ * (c * T ^ (d - B.e) * n ^ B.e / 2))
    (by rw [sub_sub_cancel]; gcongr; exact (half_lt_self (by positivity)).trans_le large))).exists
  have := B.count_pos n0 i; have u0 := tailChartUnit_pos (X := X) j; have := B.chart.κ_pos i
  generalize X.tailChartUnit j = u at absorbs gen u0
  refine (HasFewFunctions.of_excess (Λ := μ * R.κ m / 2 * B.count n i) (by positivity) (not_le.1 fun rich => ?_)).weaken le_rfl (mul_le_of_le_one_right (by positivity) (by linarith))
  obtain ⟨t, -, size, cover⟩ := exists_under (s := 4 * (n ^ B.e * v * u) / (μ * R.κ m * B.count n i * γ)) (finite_tens fA (B.finite_pad n i))
    ((X.chart _).variety.finite_pad ..) rich ((absorbs.under ((under.tens_right _).tens_right _)).weaken (add_halves γ).le le_rfl) (by positivity) p (by field_simp; norm_num)
  exact gen (((few.tens size).under ((cover.tens_left _).right ((Under.assoc ..).left ((Under.assoc ..).tens_right t)))).weaken (by linarith)
    (by rw [Fibration.count]; field_simp; norm_num))

end FormsAsCovers.Summit.Far.Regular.Ray
