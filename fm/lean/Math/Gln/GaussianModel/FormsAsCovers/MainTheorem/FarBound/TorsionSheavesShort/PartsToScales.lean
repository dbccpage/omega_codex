import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.BoundaryContraction.TrivialTwist
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.BoundaryPartsBound
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.SequenceReduction
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.BoundaryExhaustion

noncomputable section

namespace FormsAsCovers.Summit.Far.Short

open Filter Topology Main Fibres Summit.Boundary Layers Joint
open Grand.Limit (Divisors IsConvex majorant)

variable {G : Given} {C : Choices G} {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {w : FactorWithLines C.pr C.total X} {s A : ℝ} {mid : P → P}

theorem eventually_small (S : Scale X) {D : Set (P → ℝ)} (finite : D.Finite) (h : ∀ z ∈ D, 0 ≤ z ∧ z ∈ Deg S.H) :
    ∀ᶠ x : ℝ in 𝓝[>] 0, S.fits.family.Small fun _ => (x • ·) '' D := by
  have each (z) (m : z ∈ D) : ∀ᶠ x : ℝ in 𝓝[>] 0, S.fits.family.Small fun _ => {x • z} := by
    obtain ⟨R, dom⟩ := (eventually_dominates S (h z m).2).exists
    filter_upwards [eventually_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_mul_le R (slight_pos d))] with x (p : 0 < x) (l : R * x ≤ _) i
    refine forall_eq.2 ⟨smul_nonneg p.le (h z m).1, x • ⟨z, (h z m).2⟩, rfl, ?_⟩
    have rest := (IsConvex.const_mul S.U.2 (sub_nonneg.2 l)).add (IsConvex.const_mul S.B.2 (mul_pos (slight_pos d) (S.pos i)).le)
    exact ⟨((IsConvex.const_mul dom.1 p.le).add rest).congr fun _ => by dsimp; ring, ((IsConvex.const_mul dom.2 p.le).add rest).congr fun _ => by dsimp; ring⟩
  exact (finite.eventually_all.2 each).mono fun x k i => Set.forall_mem_image.2 fun z m => k z m i _ rfl

set_option maxHeartbeats 800000 in
theorem exists_points (sound : IsSound w) (middle : IsMiddle w mid) (β : Budget P) : ∃ U, IsConvex U ∧ ∃ A ≥ 1, ∀ ⦃s D a V c⦄ ⦃Φ : (convex P).Convex⦄ ⦃ρ : Rig w s⦄, 0 ≤ a → Set.Finite (α := P → ℝ) D →
    (∀ z ∈ D, 0 ≤ z ∧ z ∈ (convex P).Div) → 0 ≤ Φ.1 → (Φ = 0 ∨ ∃ u ∈ D, ∀ p, 0 < u p → Φ.1 p = 0) → ρ.Narrows mid { β with U := β.U + Φ } c V ∅ (β.c * a) →
    ∀ᶠ S in scales X (pencils w), IsConvex (S.U.1 - U) → IsSaturatedBaseScale w s S → ρ.Fits mid A S →
      ∀ W ∈ S.base, W⁺ ≤ V⁺ → ∀ᶠ x : ℝ in 𝓝[>] 0, letI D (_ : S.I) := (x • ·) '' D; S.fits.family.Small D ∧ S.fits.family.HasDeepNormOnLayer (test w s (raw s c.k) (spare w s) S) D W (A * a) := by
  obtain ⟨J₀, J₁, T₀, T₁, late⟩ := exists_abs_global_chi_le X β.K β.o
  have κ1 : (1 : ℝ) ≤ 6 * d + 34 := by linarith [d.cast_nonneg (α := ℝ)]
  have bound_nonneg₂_cost := Transport.cost_twist_constant_pos d 1
  obtain ⟨J, J1, eJ⟩ : ∃ J ≥ 1, J = (6 * d + 34) * J₀ := ⟨_, one_le_mul_of_one_le_of_one_le κ1 J₁, rfl⟩
  obtain ⟨T, T0, eT⟩ : ∃ T > 0, T₀ * Transport.cost d 1 = T := ⟨_, mul_pos T₁ bound_nonneg₂_cost, rfl⟩
  have J0 := one_pos.trans_le J1
  obtain ⟨q, q1, steep⟩ := exists_ge_ge 1 (2 * J * (β.A * count w + 1))
  obtain ⟨A, one, wide, large⟩ := ((eventually_ge_atTop 1).and ((eventually_ge_atTop (4 * J * β.A)).and (eventually_ge_atTop ((4 * q) ^ count w * T * β.c)))).exists
  have A0 := one_pos.trans_le one; have q0 := one_pos.trans_le q1
  refine ⟨A • β.U.1, Divisors.smul_mem A0.le β.U.2, A, one, fun s D a V c Φ ρ a0 finite D0 Φ0 apart all => ?_⟩
  obtain ⟨L, vars⟩ := (ρ.eventually_vars c).exists
  obtain ⟨L', B, low, all⟩ := all L
  filter_upwards [scales_convex L'.2, scales_base (.of_mem low), finite.eventually_all.2 fun z m => scales_deg (D0 z m).2, scales_convex Φ.2]
    with S mL mB mD mΦ fixed heavy ⟨t, fits⟩ W mW inside
  obtain ⟨⟨R, -, round⟩, y, -, -, base⟩ := And.intro (eventually_dominates S mL).exists (S.sub mB)
  obtain ⟨ν, ν0, ν₁, ν₂⟩ := ((eventually_mul_le (J * R) one_half_pos).and (eventually_mul_le y one_pos)).exists_gt
  obtain ⟨H, Z, mem, big, Z0, first, second, κ, κ0, x₀, x₁, bound⟩ := all ν ν0
  obtain ⟨R₂, R₁, -, under⟩ := ((eventually_ge_atTop 0).and (eventually_dominates S mΦ)).exists
  rw [Set.image_empty] at bound
  have t0 : 0 ≤ J₀ * β.A := by positivity
  have c0 : 0 < 1 + J₀ * β.A * R₂ := by positivity
  filter_upwards [Ioc_mem_nhdsGT x₁, eventually_small S finite fun z m => ⟨(D0 z m).1, mD z m⟩] with x less small
  refine ⟨small, ?_⟩
  obtain ⟨z, ⟨z0, dom⟩, -, thin⟩ := ((Family.eventually_dom (F := S.fits.family) (S.posPart mW) (slight_pos d)).and (Ioc_mem_nhdsGT (show 0 < κ / (4 * q) by positivity))).exists
  have := heavy.countable
  rw [ρ.test_eq c sound]
  refine ⟨z, z0, deep_of_weight (l := S.l) (.of_forall (S.fits.family.ample · |>.nef)) (by positivity) fun ω lim ε ε0 => ?_⟩
  obtain ⟨n₀, late⟩ := eventually_atTop.1 (late big Z0 (Set.forall_mem_insert.2 ⟨smul_nonneg κ0.le (posPart_nonneg V),
    fun _ (m : _ ∈ (∅ : Set _)) => m.elim⟩) (fun x m j u i => deg_le mem (vars x m j u i))
    (bound · (ε / ((4 * q) ^ count w * T)) (by positivity)) (tendsto_slower (d := d) c0 lim))
  filter_upwards [(S.lim.atTop_div_const q0).eventually_ge_atTop (4 ^ n₀), S.lim.eventually_ge_atTop (2 * (J * β.A / A * t + J * y))] with i far long Y E m m0 fine mod
  obtain ⟨n, below, above⟩ := exists_nat_pow_near ((one_le_pow₀ (by simp)).trans far) (show (1 : ℝ) < 4 by simp)
  replace late := late n (Nat.le_of_lt_succ ((pow_lt_pow_iff_right₀ (by simp)).1 (far.trans_lt above)))
  rw [le_div_iff₀ q0] at below
  replace above : S.N i ≤ 4 * q * 4 ^ n := ((div_le_iff₀ q0).1 above.le).trans_eq (by ring)
  have N0 := S.pos i; have n0 : (0 : ℝ) < 4 ^ n := by positivity
  generalize (4 : ℝ) ^ n = N at late below above n0
  have quarter : J * β.A / A ≤ 1 / 4 := (div_le_iff₀ A0).2 (by linarith only [wide])
  have more : IsConvex ((S.fits.family.h i).1 - J • (H.1 - (β.A : ℝ) • Φ.1 + N • Z.1)) :=
    ((((((first.add (second.const_mul n0.le)).add ((fixed.add fits).const_mul (c := β.A / A) (by positivity))).add ((IsConvex.const_mul round ν0.le).add
      ((IsConvex.const_mul base (c := 1 + N * ν) (by positivity)).add ((ρ.under heavy).const_mul (c := N * β.A) (by positivity))))).const_mul J0.le).add
      (IsConvex.const_mul S.U.2 (c := 1 - 2 * (J * β.A / A) - J * R * ν) (by linarith only [quarter, ν₁]))).add
      (IsConvex.const_mul S.B.2 (c := S.N i - (J * β.A / A * t + J * y) - N * J * (β.A * count w + y * ν))
        (by grw [ν₂]; linarith only [long, below, mul_le_mul_of_nonneg_left steep n0.le]))).congr fun _ => by dsimp; field_simp; ring
  obtain ⟨k, eq, fine, mod⟩ := exists_contracted (Φ := (J₀ * β.A) • ⟨Φ.1, mΦ⟩) (v := N • κ • V⁺) fine mod S.large (S.fits.family.ample i)
    (small.add (smul_nonneg z0.le (posPart_nonneg W)) dom i) (Divisors.smul_mem t0 Φ.2) (smul_nonneg t0 Φ0) (apart.imp (fun e => smul_eq_zero_of_right _ (congrArg Subtype.val e))
      fun ⟨u, m, h⟩ => ⟨x • u, .inr ⟨u, m, rfl⟩, fun p o => mul_eq_zero_of_right _ (h p (pos_of_mul_pos_right o less.1.le))⟩) (mul_nonneg t0 R₁)
    (((IsConvex.add under (IsConvex.const_mul S.B.2 (mul_nonneg R₁ N0.le))).const_mul t0).congr fun _ => by dsimp; ring) (.inl rfl) <| by
      rw [smul_smul, smul_smul]
      exact smul_le_smul ((mul_le_mul above thin z0.le (by positivity)).trans_eq (by field_simp)) inside (by positivity) (posPart_nonneg V)
  have key := late _ (mul_pos bound_nonneg₂_cost m0) ((more.const_mul (inv_nonneg.2 (zero_le_one.trans κ1))).congr fun _ => by rw [eq, eJ]; dsimp; field_simp; ring) fine mod
  rw [← mul_assoc T₀, eT] at key
  change |S.N i ^ (ρ.lineTestList c).length * Scales.global (ρ.lineTestList c) S.H E.obj.chi| ≤ _
  rw [abs_mul, abs_of_pos (pow_pos N0 _)]
  grw [above, mul_pow, mul_assoc, pow_le_pow_right₀ (show 1 ≤ 4 * q by linarith only [q1]) (ρ.length_le c), key, ← large]
  exact le_of_eq (by field_simp)

theorem Rig.Fits.less {ρ : Rig w s} {S A'} (h : ρ.Fits mid A' S) (middle : IsMiddle w mid) (l : A ≤ A') : ρ.Fits mid A S :=
  h.imp fun _ fits => (fits.add ((ρ.b.convex.1.add (middle.pulls ρ.b.convex.1)).const_mul (sub_nonneg.2 l))).congr fun _ => by dsimp; ring

theorem Rig.eventually_thick (ρ : Rig w s) (c) (sound : IsSound w) (middle : IsMiddle w mid) : ∀ᶠ S in scales X (pencils w), IsSaturatedBaseScale w s S → ρ.Fits mid 1 S →
    ∀ᶠ i in S.l, ∀ ⦃Y : X.Over⦄ ⦃E : Y.Cx S.H⦄, Transport.IsThick E →
      |Transport.value (test w s (raw s (Pick.k c)) (spare w s) S i) E| ≤ (count w * ρ.b.B) ^ (ρ.lineTestList c).length * Transport.size (S.fits.family.h i) E := by
  refine (scales_polars (Scales.eventually_norm (k := ρ.lineTestList c) (θ := (·.θ)) ρ.b.convex.1 (zero_le_one.trans ρ.b.one_le) fun x _ => ⟨ρ.b.convex.2, x.exact⟩)).mono
    fun S norm heavy ⟨t, fits⟩ => ?_
  filter_upwards [S.lim.eventually_ge_atTop t, S.lim.eventually_ge_atTop (count w)] with i long big Y E thick
  have c0 : (0 : ℝ) < count w := Nat.cast_pos.2 (Nat.succ_pos _)
  have N0 := S.pos i
  have key := norm (F := Y.all) (S.fits.family.ample i) (((fits.add (middle.pulls ρ.b.convex.1)).add (IsConvex.const_mul S.B.2 (sub_nonneg.2 long))).congr fun _ => by dsimp; ring)
    (Scales.thick_on_majorant_of_thick thick) (fun _ => False.elim) (S.N i / count w) ((one_le_div c0).2 big)
    fun _ _ => (IsConvex.add S.U.2 ((ρ.under heavy).const_mul (div_pos N0 c0).le)).congr fun _ => by dsimp; field_simp; ring
  rw [ρ.test_eq c sound, mul_pow, mul_assoc]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left key (by positivity))
  rw [← mul_assoc, ← mul_pow, mul_div_cancel₀ _ c0.ne', ← abs_of_pos (pow_pos N0 _), ← abs_mul]; rfl

set_option maxHeartbeats 800000 in
theorem HasParts.hasPoints (h : HasParts w mid) (sound : IsSound w) (whole : IsWhole w mid) : HasPoints w mid := by
  obtain ⟨β, null, far⟩ := h
  have middle := whole.toIsMiddle
  obtain ⟨U, cU, A, one, k⟩ := exists_points sound middle β
  have price1 := price_one_le_frameConstant d
  have big : A ≤ 1160 * price d ^ 11 * A := le_mul_of_one_le_left (zero_le_one.trans one) (by grw [← price1]; norm_num)
  have A0 := zero_le_one.trans (one.trans big)
  refine ⟨U, cU, _, one_le_mul_of_one_le_of_one_le (Family.one_le_singleCutConstant (d := d)) (one.trans big), fun s => .limit middle A0 le_rfl fun a pos => ⟨a, (zero_add a).ge, fun ρ c x true => ?_⟩,
    β.e, (far.and (eventually_ge_atTop 0)).mono fun s ⟨h, _⟩ => ?_⟩
  swap
  · have pos : 0 ≤ (s : ℝ) ^ β.e * primeClassSize w s := by unfold primeClassSize; positivity
    refine .limit middle A0 pos fun _ e => ⟨_, le_add_of_nonneg_right e.le, fun ρ c x true => ?_⟩
    replace pos := add_nonneg pos (error_nonneg (ρ.lineTestList c).length x)
    filter_upwards [k pos Set.finite_empty (fun _ => False.elim) (Φ := 0) le_rfl (.inl rfl) ((add_zero β.U).symm ▸ h ρ c true)] with S k fixed heavy _ fits W m le
    obtain ⟨_, -, on⟩ := (k fixed heavy (fits.less middle big) W m le).exists
    exact on.mono (mul_le_mul_of_nonneg_right big pos) fun _ => (Set.image_empty _).le
  choose L cover Φ contracts each using fun n : ℕ => null s ρ c a pos (1 / (n + 1)) (by positivity)
  replace pos := add_nonneg pos.le (error_nonneg (ρ.lineTestList c).length x)
  filter_upwards [eventually_countable_forall.2 fun n => (L n).finite_toSet.eventually_all.2 fun u m => k pos (Set.finite_singleton u) (forall_eq.2 ((cover n).1 u m))
      (contracts n u m).nonneg (.inr ⟨u, rfl, (contracts n u m).apart⟩) (each n u m true),
    scales_polars (deep_of_parts (u := majorant ∘ mid) whole.hasTheta (pencils_nonneg w) (convex_pencils w) (Tests.Space.mem_div (Y := convex P) (middle.pulls Divisors.majorant_mem))
      (fun _ => (Divisors.majorant_pos _).le) fun n => (cover n).mono whole.less le_rfl), ρ.eventually_thick c sound middle,
    scales_base (.of_mem (show pencils w ∈ X.lows (pencils w) from ⟨convex_pencils w, pencils_nonneg w, 1, zero_le_one, .of_nonneg (by simp)⟩))]
    with S parts cut norm base fixed heavy small fits W mW inside
  obtain ⟨y, y0, dom⟩ := (Family.eventually_dom (F := S.fits.family) (S.posPart mW) (half_pos (slight_pos d))).exists
  have W0 := smul_nonneg y0.le (posPart_nonneg W)
  have more {u} (h : S.fits.family.Small fun _ => {u}) : S.fits.family.Small fun i => {u, S.N i • y • W⁺} := fun i z m =>
    h.add W0 (dom.mono (half_le_self (slight_pos d).le)) i z (Or.symm m)
  have := ρ.b.one_le
  refine ⟨y, y0, Family.mono (cut rfl heavy.countable base (a := 2 * price d ^ 3 * (A * (a + error (ρ.lineTestList c).length x))) (more small) (by positivity) (by positivity)
    (norm heavy (fits.less middle (one.trans big))) fun n u m => (parts n u m fixed heavy (fits.less middle big) W mW inside).mono fun z h => ?_) (le_of_eq (by ring))
    fun _ => (Set.pair_comm ..).le⟩
  rw [Set.image_singleton] at h
  exact ⟨more h.1, Family.mono (F := S.fits.family) (Family.Small.deep (F := S.fits.family.ray (posPart_nonneg W) (S.posPart mW)) h.1 (U := W) (c := y) h.2 (by positivity) ⟨y, rfl⟩
    W0 le_rfl dom) le_rfl fun _ => (Set.pair_comm ..).le⟩

end FormsAsCovers.Summit.Far.Short
