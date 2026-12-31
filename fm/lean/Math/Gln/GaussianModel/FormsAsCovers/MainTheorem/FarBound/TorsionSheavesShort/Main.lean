import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.FibresOverInfinity
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.Factors.StrictTransform

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Short
open Filter Topology Main Fibres Summit.Boundary Layers Joint
open Real (exp exp_pos)
open Layers.Family (singleCutConstant one_le_singleCutConstant)
open Grand (frank)
open Grand.Limit (Divisors IsConvex majorant)

variable {G : Given} {C : Choices G} {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {w : FactorWithLines C.pr C.total X} {s : ℝ}
  {mid : P → P} {P' : Type} [Divisors P'] {d' : ℕ} [NeZero d'] {X' : Summit.Model P' d'} {w' : FactorWithLines C.pr C.total X'} {σ : P → P'} {mid' : P' → P'}

theorem tendsto_error (B : ℝ) (m n j : ℕ) : Tendsto (fun s : ℝ => ((2 * exp (s ^ 2)) ^ m * B) ^ n * exp (-(depth s - j : ℕ) / 4) * exp s) atTop (𝓝 0) := by
  have top : Tendsto (fun s : ℝ => s ^ 2 * (-(s / 192) + (m * n + 1)) + (j + 1) / 4) atTop atBot := tendsto_atBot_add_const_right _ _ <|
    (tendsto_pow_atTop two_ne_zero).atTop_mul_atBot₀ (tendsto_atBot_add_const_right _ _ (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const (by simp))))
  have lim : Tendsto (fun s : ℝ => n * (m * s ^ 2) + -(depth s - j : ℕ) / 4 + s) atTop atBot := tendsto_atBot_mono' _ ((eventually_ge_atTop 1).mono fun s one => by
    have a : (depth s : ℝ) ≤ (depth s - j : ℕ) + j := mod_cast le_tsub_add
    have b : _ < (depth s + 1 : ℝ) := (Real.pow_div_factorial_le_exp (s / 2) (by linarith) 3).trans_lt (Nat.lt_floor_add_one _)
    rw [show (Nat.factorial 3 : ℝ) = 6 by norm_num [Nat.factorial]] at b
    dsimp only; nlinarith only [a, b, one]) top
  refine (mul_zero ((2 ^ m * B) ^ n) ▸ (Real.tendsto_exp_atBot.comp lim).const_mul _).congr fun s => ?_
  simp only [Function.comp_apply, Real.exp_add, Real.exp_nat_mul, mul_pow]; ring

omit [NeZero d] in
variable (w) in
theorem eventually_depthError_le {B δ : ℝ} (one : 1 ≤ B) (pos : 0 < δ) (j) :
    ∀ᶠ s : ℚ in atTop, ∃ l, l + j = depth s ∧ (4 ≤ l ∧ normAt G B s * (2 * exp (-l / 4)) ≤ 1) ∧ depthError w (normAt G B s) l ≤ δ * exp (-s) := by
  have deep : Tendsto depth atTop atTop := tendsto_nat_floor_atTop.comp (Real.tendsto_exp_atTop.comp (tendsto_id.atTop_div_const two_pos))
  have lim : Tendsto (fun s : ℚ => (s : ℝ)) atTop atTop := tendsto_ratCast_atTop_iff.2 tendsto_id
  filter_upwards [lim.eventually (deep.eventually_ge_atTop (j + 4)), lim.eventually_ge_atTop 0, lim.eventually ((tendsto_error B (frank G.n - 1 + 1) 1 j).eventually_le_const one_half_pos),
    lim.eventually (((tendsto_error B (frank G.n - 1 + 1) (count w + 1) j).const_mul ((count w + 1) * (2 : ℝ) ^ count w * 2 : ℝ)).eventually_le_const (u := δ) (by simpa))]
    with s deep s0 first second
  have K1 := one_le_normAt G one s
  rw [← normAt] at first second
  generalize normAt G B s = K at *
  refine ⟨depth s - j, by omega, ⟨by omega, by linarith [(le_mul_of_one_le_right (by positivity) (Real.one_le_exp s0)).trans first]⟩, ?_⟩
  rw [depthError, Real.exp_neg s, le_mul_inv_iff₀ (exp_pos _)]
  grw [← second, show count w + K ≤ (count w + 1) * K by nlinarith [(count w).cast_nonneg (α := ℝ)]]; exact le_of_eq (by ring)

omit [NeZero d] in
variable (w) in
theorem eventually_deeper (K A : ℝ) {ε : ℝ} (pos : 0 < ε) (j n : ℕ) :
    ∀ᶠ i : ℕ in atTop, ∃ l, l + j = i ∧ (4 ≤ l ∧ K * (2 * exp (-l / 4)) ≤ 1) ∧ A * depthError w K l ≤ ε / (i + 1) ^ n := by
  have lim (n : ℕ) (A : ℝ) : Tendsto (fun l : ℕ => A * (2 * exp (-l / 4)) * (↑(l + j) + 1) ^ n) atTop (𝓝 0) := by
    refine (mul_zero (A * 2 * 4 ^ n * exp ((j + 1) / 4)) ▸ ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp
      ((tendsto_atTop_add_const_right _ (j + 1 : ℝ) tendsto_natCast_atTop_atTop).atTop_div_const four_pos)).const_mul _).congr fun l => ?_
    rw [show (-l / 4 : ℝ) = (j + 1) / 4 + -((l + (j + 1)) / 4) by ring, Real.exp_add]; simp [div_pow, add_assoc]; field_simp
  rw [← map_add_atTop_eq_nat j, eventually_map]
  filter_upwards [eventually_ge_atTop 4, (lim 0 K).eventually_le_const one_pos, (lim n (A * ((count w + K) * (2 * K) ^ count w))).eventually_le_const pos] with l four first second
  exact ⟨l, rfl, ⟨four, by simpa using first⟩, (le_div_iff₀ (by positivity)).2 (by unfold depthError; linarith only [second])⟩

variable (w) in
def HasTorsion : Prop := ∃ U, IsConvex U ∧ ∃ j, ∃ B ≥ 1, ∃ A > 0, ∀ (s : ℚ) M, AtDepth w U j B A s {majorant} (fibres w M) 0 ∧
  ∀ᶠ S in scales X (pencils w), IsConvex (S.U.1 - U) → IsSaturatedBaseScale w s S → ∀ (c : Pick w) ⦃b⦄ (f : S.Fits b), ∀ ε > 0, ∀ᶠ j : ℕ in atTop,
    f.family.HasDeepNormOnLayer (test w s (raw s c.k) (spare w s).tail S) (fun _ => {majorant}) (core w s (spare w s).tail j ⊓ fibres w M) (ε / (j + 1) ^ 3)

theorem Omits.hasTorsion (o : Omits w w' σ) (sound : IsSound w) (sound' : IsSound w') (middle : IsMiddle w mid) (middle' : IsMiddle w' mid')
    (same : (majorant ∘ mid') ∘ σ = majorant ∘ mid) (h : HasPoints w mid) (h' : HasPoints w' mid') : HasTorsion w := by
  obtain ⟨⟨U, cU, j, B, one, A, pos, h⟩, U', cU', j', B', one', A', pos', h'⟩ := And.intro (h.boundary sound middle) (h'.boundary sound' middle')
  obtain ⟨V, cV, join⟩ := middle.exists_join sound
  have := one_le_singleCutConstant (d := d)
  have both {S : Scale X} (k : IsConvex (S.U.1 - (U + V))) : IsConvex (S.U.1 - U) ∧ IsConvex (S.U.1 - V) :=
    ⟨(k.add cV).congr fun _ => by dsimp; ring, (k.add cU).congr fun _ => by dsimp; ring⟩
  refine ⟨U + V, cU.add cV, j, B, one, singleCutConstant d * A, by positivity, fun s M => ⟨?_, ?_⟩⟩
  · filter_upwards [h s M, eventually_stocks sound s, eventually_countable_forall.2 fun c => join s c _ fun _ => id] with S h has join fixed heavy c l late
    have := error_pos_of_one_le w (one_le_normAt G one s) l
    rw [mul_assoc]
    exact join c (both fixed).2 heavy S.fits _ (S.fits.family.inf_mem (has.core (fun _ => id) _) (has.fibres M)) _ (by positivity) 1 one_pos
      (by simpa only [Nat.cast_one, inv_one, one_smul] using h (both fixed).1 heavy c l late)
  filter_upwards [eventually_stocks sound s, eventually_countable_forall.2 fun c => join s c _ (List.tail_subset _), eventually_countable_forall.2 <|
    o.eventually_on sound sound' (M := majorant ∘ mid') (p := fun W a => ∃ l : ℕ, (4 ≤ l ∧ normAt G B' s * (2 * exp (-l / 4)) ≤ 1) ∧
      W = core w' s (spare w' s) (l + j') ⊓ fibres w' M ∧ a = A' * (0 + depthError w' (normAt G B' s) l)) cU' (middle'.pulls Divisors.majorant_mem)
      (fun q => (Divisors.majorant_pos (mid' q)).le) (Eventually.mono (h' s M) fun _ h fixed heavy c _ _ ⟨l, late, x, y⟩ => x ▸ y ▸ h fixed heavy c l late)]
    with S has join push fixed heavy c b f ε ε0
  obtain ⟨T, T0, n, n0, push⟩ := push c heavy.countable f
  filter_upwards [eventually_deeper w' (normAt G B' s) (singleCutConstant d * T * A') ε0 j' 3]
  rintro _ ⟨l, rfl, late, le⟩
  have := error_pos_of_one_le w' (one_le_normAt G one' s) l
  have mem := S.fits.family.inf_mem (has.core (List.tail_subset _) (l + j')) (has.fibres M)
  specialize push ⟨l, late, rfl, rfl⟩ (by positivity)
  rw [o.core_eq, same] at push
  exact (join c (both fixed).2 heavy f _ mem _ (by positivity) n n0 (push mem)).mono (by linarith only [le])

theorem HasTorsion.bound (h : HasTorsion w) : HasTorsionBound w := by
  obtain ⟨U, cU, j, B, one, A, pos, h⟩ := h
  refine (eventually_scaleFilter_iff w).2 ⟨U, cU, (eventually_depthError_le w one (inv_pos.2 pos) j).mono fun s ⟨l, e, late, le⟩ => ?_⟩
  filter_upwards [eventually_countable_forall.2 fun M => Eventually.and (h s M).1 (h s M).2] with S h fixed heavy k eq M
  exact ⟨e ▸ ((h M).1 fixed heavy ⟨k, eq⟩ l late).mono (by grw [le, zero_add, mul_inv_cancel_left₀ pos.ne']), fun _ f ε p => ((h M).2 fixed heavy ⟨k, eq⟩ f ε p).frequently⟩

open Lines Layers.Family in
open _root_.FormsAsCovers.Summit.Near (lifted) in
theorem on_normalised {s a : ℝ} {S : Scale X} {l D W} (a0 : 0 ≤ a) (small : S.fits.family.Small D) (mem : W ∈ S.base)
    (all : ∀ k, k.map Prod.fst = w.l → S.fits.family.HasDeepNormOnLayer (test w s (raw s k) l S) D W (a * primeClassSize w s)) :
    S.fits.family.HasDeepNormOnLayer (test w s ((C.bandData.plan w.σ w.l w.spare).classes s) l S) D W (2 ^ w.l.length * a) := by
  obtain ⟨T, linear, eq⟩ : ∃ T : DegreeFunctionEnd S.H → S.fits.family.Tests, (∀ (x y : ℝ) Φ Ψ, T (x • Φ + y • Ψ) = x • T Φ + y • T Ψ) ∧
      ∀ k, k.length = w.l.length → test w s k l S = T (lifts (placeClassProfile w s) d S.H k) := by
    refine ⟨fun Φ i => S.N i ^ (l.length + w.l.length) • (.proj 0 ∘ₗ Fibres.derive S.H (Tests.Cox.const d 0) (Fibres.points l) ∘ₗ Φ),
      fun x y Φ Ψ => funext fun i => LinearMap.ext fun f => ?_, fun k e => by rw [← e]; rfl⟩
    simp; ring
  rw [eq _ (by simp [classes_eq]), classes_eq, lifts, List.map_map]
  refine (expand (p := fun Φ a => 0 ≤ a ∧ S.fits.family.HasDeepNormOnLayer (T Φ) D W a) (g := fun x => exp ((frank G.n - 1) / 2 * -s) • lifted (hilbertTest S.H d
    ((C.classes.far.ζ x.2).pull fun q => (place s x.1.1 q).1) (Exact.point (placeClassProfile w s) (exp s • fun q => (x.1.1 q).2)))) w.l (fun i => ?_)
    (fun Φ Ψ a x y hx hy h k => ⟨mul_nonneg zero_le_two h.1, ?_⟩) fun k e => ⟨a0, ?_⟩).2
  · obtain ⟨x, y, le, mix⟩ := C.classes.mix i.2 s
    have one {z : ℝ} (l : |z| ≤ exp ((frank G.n - 1) / 2 * -s)) : |z / exp ((frank G.n - 1) / 2 * -s)| ≤ 1 := by rwa [abs_div, Real.abs_exp, div_le_one (exp_pos _)]
    refine ⟨_, _, one (max_le_iff.1 le).1, one (max_le_iff.1 le).2, ?_⟩
    simp only [smul_smul, div_mul_cancel₀ _ (exp_pos _).ne']
    dsimp only [Function.comp]
    rw [← lifted_linear, show C.bandData.ζ i.2 s = _ from mix]
    simp only [Exact.Class.pull_add, Exact.Class.pull_smul, Exact.Class.pull_pull]; rfl
  · have less {t} {x : ℝ} (l : |x| ≤ 1) (k : S.fits.family.HasDeepNormOnLayer t D W a) : S.fits.family.HasDeepNormOnLayer (x • t) D W a :=
      k.imp fun _ => .imp_right fun k => mono (smul k x) (mul_le_of_le_one_left h.1 l)
    rw [linear, two_mul]; exact (less hx h.2).add (less hy k.2) small mem
  obtain ⟨x, x0, h⟩ := all k e
  rw [eq _ (by simp [raw, ← e]), raw, lifts, List.map_map] at h
  have scalar (x : ℝ) (Φ) : T (x • Φ) = x • T Φ := by simpa only [zero_smul, add_zero] using linear x 0 Φ Φ
  have prod {ι : Type} (x : ℝ) (f : ι → DegreeFunctionEnd S.H) (k : List ι) : (k.map fun i => x • f i).prod = x ^ k.length • (k.map f).prod := by
    induction k <;> simp [*, pow_succ, smul_smul]
  rw [prod, scalar]
  refine ⟨x, x0, mono (smul h _) (le_of_eq ?_)⟩
  rw [abs_of_pos (by positivity), primeClassSize, ← e, List.length_map, mul_left_comm, ← mul_pow, ← Real.exp_add]; simp

theorem exists_infinite (sound : IsSound w) (middle : IsMiddle w mid) (h : HasPoints w mid) : ∃ e : ℕ, ∀ᶠ x in heavy w, letI s : ℝ := x.1
    x.2.fits.family.HasDeepNormOnLayer (test w s ((C.bandData.plan w.σ w.l w.spare).classes s) (spare w s) x.2) (fun _ => ∅) (core w s (spare w s) (depth s) ⊓ C.fast ∘ w.σ) (s ^ e) := by
  obtain ⟨U, cU, j, B, one, A, pos, e, h⟩ := h.infinite sound middle
  refine ⟨e + 1, (eventually_scaleFilter_iff w).2 ⟨U, cU, ?_⟩⟩
  filter_upwards [h, eventually_depthError_le w one one_pos j, Eventually.ratCast_atTop ((eventually_ge_atTop (1 : ℝ)).and (eventually_ge_atTop (2 ^ w.l.length * (2 * A))))]
    with s h ⟨l, eq, late, le⟩ ⟨s1, large⟩
  filter_upwards [h, eventually_stocks sound s] with S h has fixed heavy
  have big : 1 ≤ (s : ℝ) ^ e * primeClassSize w s := one_le_mul_of_one_le_of_one_le (one_le_pow₀ s1)
    (one_le_pow₀ (Real.one_le_exp (by nlinarith only [s1, show (3 : ℝ) ≤ frank G.n from mod_cast G.rank])))
  refine eq ▸ (on_normalised (a := 2 * A * s ^ e) (by positivity) (fun _ _ => False.elim) (S.fits.family.inf_mem (has.core (fun _ => id) _) has.fast)
    fun k eq => (h fixed heavy ⟨k, eq⟩ l late).mono ?_).mono (by rw [← mul_assoc, pow_succ' _ e]; gcongr)
  grw [le, (Real.exp_le_one_iff.2 (by linarith)).trans big]; exact le_of_eq (by ring)

end FormsAsCovers.Summit.Far.Short
