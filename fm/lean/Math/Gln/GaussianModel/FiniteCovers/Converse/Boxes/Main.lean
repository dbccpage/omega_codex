import Gln.GaussianModel.FiniteCovers.Converse.Boxes.ContainsTwistedReading
import Gln.GaussianModel.FiniteCovers.Converse.Tubes.Defs
import Gln.GaussianModel.FiniteCovers.Entropy.DisjointFactors

noncomputable section
namespace FiniteCoverTheory.Converse.Boxes
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions MeasureTheory Set Filter Topology Real Entropy

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {S : Scene L Z} {K : Coords S.T.galois S.T.InClass} {X : CoverModelData K}

theorem exists_stepwise {E : Type*} [PseudoMetricSpace E] {f : Z → E} (c : Continuous f) {A : Set Z} (k : IsCompact A) {η : ℝ} (p : 0 < η) :
    ∃ b, Stepwise b ∧ ∀ᶠ u in 𝓝 1, ∀ z ∈ A, dist (b (z * u)) (f z) ≤ η := by
  obtain ⟨U, b, -, s, l, h⟩ : ∃ (U : Set Z) (b : Z → E), Stepwise (· ∈ U) ∧ Stepwise b ∧ A ⊆ interior U ∧ ∀ z ∈ U, dist (b z) (f z) ≤ η / 2 := by
    classical
    refine k.induction_on ⟨∅, _, .const False, .const (f 1), by simp⟩ (fun _ _ l ⟨U, b, u, s, a, h⟩ => ⟨U, b, u, s, l.trans a, h⟩)
      (fun _ _ ⟨U, b, u, s, a, h⟩ ⟨V, b', v, s', a', h'⟩ => ⟨U ∪ V, _, u.map₂ v Or, u.ite s s', (union_subset_union a a').trans subset_interior_union,
        fun z m => by split_ifs with e; exacts [h z e, h' z (m.resolve_left e)]⟩) fun z _ => ?_
    obtain ⟨δ, q, d⟩ := Metric.continuous_iff.1 c z _ (half_pos p)
    obtain ⟨r, m, e⟩ := exists_null_frontier_thickening volume {z} q
    rw [Metric.thickening_singleton] at e
    exact ⟨_, nhdsWithin_le_nhds (Metric.ball_mem_nhds z m.1), _, _, .mem e, .const (f z), Metric.isOpen_ball.interior_eq.ge,
      fun y l => (dist_comm ..).trans_le (d y (lt_trans l m.2)).le⟩
  refine ⟨b, s, k.eventually_forall_of_forall_eventually fun z m => ?_⟩
  filter_upwards [(continuous_snd.mul continuous_fst).tendsto' (1, z) z (mul_one z) (mem_interior_iff_mem_nhds.1 (l m)),
    (Continuous.tendsto' (f := fun x : Z × Z => dist (f (x.2 * x.1)) (f x.2)) (by fun_prop) (1, z) 0 (by simp)).toSmall _ (half_pos p)] with x u d
  grw [dist_triangle _ (f (x.2 * x.1)), h (x.2 * x.1) u, d, add_halves]

theorem isLocallyConstant_word (n) : IsLocallyConstant fun σ => word K n σ⁻¹ := (IsLocallyConstant.iff_eventually_eq _).2 fun σ =>
  (((isLocallyConstant_mod ((4 * K.m + 1) * n)).comp_continuous (K.adic.continuous.comp continuous_inv)).eventually_eq σ).mono fun τ e => by
    unfold word; rw [number_congr (a := K.adic τ⁻¹) (a' := K.adic σ⁻¹) (congrFun e)]

namespace IsTwist
variable {Ξ : ∀ n, Word K n → L.SubspaceFlag} (h : IsTwist X Ξ)
include h

theorem apart (Y : Three X) (n σ b) : ∃ (τ : Aut L) (U : Set Site), S.c.C (Aut.graph τ) ∧ On S.G.sites (Aut.graph τ) ∧
    (τ • Ξ n (word K n σ b)).In (On U ·) ∧ ∀ ζ, (τ • Y.last n ζ).In (On Uᶜ ·) := by
  obtain ⟨B, _, _, e, a, g, k⟩ := exists_register (K.primitive σ) b (show (2 * K.m + 1) * n + 2 * K.m * n = (4 * K.m + 1) * n by ring)
  obtain ⟨τ, U, c, o, -, u, v⟩ := ((X.M n).restrict (.ofEquiv e)).exists_apart
  refine ⟨τ, U, c, o, h.on τ (uniform_word n σ b) fun x => ?_, fun ζ => ?_⟩
  · rw [CoverModelData.mark, scaled, aut_smul]
    exact .smul (by simpa [Model.flag_restrict, a, word] using u.flag fun y => lead n (x * y)) (isLat_class _) _
  · obtain ⟨t, b', m⟩ := Y.c.form n ζ
    obtain ⟨f, eq⟩ := (Function.factorsThrough_iff (reading K 0 (2 * K.m) n ζ b')).1 (bits_factors b' le_rfl)
    rw [m, scaled, aut_smul, aut_smul, eq]
    refine (In.smul (fun t => On.mono ?_ (sdiff_subset_compl S.G.sites U)) (isLat_class _) _).smul (isLat_class _) _
    simpa [Model.flag_restrict, k, Function.comp_def] using v.flag (f ∘ g) t

theorem le_pair : ∀ᶠ n in atTop, ∀ {σ b y} {ε : ℝ}, y.In S.ConstW → 0 ≤ ε → (∀ u, -ε ≤ pair (X.mark n u (word K n σ b)) y) →
    -(2 * ε) ≤ pair (Ξ n (word K n σ b)) y :=
  have ⟨_, t, k⟩ := h.leans
  (t.eventually (ge_mem_nhds one_lt_two)).mono fun n l σ b _ _ c p a => le_trans (by nlinarith) (k (uniform_word n σ b) c (a ·))

theorem exists_picture [S.Laws] {b : ℕ → Z → Fin K.s → ℝ} (steps : ∀ n, Stepwise (b n))
    (near : ∀ n z, |Z.pos z| ≤ 1 → ‖b n z - K.real z⁻¹‖ ≤ (2 ^ ((4 * K.m + 1) * n))⁻¹) : ∀ᶠ B in atTop, ∀ ε > 0, ∀ᶠ n in atTop, ∃ V label,
      S.Picture (4 ^ n) B ε V ![X.twoAdicBitsFlagNoise 0 n, X.realNoisePartFlag n] (fun z => Ξ n (word K n (S.T.galois z⁻¹) (b n z))) label := by
  obtain ⟨Y⟩ : Nonempty (Three X) := inferInstance
  obtain ⟨A, a⟩ := X.modest
  obtain ⟨A', a'⟩ := h.modest
  obtain ⟨B₀, b₀⟩ := Y.a.bounded
  obtain ⟨B₁, b₁⟩ := Y.b.bounded
  obtain ⟨B₂, b₂⟩ := Y.c.bounded
  have mark {o m} (f : Family S X.q X.H o m) : ∀ᶠ B in atTop, ∀ n, IsMarking B 1 fun ζ => m n (ζ * Z.real (o n)) :=
    f.marking.elim fun B k => (eventually_ge_atTop B).mono fun _ l n => { k n with moment := fun ζ => ((k n).moment ζ).mono l }
  filter_upwards [mark Y.a.1, mark Y.b.1, mark Y.c.1, eventually_ge_atTop A, eventually_ge_atTop (A ^ 4), eventually_ge_atTop (A' ^ 4),
    eventually_ge_atTop ((A' + A) ^ 4)] with B m₀ m₁ m₂ l₀ l₁ l₂ l₃ ε p
  obtain ⟨δ, q, law⟩ := Scene.Laws.thick (S := S) X.q B ε p
  obtain ⟨t₀, law⟩ := (tendsto_cube.eventually law).choice
  obtain ⟨t, weak, same⟩ : ∃ t : ℕ → ℝ, (∀ n : ℕ, t n ∈ Icc 0 √n) ∧ ∀ᶠ n in atTop, t n = t₀ n := ⟨fun n => projIcc 0 _ (sqrt_nonneg n) (t₀ n),
    fun _ => Subtype.prop _, (law.and eventually_far).mono fun n k => by dsimp only; rw [projIcc_of_mem _ ⟨k.1.1.1, by linarith [k.1.1.2, k.2, sqrt_nonneg n]⟩]⟩
  have sum := (Y.sum weak).integral (.of_forall fun n z => (d2_le_norm_add ..).trans
    (add_le_add (b₀ ..).norm ((Flag.norm_add_le ..).trans (add_le_add (b₁ ..).norm (b₂ ..).norm))))
  have contains := Small.integral (B := max (1 - -(B₁ * A')) 0) (fun ε p => (h.contains Y near ε p).mono fun _ l => max_le l p.le) (.of_forall fun n z => by
    gcongr; exact neg_le_of_abs_le ((abs_pair_le ..).trans (mul_le_mul (b₁ ..).norm (a' ..).norm (Flag.norm_nonneg _) (b₁ 0 0 1).nonneg)))
  have adic := (Y.opposite_adic t).integral (.of_forall fun n z => (Flag.norm_add_le ..).trans (add_le_add (b₀ ..).norm (a n 0 _).2.norm))
  have real := (Y.opposite_real t).integral (.of_forall fun n z => (Flag.norm_add_le ..).trans (add_le_add (b₀ ..).norm (a n 0 _).2.norm))
  filter_upwards [law, same, eventually_far, sum δ q, contains δ q, adic δ q, real δ q, Y.a.fine, Y.b.fine, Y.c.fine, h.norm ε p, h.label p]
    with n law same far sum contains adic real f₀ f₁ f₂ norm label
  have loc := isLocallyConstant_word (K := K) n
  have cells : CellIn S.InGaussianSubspaces fun z => Ξ n (word K n (S.T.galois z⁻¹) (b n z)) := ⟨by
    simpa only [map_inv] using Stepwise.map₂ (f := fun z => word K n (S.T.galois z)⁻¹) ⟨loc.range_finite.subset (range_subset_iff.2 fun z => ⟨_, rfl⟩),
      .of_forall (loc.comp_continuous S.T.galois.continuous).eventually_eq⟩ (steps n) fun f b => Ξ n (f b), fun _ => h.inW n _ _⟩
  have one : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
  have r := weak n
  have s := span_nonneg n
  obtain ⟨V, g, c, o⟩ := law.2 (X.H n) ![Y.whole n, Y.first n, Y.last n] ![√n, span n + 3 * √n, √n] ![t n, strong n, t n] (4 ^ n) _ same
    (fun i => by fin_cases i; exacts [f₀, f₁, f₂]) ⟨fun i => by fin_cases i; exacts [m₀ n, m₁ n, m₂ n],
      fun i k => far.trans (by clear * - r s; fin_cases i <;> fin_cases k <;> simp [strong] <;> linarith [r.1, r.2]), rfl, one,
      by rw [log_pow, ← span]; change _ ≤ -(-√n - span n); linarith [sqrt_nonneg n], cells, fun _ => h.mean n _, fun _ => (a' ..).moment.mono l₂, sum, contains,
      fun _ => h.apart Y n _ _⟩
  exact ⟨V, fun σ => Ξ n (word K n σ⁻¹ 0) + X.twoAdicBitsFlagNoise 0 n, one, g, c, Fin.forall_fin_two.2 ⟨const_neg S _ _ n, const_neg S _ _ n⟩,
    Fin.forall_fin_two.2 ⟨(a n 0 _).2.moment.mono l₁, (a n 0 _).2.moment.mono l₁⟩,
    Fin.forall_fin_two.2 ⟨o _ (const_neg S _ _ n) ((a n 0 _).2.norm.trans l₀) adic, o _ (const_neg S _ _ n) ((a n 0 _).2.norm.trans l₀) real⟩, cells,
    fun _ => (a' ..).moment.mono l₂, fun _ => norm _, loc.comp fun f => Ξ n (f 0) + X.twoAdicBitsFlagNoise 0 n,
    fun _ => (h.inW n _ _).add (fun t => (const_neg S _ _ n t).2) (isLat_class _) (On.closed ..), fun _ => ((a' ..).add (a n _ _).2).moment.mono l₃,
    fun _ => by rw [add_comm]; exact (congrArg (· ^ 2) (d2_add_self ..)).trans_le (norm _), fun _ => by rw [map_inv]; exact label ..⟩

end IsTwist

theorem hasCommon [S.Laws] [S.HasTubes] (K : Coords S.T.galois S.T.InClass) : K.HasCommon S.G S.ι := by
  intro J e O unit o some small ε p
  wlog many : 0 < J generalizing J O
  · filter_upwards [this 1 {s | 0 < s.re ∧ ‖s‖ < (20 * ((1 : ℕ) + 1) : ℝ)⁻¹} ((isOpen_lt (by fun_prop) (by fun_prop)).and (isOpen_lt (by fun_prop) (by fun_prop)))
      ⟨(41⁻¹ : ℝ), by norm_num⟩ (fun _ => id) one_pos] with n ⟨M, φ, z, g, _, _, l, k⟩
    exact ⟨M, φ, z, g, _, some.some_mem, l, { k with blind := fun _ => by omega }⟩
  obtain ⟨X⟩ : Nonempty (CoverModelData K) := inferInstance
  obtain ⟨Ξ, h⟩ := X.exists_twist
  choose b steps near using fun n => exists_stepwise (K.real.continuous.comp continuous_inv) (Z.isCompact_setOf_pos_mem_Icc (-5) 5)
    (η := (2 ^ ((4 * K.m + 1) * n))⁻¹) (by positivity)
  simp only [dist_eq_norm, Function.comp, mem_ofPred_eq, ← abs_le] at near
  obtain ⟨A, a⟩ := X.modest
  obtain ⟨B, picture, big⟩ := ((h.exists_picture steps fun n z l => by
    simpa only [mul_one] using (near n).self_of_nhds z (by linarith)).and (eventually_ge_atTop (A ^ 4))).exists
  have q : 0 < ε / 3 := by positivity
  obtain ⟨δ, r, tubes⟩ := Scene.HasTubes.out (S := S) J B unit o some small _ q
  obtain ⟨C, C₀, C₁⟩ : ∃ C, C = logb 2 (2 * (2 * K.s + 4) + 5) ∧ ∀ᶠ n : ℕ in atTop, C ≤ √n := ⟨_, rfl, tendsto_root.eventually_ge_atTop _⟩
  filter_upwards [picture δ r, (tendsto_pow_atTop_atTop_of_one_lt (r := (4 : ℝ)) (by norm_num)).eventually tubes, h.le_pair, blind_eventually_neg_le_pair_scaled S.G 1 2 q, C₁]
    with n ⟨V, label, picture⟩ tubes leans blind root
  have same : ∀ᶠ u in 𝓝 1, ∀ σ ∈ univ, word K n (σ * S.T.galois u)⁻¹ = word K n σ⁻¹ := isCompact_univ.eventually_forall_of_forall_eventually fun σ _ => by
    have k := (isLocallyConstant_word (K := K) n).eventually_eq σ
    filter_upwards [(Continuous.tendsto' (f := fun x : Z × GalQ => x.2 * S.T.galois x.1) (by fun_prop) (1, σ) σ (by simp)).eventually k,
      (continuous_snd.tendsto (1, σ)).eventually k] with _ u v using u.trans v.symm
  obtain ⟨φ, z, g, step, mem, pos, zero, opp, rules, le⟩ := tubes _ _ _ _ picture _ ((near n).and same)
  have mul {a b : ℝ} (l : a ≤ b) : n * a ≤ n * b := by gcongr
  refine ⟨X.M n, fun y => n * φ (scaled n y), z, g, step, mem, pos, by simp [scaled, zero], fun u v => ?_, fun u v => ?_, fun k => ?_,
    by linarith [mul (X.noise_level_zero_eq_scaled_neg_snd n ▸ opp 0 : φ (scaled n ((X.M n).neg Prod.snd)) ≤ -1 / 2)],
    by linarith [mul (a := φ (scaled n ((X.M n).neg Prod.fst))) (opp 1)], fun {α k i} l few => ?_⟩
  · grw [← mul_sub, (rules _ _ (const_scaled S u n) (const_scaled S v n)).1, d2_scaled, mul_left_comm, ← mul_assoc (n : ℝ), ← div_eq_mul_inv, div_sqrt, mul_assoc]
  · grw [← mul_add, (rules _ _ (const_scaled S u n) (const_scaled S v n)).2, scaled_add]
  · exact le_of_eq_of_le (by ring) (mul (le 0 many _ _ (const_flag S _ k n) ((a n 0 k).1.moment.mono big) fun _ _ _ _ _ =>
      leans (const_flag S _ k n) q.le fun _ => by grw [CoverModelData.mark, pair_scaled, ← Model.pair_flag_nonneg]; simpa using q.le))
  refine le_of_eq_of_le (by ring) (mul (le i l _ _ (const_neg S _ k n) ((a n 0 k).2.moment.mono big) fun s x y u ⟨m, e⟩ =>
    leans (const_neg S _ k n) q.le fun c => blind _ (ent_lead_le ..) ?_))
  rw [map_inv, map_mul _ _ u, e _ trivial, ← map_inv]
  set x₀ := z * (g * S.ι (expUnit (i * step + s)) * g⁻¹)
  refine (given_triangle ..).trans ((add_le_add (le_trans (le_trans ?_ (given_near (word_le K.m n) (K.adic (S.T.galois x₀⁻¹)) (m x₀ ?_))) (C₀ ▸ root))
    (few s x y)).trans (two_mul _).ge)
  · exact given_mono (fun _ _ _ e => by simp only [word, top, e]) .rfl
  · have : ‖i * step‖ ≤ 1 := by
      grw [norm_mul, Complex.norm_natCast, (small _ mem).2.le, l.le]
      exact mul_inv_le_one_of_le₀ (by linarith [J.cast_nonneg (α := ℝ)]) (by positivity)
    simp only [x₀, Z.pos_mul, Z.pos_inv, add_neg_cancel_comm, S.pos_ι, coe_expUnit, Complex.norm_exp, log_pow, log_exp]
    grw [abs_add_le, pos, abs_mul, Complex.abs_re_le_norm, _root_.norm_add_le, this, x]; norm_num

end FiniteCoverTheory.Converse.Boxes
