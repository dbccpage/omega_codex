import Gln.GaussianModel.FiniteCovers.Converse.Boxes.RandomMarkings
import Gln.GaussianModel.FiniteCovers.Converse.Boxes.LeadingBits
import Gln.GaussianModel.FiniteCovers.Converse.DigitRamps.Defs

noncomputable section
namespace FiniteCoverTheory.Converse.Boxes
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions MeasureTheory Set Filter Topology Real Entropy

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {S : Scene L Z} {K : Coords S.T.galois S.T.InClass}

variable (K) in
structure CoverModelData where
  Z' : Flow
  [linear : Linear Z']
  q : Onto Z Z'
  C : ℝ
  nonneg : 0 ≤ C
  size (ζ) : ‖K.real ζ‖ ≤ C * exp (K.m * max (Z.pos ζ) 0)
  lipschitz (ζ) {u} : dist (q u) 1 ≤ 1 → ‖K.real (ζ * u) - K.real ζ‖ ≤ C * exp (K.m * max (Z.pos ζ) 0) * dist (q u) 1
  H : ℕ → Subgroup GalQ
  tame : ∀ᶠ n : ℕ in atTop, Tame (n ^ 3 : ℕ) (H n)
  level (n σ) : ∀ τ ∈ H n, Cong ((4 * K.m + 1) * n) (K.adic (σ * τ)) (K.adic σ)
  M (n) : Model S.G (K.Ω n)

attribute [instance] CoverModelData.linear

theorem eventually_cast (a : ℝ) : ∀ᶠ n : ℕ in atTop, a ≤ n := tendsto_natCast_atTop_atTop.eventually_ge_atTop a

instance : Nonempty (CoverModelData K) := by
  obtain ⟨Z', _, q, C, h⟩ := K.lie
  obtain ⟨A, k⟩ := K.level
  choose H a b using k
  refine ⟨Z', q, C, by simpa using (_root_.norm_nonneg _).trans (h 1).1, fun _ => (h _).1, fun _ => (h _).2 _, fun n => H _, ?_, fun n => b _,
    fun _ => Classical.arbitrary _⟩
  filter_upwards [eventually_cast A, eventually_cast (4 * K.m + 2), eventually_cast 1] with n x y z
  obtain ⟨E, _, g, e, u, v⟩ := a ((4 * K.m + 1) * n)
  have : A * (((4 * K.m + 1) * n : ℕ) + 1) ≤ (n ^ 3 : ℕ) := by push_cast; rw [pow_three]; gcongr; nlinarith
  exact ⟨E, ‹_›, g, e, u.trans this, fun p l => v p (this.trans_lt l)⟩

def reading (K : Coords S.T.galois S.T.InClass) (lo hi n : ℕ) (ζ : Z) (b : Fin K.s → ℝ) (v : K.Ω n) : ℕ :=
  bits (lo * n) (hi * n) (number (K.adic (S.T.galois ζ)) b v)

structure IsBox (X : CoverModelData K) (lo hi : ℕ) (o : ℕ → ℝ) (m : ℕ → Z → L.SubspaceFlag) : Prop extends Family S X.q X.H o m where
  norm {ξ} (t) : (∀ n : ℕ, √n ≤ ξ n + o n) → Small (most ξ) fun x => ‖avg S m t x‖ ^ 2 - K.s * (hi - lo)
  total {ξ} (t) : (∀ n : ℕ, √n ≤ ξ n + o n) → Small (most ξ) fun x => K.s * (hi - lo) - pair (avg S m t x) (scaled x.1 ((X.M x.1).total 1))
  blind (A : ℝ) : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ (t z) {α : Type} (k : K.Ω n → α), √n ≤ Z.pos z + 1 + o n →
    (∀ p θ b, S.T.InClass p θ → |Z.pos (θ * z⁻¹) - o n| ≤ 1 → ‖b - K.real (θ * z⁻¹)‖ ≤ (2 ^ ((4 * K.m + 1) * n))⁻¹ →
      given (reading K lo hi n (θ * z⁻¹) b) k ≤ A * √n) → -ε ≤ pair (S.T.avg (m n) t z) (scaled n ((X.M n).neg k))
  form (n ζ) : ∃ (c : ℝ) (b : _), m n ζ = c • scaled n ((X.M n).flag (reading K lo hi n ζ b))

variable {o ξ : ℕ → ℝ} {lo hi : ℕ}

theorem tendsto_total (w) (l : ∀ n : ℕ, √n ≤ ξ n + o n) : Tendsto (fun x => S.T.total (offsetWeight S w (o x.1)) x.2) (most ξ) (𝓝 (∫ ζ, offsetWeight S w 0 ζ)) :=
  Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε p => by
    filter_upwards [tendsto_mostly.eventually (eventually_total S w p), most_mem] with x h m using h _ _ (by linarith [l x.1, m.1])

variable (S) in
theorem exists_weight {U : Set GalQ} (c : IsClopen U) (n : U.Nonempty) : ∃ w : C(GalQ, ℝ), 0 ≤ w ∧ (∀ σ ∉ U, w σ = 0) ∧
    (∀ σ τ, (σ ∈ U ↔ τ ∈ U) → w σ = w τ) ∧ ∫ ζ, offsetWeight S w 0 ζ = 1 := by
  classical
  let w : C(GalQ, ℝ) := ⟨U.indicator 1, c.continuous_indicator continuous_const⟩
  have p : 0 ≤ w := indicator_nonneg fun _ _ => zero_le_one
  have q := integral_offsetWeight_pos S p (σ := n.some) (by simp [w, n.some_mem])
  refine ⟨(∫ ζ, offsetWeight S w 0 ζ)⁻¹ • w, fun _ => mul_nonneg (by positivity) (p _), fun _ m => by simp [w, m], fun _ _ e => by simp [w, indicator_apply, e], ?_⟩
  refine .trans ?_ (inv_mul_cancel₀ q.ne')
  rw [← integral_const_mul]; exact congrArg _ (funext fun _ => mul_left_comm ..)

theorem norm_marks_le {Ω : Type} [Fintype Ω] (M : Model S.G Ω) {k : Z → Ω → ℕ} (mk : Measurable k) {s n : ℕ} {w : Fin s → C(GalQ, ℝ)} (p : ∀ i, 0 ≤ w i)
    {U : Fin s → Set GalQ} (u : ∀ i, IsOpen (U i)) (zero : ∀ i, ∀ σ ∉ U i, w i σ = 0) (apart : ∀ i j, ∀ σ ∈ U i, σ ∈ U j → i = j) {ϱ : L.SubspaceFlag} {y : Fin s → L.SubspaceFlag}
    (stair : ∀ t ≥ (0 : ℝ), IsOrthogonalStaircase (t • ϱ) y) {d c : ℝ} (d₀ : 0 < d) (n₀ : 0 < n)
    (h : ∀ i ζ, S.T.galois ζ ∈ U i → d2 (ϱ + M.flag (k ζ)) (ϱ + √(d * n) • y i) ≤ c) (o t z) : ‖S.T.avg (marks S M n (∑ i, w i) o k) t z‖ ≤
      √(∑ i, (√d * S.T.total (offsetWeight S (w i) o) z) ^ 2) + (√d * √n)⁻¹ * c * (√d * S.T.total (offsetWeight S (∑ i, w i) o) z) := by
  have pos : 0 < √d * √n := by positivity
  have q (ζ) := mul_nonneg (sqrt_nonneg d) (offsetWeight_nonneg S (Finset.sum_nonneg (s := .univ) fun i _ => p i) o ζ)
  have b := S.T.avg_bessel (m := fun ζ => (√d)⁻¹ • scaled n (M.flag (k ζ))) (δ := (√d * √n)⁻¹ * c) ((bddFlags_flag S _ mk n).smul (.const _))
    ((confined_tentFunction ..).mul_left (.const _)) t z q (fun _ => neutral_of_const S ((const_flag S _ _ _).smul S.isLat _))
    (stair _ (inv_nonneg.2 pos.le)) (fun i => ((u i).preimage (map_continuous S.T.galois)).measurableSet)
    (fun ζ h => by contrapose! h; simp [offsetWeight, zero _ _ (h _)]) fun i ζ m => by
      grw [← h i ζ m, ← d2_smul _ _ (by positivity), Flag.smul_add, Flag.smul_add, scaled, Flag.smul_smul, Flag.smul_smul]
      · rw [sqrt_mul d₀.le, inv_mul_cancel₀ pos.ne', Flag.one_smul, mul_inv]
      all_goals positivity
  have e (i) : (S.T.galois ⁻¹' U i).indicator (fun ζ => √d * offsetWeight S (∑ i, w i) o ζ) = fun ζ => √d * offsetWeight S (w i) o ζ := funext fun ζ => by
    by_cases m : S.T.galois ζ ∈ U i
    · simp [m, offsetWeight, Fintype.sum_eq_single (f := (w · (S.T.galois ζ))) i fun j n => zero j _ fun h => n (apart _ _ _ h m)]
    · simp [m, offsetWeight, zero i _ m]
  simp only [e, S.T.total_const_mul, Flag.smul_smul _ (q _) (inv_nonneg.2 (sqrt_nonneg d)), mul_right_comm √d _ (√d)⁻¹,
    mul_inv_cancel₀ (sqrt_pos.2 d₀).ne', one_mul] at b
  exact b

namespace CoverModelData
variable (X : CoverModelData K)

theorem exists_round (l : ∀ n, o n ≤ 9 * n) : ∃ r : ℕ → Z → Fin K.s → ℤ, (∀ n, Measurable (r n)) ∧
    (∀ n ζ, ‖(fun i => (r n ζ i : ℝ) / 2 ^ ((4 * K.m + 1) * n)) - K.real ζ‖ ≤ (2 ^ ((4 * K.m + 1) * n))⁻¹) ∧
    ∀ᶠ n : ℕ in atTop, ∃ E, MeasurableSet E ∧ volume E ≤ .ofReal (exp (-n ^ 2)) ∧ ∀ ζ ∉ E, |Z.pos ζ - o n| ≤ 1 →
      ∀ u, dist (X.q u) 1 ≤ exp (-n ^ 3) → r n (ζ * u) = r n ζ := by
  choose r m d E e v s using fun n : ℕ => exists_grid volume (f := fun ζ i => 2 ^ ((4 * K.m + 1) * n) * K.real ζ i) (by fun_prop)
    (A := Z.pos ⁻¹' Metric.closedBall (o n) 1) (measurableSet_closedBall.preimage (by fun_prop)) (K := ⌈exp (2 * n ^ 2)⌉₊) (by positivity)
  refine ⟨r, m, fun n ζ => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_, ?_⟩
  · grw [Pi.sub_apply, div_sub' (by positivity), norm_div, norm_eq_abs, d]; simp
  filter_upwards [eventually_cast (2 * K.s), eventually_cast (4 * X.C), eventually_cast (14 * K.m + 4), eventually_cast 1] with n a b c one
  refine ⟨E n, e n, ?_, fun ζ z m u near => s n ζ z m _ fun i => ?_⟩
  · refine (ENNReal.mul_le_mul_iff_right (Nat.cast_ne_zero.2 (by positivity)) (by simp)).1 ((v n).trans ?_)
    rw [Z.volume_preimage_pos measurableSet_closedBall, Real.volume_closedBall]
    simp only [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    grw [← Nat.le_ceil (exp _), ← exp_add, ← add_one_le_exp]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  have := X.nonneg
  have pos : max (Z.pos ζ) 0 ≤ 10 * n := max_le (by linarith [le_of_abs_le m, l n]) (by positivity)
  rw [← mul_sub, abs_mul, le_div_iff₀ (by positivity), abs_of_pos (by positivity)]
  grw [show |K.real (ζ * u) i - K.real ζ i| ≤ _ from norm_le_pi_norm (K.real (ζ * u) - K.real ζ) i, X.lipschitz ζ (near.trans (by simp)), near, pos,
    Nat.ceil_le_two_mul (le_trans (by norm_num) (one_le_exp (by positivity))), show X.C ≤ exp n / 4 by linarith [add_one_le_exp n],
    show (2 : ℝ) ^ ((4 * K.m + 1) * n) ≤ exp 1 ^ _ from pow_le_pow_left₀ zero_le_two (by linarith [add_one_le_exp 1]) _, ← exp_nat_mul]
  have : exp (((4 * K.m + 1) * n : ℕ) * 1 + n + K.m * (10 * n) + -n ^ 3 + 2 * n ^ 2) ≤ 1 := exp_le_one_iff.2 (by
    push_cast; nlinarith [mul_le_mul_of_nonneg_left c (sq_nonneg (n : ℝ)), mul_le_mul_of_nonneg_left (le_self_pow₀ one two_ne_zero) K.m.cast_nonneg])
  simp only [exp_add] at this; linarith

theorem exists_reading_locally_invariant (l : ∀ n, o n ≤ 9 * n) (lo hi) : ∃ k : ∀ n, Z → K.Ω n → ℕ, (∀ n, Measurable (k n)) ∧
    (∀ n ζ, ∃ b, ‖b - K.real ζ‖ ≤ (2 ^ ((4 * K.m + 1) * n))⁻¹ ∧ k n ζ = reading K lo hi n ζ b) ∧
    ∀ᶠ n : ℕ in atTop, ∃ E, MeasurableSet E ∧ volume E ≤ .ofReal (exp (-n ^ 2)) ∧ ∀ ζ ∉ E, |Z.pos ζ - o n| ≤ 1 →
      ∀ u, dist (X.q u) 1 ≤ exp (-n ^ 3) → S.T.galois u ∈ X.H n → k n (ζ * u) = k n ζ := by
  obtain ⟨r, meas, near, steady⟩ := X.exists_round l
  refine ⟨fun n ζ => reading K lo hi n ζ fun i => r n ζ i / 2 ^ ((4 * K.m + 1) * n), fun n => ?_, fun n ζ => ⟨_, near n ζ, rfl⟩,
    steady.mono fun n => Exists.imp fun E h => ⟨h.1, h.2.1, fun ζ a b u d e => ?_⟩⟩
  · have key (N) (F : (Fin K.s → ZMod (2 ^ N)) → (Fin K.s → ℤ) → K.Ω n → ℕ) : Measurable fun ζ => F (fun j => (K.adic (S.T.galois ζ) j).toZModPow N) (r n ζ) :=
      (measurable_of_countable F.uncurry).comp
        (((isLocallyConstant_mod N).continuous.comp (K.adic.continuous.comp (map_continuous S.T.galois))).measurable.prodMk (meas n))
    unfold reading number
    exact key _ fun a b v => bits (lo * n) (hi * n) (∑ i, a i * v.1 i - Int.cast ⌊∑ i, (b i / 2 ^ ((4 * K.m + 1) * n) : ℝ) * (v.2 i).val⌋)
  · ext v; simp only [reading, h.2.2 ζ a b u d, map_mul, number_congr (X.level n _ _ e)]

theorem exists_box (l : ∀ n, o n ≤ 9 * n) (le : lo ≤ hi) (le' : hi ≤ 4 * K.m + 1) : ∃ m, IsBox X lo hi o m := by
  obtain ⟨k, mk, form, steady⟩ := X.exists_reading_locally_invariant l lo hi
  choose r near form using form
  obtain ⟨σ, ind⟩ := K.independent
  obtain ⟨c₀, stair⟩ := exists_staircase S.G ind
  obtain ⟨c, big, apart⟩ : ∃ c ≥ c₀, ∀ i j, Cong c (K.adic (σ i)) (K.adic (σ j)) → i = j := by
    refine ((eventually_ge_atTop c₀).and (eventually_all.2 fun i => eventually_all.2 fun j => eventually_imp_distrib_right.2 fun h => ?_)).exists
    refine ind.injective (funext fun k => PadicInt.ext_of_toZModPow.1 fun n => ?_)
    exact have ⟨_, l, e⟩ := frequently_atTop.1 h n; cong_of_le e l k
  have clopen (i) := (isClopen_cong c (K.adic (σ i))).preimage K.adic.continuous
  choose w p zero same one using fun i => exists_weight S (clopen i) ⟨σ i, fun _ => rfl⟩
  have size (n ζ) : ent (k n ζ) = (hi - lo) * n := by rw [form]; exact (ent_bits (K.primitive _) _ (by gcongr) (by gcongr)).trans (by push_cast; ring)
  have p' : 0 ≤ ∑ i, w i := Finset.sum_nonneg fun i _ => p i
  have sum (o ζ) : offsetWeight S (∑ i, w i) o ζ = ∑ i, offsetWeight S (w i) o ζ := by simp [offsetWeight, Finset.mul_sum]
  have all : ∫ ζ, offsetWeight S (∑ i, w i) 0 ζ = K.s := by simp [sum, integral_finsetSum _ fun i _ => (confined_tentFunction S (w i) 0).integrable_volume, one]
  refine ⟨_, family S X.M p' mk (fun n ζ => (size n ζ).le) ?_ steady, fun {ξ} t far => ?_, fun {ξ} t far => ?_, fun A ε q => ?_,
    fun n ζ => ⟨_, r n ζ, by rw [marks, form]⟩⟩
  · filter_upwards [X.tame, eventually_ge_atTop c] with n a b
    refine ⟨a, fun σ τ m => ?_⟩
    simpa using Finset.sum_congr rfl fun i _ => same i _ _ (forall_congr' fun j => by rw [cong_of_le (X.level n σ τ m) (by nlinarith) j])
  · obtain rfl | lt := le.eq_or_lt
    · have e (n ζ) : (X.M n).flag (k n ζ) = 0 := Flag.norm_eq_zero.1 (by simp [Model.norm_flag, size])
      exact Small.zero.mono fun x => by simp +unfoldPartialApp [avg, marks, e, scaled]
    have d : (0 : ℝ) < hi - lo := by simpa
    generalize e : (hi - lo : ℝ) = d₀ at d
    have u := ((((tendsto_finsetSum .univ fun i _ => ((tendsto_total (S := S) (w i) far).const_mul √d₀).pow 2).sqrt.add
      ((((tendsto_root.const_mul_atTop (sqrt_pos.2 d)).inv_tendsto_atTop.comp tendsto_mostly).mul_const (c₀ : ℝ)).mul
        ((tendsto_total (S := S) (∑ i, w i) far).const_mul √d₀))).pow 2).sub_const (K.s * d₀))
    simp only [one, mul_one, zero_mul, add_zero, sq_sqrt d.le, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      sq_sqrt (mul_nonneg K.s.cast_nonneg d.le), sub_self] at u
    refine u.toSmall.of_le ((tendsto_mostly.eventually_gt_atTop 0).mono fun ⟨n, z⟩ q => ?_)
    replace q : 0 < n := q
    obtain ⟨ϱ, y, a, -, -, b⟩ := stair (lo := lo * n) (hi := hi * n) (X.M n) (by gcongr) (by gcongr)
    simp only [Nat.cast_mul, ← sub_mul, e] at b
    have := norm_marks_le (X.M n) (mk n) p (clopen · |>.2) zero (fun i j _ u v => apart i j fun x => (u x).symm.trans (v x)) a d q (c := c₀)
      (fun i ζ m => by rw [form]; exact b i _ (r n ζ) (cong_of_le m big)) (o n) (t n) z
    dsimp only [avg, Function.comp, Pi.inv_apply]
    exact sub_le_sub_right (pow_le_pow_left₀ (Flag.norm_nonneg _) this 2) _
  · have u := ((tendsto_total (S := S) (∑ i, w i) far).mul_const (hi - lo : ℝ)).const_sub (K.s * (hi - lo : ℝ))
    rw [all, sub_self] at u
    refine u.toSmall.of_le ((tendsto_mostly.eventually_gt_atTop 0).mono fun x q => sub_le_sub_left (le_pair_marks S _ (mk _) p'
      (const_scaled S (fun t => ⟨Model.const_total .., Model.on_total ..⟩) _) _ fun _ _ _ _ => ?_) _)
    rw [pair_scaled, Model.pair_flag_total, size, one_mul, mul_div_cancel_right₀ _ (by positivity)]
  · filter_upwards [blind_eventually_neg_le_pair_scaled S.G (hi - lo) A (ε := ε / (K.s + 1)) (by positivity), eventually_total S (∑ i, w i) one_pos] with n a b t z α k' far h
    refine le_trans ?_ (le_pair_marks S _ (mk n) p' (const_neg S _ _ _) t fun P θ i j => a _ (size ..).le (form .. ▸ h P θ _ i j (near n _)))
    grw [mul_neg, sub_le_iff_le_add'.1 (le_of_abs_le (b _ _ far)), all, mul_div_cancel₀ _ (by positivity)]

end CoverModelData
end FiniteCoverTheory.Converse.Boxes
