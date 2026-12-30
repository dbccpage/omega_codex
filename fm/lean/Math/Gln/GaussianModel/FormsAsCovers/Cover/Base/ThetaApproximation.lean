import Gln.GaussianModel.FormsAsCovers.Cover.Base.ConvexMajorant
import Gln.GaussianModel.FormsAsCovers.Cover.RankOneComparison.GraphMeasure
import Gln.GaussianModel.FormsAsCovers.Period.Places.Defs

noncomputable section

namespace FormsAsCovers.Cover.GraphMeasures
open GaussianFoundations FormsAsCovers.Period FormsAsCovers.Period.Delay FormsAsCovers.Powers.Bands FormsAsCovers.Close Link Real Filter Topology MeasureTheory
open GaussianFoundations.Zeros (flowTestFunctions Spectrum)
open Grand (HasField Fld fdeg)
open FormsAsCovers.Period.Fast (incl)
open scoped Matrix.Norms.Frobenius

variable {Z : Flow} {L₀ : Lin} [World L₀] {C : Rules.Square L₀ Z} [C.Wide] {S : Subgroup Z} {M : Spectrum Z} {r K ε : ℝ}

theorem isTheta_adj {θ} (h : IsTheta C θ) : IsTheta C (Z.adj θ) := ⟨by simpa using Rules.adj_mono h.nonneg, Rules.continuous_adj h.continuous,
  integrable_both.2 ((integrable_both.1 h.integrable).comp_inv.congr (.of_forall fun z => by have := Z.exp_pos z; simp [Flow.adj]; field_simp; ring)), fun ε p => by
    obtain ⟨ψ, f, e, l⟩ := h.near ε p
    refine ⟨_, f.adj, le_trans (le_of_eq ?_) e, le_trans (le_of_eq ?_) l⟩
    · rw [Rules.Square.E, Rules.Square.E, Set.image2_swap]; simp only [Rules.Square.defect_adj f.1]
    rw [← adj_sub, size, size, integral_both, integral_both, ← integral_inv_eq_self]
    congr 1; ext z; have := Z.exp_pos z; simp [Flow.adj, abs_of_pos this]; field_simp; ring⟩

theorem exists_delayed_profile [Zeros.Riemann] (G : M.Gives C.energy) (half : IsHalf S) {P} (a : P ∈ flowTestFunctions Z) (out : ∀ u ∉ S, P u = 0) (start : Starts r P) (k : 2 ≤ K) (e : 0 < ε) :
    ∃ f θ, IsTheta C (f + θ) ∧ IsTheta C θ ∧ (∀ c, |c| ≤ 1 → ∃ M, Bound c M θ) ∧ (∀ u ∉ S, f u = 0) ∧ Starts r f ∧ Bound (1 / 4) ε (f - P) ∧ ∃ M, Bound (-K) M f := by
  obtain ⟨A, f, h, near, bound⟩ : ∃ A θ, TestApproximation M A θ ∧ (∀ n, (∀ u ∉ S, A n u = 0) ∧ Starts r (A n) ∧ Bound (1 / 4) ε (A n - P)) ∧ ∀ c ≥ -K, ∃ M, ∀ n, Bound c M (A n) := by
    choose B bound using Delay.exists_bound a
    obtain ⟨F, few⟩ := Zeros.flowTestFunctions.finite a
    obtain ⟨η, p, small⟩ := exists_pos_mul_lt e (B (1 / 4))
    obtain ⟨δ, d, prod⟩ := exists_product (one_le_two.trans k) p
    obtain ⟨s, h, sum, le, kill⟩ := exists_steps M F d
    obtain ⟨κ, late, zero, near, size⟩ := prod s h sum le
    have all (c) (l : c ≥ -K) : ∃ M, ∀ n, Bound c M (act (κ n) P) := let ⟨C, _, b⟩ := size c l
      ⟨_, fun n => bound c _ C fun t => (b n t).1.trans (le_mul_of_one_le_right ((norm_nonneg _).trans (b n t).1) (by simp [sq_nonneg]))⟩
    obtain ⟨C, D, b⟩ := size 0 (by linarith)
    have step (n z) : ‖(act (κ (n + 1)) P z - act (κ n) P z) / exp ((0 - 1 / 2) * Z.pos z)‖ ≤ h n ^ 2 * D * B 0 := by
      rw [norm_div, norm_of_nonneg (exp_pos _).le, div_le_iff₀ (exp_pos _)]; simpa using bound 0 _ _ (b n · |>.2) z
    replace sum := (sum.mul_right D).mul_right (B 0)
    have cont (n) := Zeros.flowTestFunctions.continuous (act_mem a (κ n))
    refine ⟨fun n => act (κ n) P, fun z => (∑' n, (act (κ (n + 1)) P z - act (κ n) P z) / exp ((0 - 1 / 2) * Z.pos z)) * exp ((0 - 1 / 2) * Z.pos z) + act (κ 0) P z,
      ⟨fun _ => act_mem a _, ((continuous_tsum (fun n => ((cont _).sub (cont _)).div (by fun_prop) (by simp)) sum step).mul (by fun_prop)).add (cont 0), fun z => ?_,
        fun l => all _ (by linarith [abs_le.1 l]), exists_summable G (K := C) a fun n σ t => ?_, fun σ t i n => ?_⟩, fun n => ⟨fun u m => ?_, start.act (late n), ?_⟩, all⟩
    · refine (((sum.of_norm_bounded (step · z)).hasSum.tendsto_sum_nat.mul_const _).add_const _).congr fun n => ?_
      rw [← Finset.sum_div, Finset.sum_range_sub fun n => act (κ n) P z]; simp
    · rw [hat_act a, norm_smul]; gcongr; simpa using (b n (-t)).1
    · simp only [hat_act a]
      by_cases m : σ.char ∈ F
      · exact (zero t ((em _).imp_right (kill _ m t · n))).mono fun _ z => by rw [z, zero_smul]
      · exact .of_forall fun _ => by rw [few σ i m, smul_zero]
    · dsimp only; induction κ n using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add _ _ x y => simp [x, y]
      | single x c => simp [slide_apply, out _ (mt (mul_mem_cancel_right (Graph.Base.real_mem half.1 (-x))).1 m)]
    simpa using (bound _ _ _ (near n)).mono (M' := ε) (by linarith)
  obtain ⟨B, θ, u, b, le⟩ := exists_cover G h.1 (near · |>.2.1) (bound (-2) (by linarith)).choose_spec
  exact ⟨f, θ, (h.add b).isTheta G fun n z => neg_le_iff_add_nonneg'.1 ((neg_le_abs _).trans (le n z)), u, fun _ l => (b.bound l).imp fun _ => bound_limit b.3,
    fun z m => tendsto_nhds_unique (h.3 z) (by simp [(near _).1 z m]), fun z l => tendsto_nhds_unique (h.3 z) (by simp [(near _).2.1 z l]),
    bound_limit (A := (A · - P)) (fun z => (h.3 z).sub_const _) (near · |>.2.2), (bound _ le_rfl).imp fun _ => bound_limit h.3⟩

variable {L : Lin} [World L] {Θ : Integers.Theta L} {N : Integers.Cover Θ Z} {n : ℕ} [HasField n] (Γ : LanglandsGroupTheory.Labels N (Fld n))

theorem band_inv_eq_zero_of_notMem (ψ) {u} (m : u ∉ Γ.group) : Fast.extendedProfile Γ ψ u⁻¹ = 0 := Fast.band_eq_zero_of_notMem_range fun ⟨y, e⟩ => m (e ▸ y.2)

theorem forall_incl {p : Z → Prop} (a : ∀ y, p (incl Γ y)) (b : ∀ u ∉ Γ.group, p u) (u) : p u := (em _).elim (fun m => a ⟨u, m⟩) (b u)

def profileDivisor : (flow Γ → ℝ) →ₗ[ℝ] Z → ℝ where
  toFun ψ := Z.adj (Fast.extendedProfile Γ ψ)
  map_add' _ _ := funext (forall_incl Γ (by simp [Flow.adj, mul_add]) fun _ m => by simp [Flow.adj, band_inv_eq_zero_of_notMem Γ _ m])
  map_smul' _ _ := funext (forall_incl Γ (fun _ => by simp [Flow.adj]; ring) fun _ m => by simp [Flow.adj, band_inv_eq_zero_of_notMem Γ _ m])

variable {Γ} {θ φ ψ : flow Γ → ℝ}

@[simp] theorem pos_incl (y) : Z.pos (incl Γ y) = (flow Γ).pos y := rfl

@[simp] theorem incl_mem (y) : incl Γ y ∈ Γ.group := y.2

theorem profileDivisor_eq : profileDivisor Γ ψ = Z.adj (Fast.extendedProfile Γ ψ) := rfl

theorem profileDivisor_incl (y) : profileDivisor Γ ψ (incl Γ y) = fdeg n * exp (-(flow Γ).pos y) * ψ y := by simp [profileDivisor_eq, Flow.adj, Flow.exp, exp_neg, fdeg]; ring

theorem profileDivisor_out {u} (m : u ∉ Γ.group) : profileDivisor Γ ψ u = 0 := by simp [profileDivisor_eq, Flow.adj, band_inv_eq_zero_of_notMem Γ _ m]

theorem profileDivisor_mono (l : φ ≤ ψ) : profileDivisor Γ φ ≤ profileDivisor Γ ψ := Rules.adj_mono (Fast.band_le_band_iff.2 l)

theorem profileDivisor_plain (W) : profileDivisor Γ (W ∘ (flow Γ).pos) = lift Γ.group (turn n W) :=
  funext (forall_incl Γ (by simp [profileDivisor_incl, lift_apply, turn]) fun _ m => by simp [profileDivisor_out m, lift_apply, m])

variable (C) in
def Signed (𝓔 : Set (Z → ℝ)) (f : Z → ℝ) : Prop := ∃ b ∈ 𝓔, f + b ∈ 𝓔 ∧ IsTheta C (f + b) ∧ IsTheta C b ∧ ∃ M, ∀ u, |b u| ≤ M * slow Z 1 u

variable [Zeros.Riemann] (G : M.Gives C.energy) (half : IsHalf Γ.group)
include G half

theorem exists_signed (a : Profile ψ) (lt : ∀ y ∈ tsupport ψ, |(flow Γ).pos y| < r) (k : 3 ≤ K) (e : 0 < ε) : ∃ θ, Continuous θ ∧ Signed C .univ (profileDivisor Γ θ) ∧
    ∃ M, ∀ y, (r < (flow Γ).pos y → θ y = 0) ∧ |θ y - ψ y| ≤ ε * exp ((flow Γ).pos y / 4) ∧ |θ y| ≤ M * exp (K * (flow Γ).pos y) := by
  have w := Fast.within_band_of_profile a
  have d : (1 : ℝ) ≤ fdeg n := mod_cast Module.finrank_pos
  have cont := (Fast.isOpenEmbedding_incl Γ).continuous
  have sub : tsupport (Fast.extendedProfile Γ ψ) ⊆ Z.pos ⁻¹' {t | |t| < r} := (closure_minimal (t := (fun y => (incl Γ y)⁻¹) '' tsupport ψ) (inv_surjective.forall.2 <|
    forall_incl Γ (fun y (z : Fast.extendedProfile Γ ψ _ ≠ 0) => ⟨y, subset_closure fun e => z (by simp [e]), rfl⟩)
      fun _ m z => (z (band_inv_eq_zero_of_notMem Γ _ m)).elim) (a.3.image cont.inv).isClosed).trans
      (Set.image_subset_iff.2 fun y m => by simpa using lt y m)
  obtain ⟨B, test, inside, near⟩ := Zeros.flowTestFunctions.dense w.1 w.2 (isOpen_lt (by fun_prop) continuous_const) sub (ε := ε / 2 * exp (-r / 4)) (by positivity)
  let one : ContDiffBump (0 : ℝ) := ⟨|r| + 1, |r| + 2, by positivity, by linarith⟩
  have zero {u} (l : r ≤ |Z.pos u|) : B u = 0 := image_eq_zero_of_notMem_tsupport fun m => l.not_gt (inside m)
  obtain ⟨f, b, x, y, decay, out, start, close, A, bound⟩ := exists_delayed_profile (r := -r) (K := K - 1 / 2) G half (Zeros.flowTestFunctions.mul test (half.lift_mem one.contDiff one.hasCompactSupport))
    (fun u m => by simp [lift_apply, m]) (fun u l => mul_eq_zero_of_left (zero (le_abs.2 (.inr (by linarith)))) _) (by linarith) (half_pos e)
  have c : Continuous f := by simpa using x.continuous.sub y.continuous
  obtain ⟨⟨A₁, p⟩, A₂, q⟩ := And.intro (decay 1 (by simp)) (decay (-1) (by simp))
  have eq : profileDivisor Γ (fun y => f (incl Γ y)⁻¹ / fdeg n) = Z.adj f := funext <| forall_incl Γ
    (fun y => by rw [profileDivisor_incl, Flow.adj, Flow.exp, exp_neg, pos_incl]; field_simp) fun u m => by simp [profileDivisor_out m, Flow.adj, out u⁻¹ (by simpa)]
  have div (x : ℝ) : |x / fdeg n| ≤ |x| := by rw [abs_div]; exact div_le_self (abs_nonneg _) (by simpa using d)
  refine ⟨fun y => f (incl Γ y)⁻¹ / fdeg n, by fun_prop, ⟨_, trivial, trivial, by rw [eq, ← Rules.adj_add]; exact isTheta_adj x, isTheta_adj y, max A₁ A₂, fun u => ?_⟩, A,
    fun y => ⟨fun l => by simp [start (incl Γ y)⁻¹ (by simpa)], ?_, (div _).trans ((bound _).trans_eq (by simp))⟩⟩
  · rw [Flow.adj, Flow.exp, ← exp_neg, abs_mul, abs_exp, slow]
    obtain e | e := abs_choice (Z.pos u)
    · grw [p _, e, ← le_max_left, mul_left_comm, ← exp_add, Flow.pos_inv]; ring_nf; rfl
    · grw [q _, e, ← le_max_right, mul_left_comm, ← exp_add, Flow.pos_inv]; ring_nf; rfl
  rw [div_sub' (by positivity)]; refine (div _).trans ?_
  replace close : |f (incl Γ y)⁻¹ - B (incl Γ y)⁻¹ * one ((flow Γ).pos y)| ≤ ε / 2 * exp ((flow Γ).pos y / 4) := by
    convert close (incl Γ y)⁻¹ using 3 <;> simp [lift_apply]; ring
  replace near := near (incl Γ y)⁻¹
  rw [Fast.band_inv_incl_eq_finrank_mul] at near; rw [abs_le] at close ⊢
  obtain l | l := le_total r |(flow Γ).pos y|
  · rw [zero (by simpa)] at near close; constructor <;> linarith [mul_nonneg (zero_le_one.trans d) (a.1 y)]
  rw [one.one_of_mem_closedBall (by simp [one]; linarith [le_abs_self r])] at close
  have : ε / 2 * exp (-r / 4) ≤ ε / 2 * exp ((flow Γ).pos y / 4) := by gcongr; exact (abs_le.1 l).1
  constructor <;> linarith

theorem exists_approximates : ∃ 𝓕 : Set (flow Γ → ℝ), 𝓕.Countable ∧ Approximates 𝓕 ∧
    ∀ θ ∈ 𝓕, Signed C .univ (profileDivisor Γ θ) ∧ ∃ W, Late 2 W ∧ ∀ y, |θ y| ≤ W ((flow Γ).pos y) := by
  obtain ⟨χ, prof, dense⟩ := exists_dense (flow Γ)
  choose θ cont signed A near using fun i : {i : ℕ × ℕ // ∀ y ∈ tsupport (χ i.1), |(flow Γ).pos y| < i.2} × ℕ × ℕ =>
    exists_signed (K := i.2.1 + 3) G half (prof i.1.1.1) i.1.2 (by simp) (Nat.one_div_pos_of_nat (n := i.2.2))
  refine ⟨_, Set.countable_range θ, ⟨fun ⟨i, e⟩ => e ▸ cont i, fun {ψ} a => ?_⟩, Set.forall_mem_range.2 fun i => ⟨signed i,
    fun t => max 0 (min 1 (i.1.1.2 + 1 - t)) * (|A i| * exp ((i.2.1 + 3) * t)), Late.mono (K := i.2.1 + 3) ⟨by fun_prop, fun _ => by positivity,
      (eventually_ge_atTop (i.1.1.2 + 1 : ℝ)).mono fun t l => by simp [l], |A i|, fun _ => mul_le_of_le_one_left (by positivity) (by simp)⟩
        (by linarith [i.2.1.cast_nonneg (α := ℝ)]), fun y => ?_⟩⟩
  swap
  · obtain l | l := lt_or_ge (i.1.1.2 : ℝ) ((flow Γ).pos y)
    · rw [(near i y).1 l, abs_zero]; positivity
    dsimp only; grw [min_eq_left (by linarith), max_eq_right zero_le_one, one_mul, (near i y).2.2, ← le_abs_self (A i)]
  obtain ⟨s, lt⟩ := ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_pos_lt a.3)).exists
  refine (eventually_ge_atTop (s : ℝ)).mono fun r big K _ ε e => ?_
  obtain ⟨⟨i, under⟩, j, small⟩ := And.intro (dense a (ε / 2 * exp (-s / 4)) (by positivity)) (exists_nat_one_div_lt (half_pos e))
  have zero {y} (z : ψ y = 0) : χ i y = 0 := ((under y).1.trans z.le).antisymm ((prof i).1 y)
  replace near := near (⟨(i, s), fun y m => lt y (closure_mono (fun _ => mt zero) m)⟩, ⌈K⌉₊, j)
  obtain ⟨B, top⟩ := (a.3.mul_right (f' := fun y => (exp (K * (flow Γ).pos y))⁻¹)).exists_bound_of_continuous (a.2.mul (by fun_prop (disch := simp)))
  refine ⟨_, ⟨(⟨(i, s), fun y m => lt y (closure_mono (fun _ => mt zero) m)⟩, ⌈K⌉₊, j), rfl⟩, ?_⟩
  dsimp only at near
  generalize θ _ = f at near; generalize A _ = A at near
  refine ⟨|A| * exp ((⌈K⌉₊ + 3 - K) * s) + (|B| + 1), by positivity, fun y => ?_⟩
  have out (l : s ≤ |(flow Γ).pos y|) : ψ y = 0 := image_eq_zero_of_notMem_tsupport fun m => l.not_gt (lt y m)
  obtain ⟨late, close, decay⟩ := near y
  obtain l | l := lt_or_ge (s : ℝ) ((flow Γ).pos y)
  · rw [late l, out (l.le.trans (le_abs_self _)), sub_zero, abs_zero, thetaProfileError]; positivity
  rw [thetaProfileError, ite_eq_left (l.trans big), add_mul]
  refine le_min ?_ ((abs_sub ..).trans (add_le_add (decay.trans ?_) ((mul_inv_le_iff₀ (exp_pos _)).1
    (le_trans (by simpa using top y) (by linarith [le_abs_self B] : B ≤ |B| + 1)))))
  swap
  · rw [mul_assoc, ← exp_add]; gcongr ?_ * exp ?_; exacts [le_abs_self A, by nlinarith [Nat.le_ceil K]]
  grw [small.le] at close; rw [abs_le] at close ⊢
  obtain k | k := le_total (s : ℝ) |(flow Γ).pos y|
  · constructor <;> linarith [out k, zero (out k)]
  have : ε / 2 * exp (-s / 4) ≤ ε / 2 * exp ((flow Γ).pos y / 4) := by gcongr; exact (abs_le.1 k).1
  constructor <;> linarith [under y]

end FormsAsCovers.Cover.GraphMeasures
