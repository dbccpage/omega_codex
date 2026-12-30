import Gln.GaussianModel.FiniteCovers.Rigidity.Persistence.OnePrime

noncomputable section
namespace FiniteCoverTheory.Rigid.Persist
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions MeasureTheory Filter Topology Real
open Integers (placesOver)

theorem tendsto_root : Tendsto (fun n : ℕ => (n : ℝ) ^ (4⁻¹ : ℝ)) atTop atTop := (tendsto_rpow_atTop (by simp)).comp tendsto_natCast_atTop_atTop

variable {L : Lin} [World L] [Sheaves L] [Places L]

theorem rampDist_move (v a) (γ : Aut L) (y y' : L.SubspaceFlag) : rampDist v a y (γ • y) ≤ rampDist v a y' (γ • y') + 2 * rampDist v a y y' := by
  linarith [rampDist_triangle v a y y' (γ • y), rampDist_triangle v a y' (γ • y') (γ • y), rampDist_aut v a γ y' y, rampDist_comm v a y y']

variable {D : PrimeDivisors L Nat.Primes} {Z : Flow} {T : SlidingFunctions.Tower D Z} [SlidingFunctions.Values T] [LieValues T] {ℓ : ℕ} [Fact ℓ.Prime] {R : Digits L ℓ}
  {M : Frame Z} (c : Entropy.Leads R) {ι : Type} {W : Loads Z ι} (μ : ι → ℕ) (N : ℕ) [NeZero N] (one : 1 ≤ W.price) (smooth : ∀ i, Smooth (W.κ i))
  {γ : Aut L} {a ε : ℝ}
include one smooth

local notation:max "X[" n "]" => SlidingFunctions.Frobenius.mixed (SlidingFunctions.Tower.toFrobenius T) W (Frame.marks M c μ N n 0) 0

variable (T M) in
theorem congruent : ∀ᶠ p in cofinite, ∀ k : ℕ, ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ ξ ≥ 3 * (n : ℝ) ^ (4⁻¹ : ℝ),
    ∫ x, rampDist x.2 (exp (2 * ξ / 3) * D.ord p x.2) (X[n] x.1) (X[n] (x.1 * (T.θ (p, x.2) ^ k)⁻¹)) ∂both D Z p ξ ≤ ε := by
  obtain ⟨H, G, good, law⟩ := thin T M c μ N one smooth 1
  filter_upwards [good] with p good k ε e
  filter_upwards [law, eventually_cast_ge ε⁻¹, eventually_cast_ge 1, tendsto_root.eventually_ge_atTop (2 * (k * log p)),
    Moderate.le_exp (f := fun n => 2 * n ^ H) (c := 2⁻¹) (by moderate) (by simp), Motives.eventually_far one_pos (a := 4⁻¹) (by simp)]
    with n law big n1 low pow far ξ high
  have q : 0 ≤ (n : ℝ) ^ (4⁻¹ : ℝ) := by positivity
  refine le_of_eq_of_le ?_ ((law n n.le_succ (ξ - k * log p) (by linarith) p good k _ (exp_pos (2 * ξ / 3)) ?_).trans (by simpa using inv_le_of_inv_le₀ e big))
  · rw [show both D Z p ξ = both D Z p (ξ - k * log p + k * log p) by simp, mean_lift T k]; simp only [mul_inv_cancel_right]
    exact integral_congr_ae (.of_forall fun _ => rampDist_comm ..)
  calc _ ≤ (exp (2⁻¹ * (1 * (n : ℝ) ^ (4⁻¹ : ℝ))))⁻¹ * exp (ξ - k * log p) := by rw [← exp_neg, ← exp_add, exp_le_exp]; linarith
    _ ≤ _ := by gcongr; grw [← pow _ far, ← half_le_log p, mul_inv_rev]

theorem bottom (far : ∀ᶠ n in atTop, ∀ᶠ z in comap Z.pos atTop, a ≤ d2 (X[n] z) (γ • X[n] z)) (e : 0 < ε) :
    ∀ᶠ n in atTop, ∀ᶠ p : Nat.Primes in cofinite, ∀ᶠ ξ in atTop, ∀ k : ℕ, ∀ Δ ≥ log p * exp ξ,
      ∫ x, max (a - rampDist x.2 (Δ * D.ord p x.2) (X[n] x.1) (γ • X[n] x.1)) 0 ∂both D Z p (ξ + k * log p) ≤ 4 * ε := by
  obtain ⟨H, G, good, law⟩ := thin T M c μ N one smooth 1
  obtain ⟨w, _, le⟩ := exists_burden_le W T
  filter_upwards [law, far, eventually_cast_ge ε⁻¹, eventually_cast_ge 1] with n law far big n1
  filter_upwards [good, (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (Nat.cofinite_eq_atTop ▸
    Nat.Primes.coe_nat_injective.tendsto_cofinite))).eventually_ge_atTop (exp 1 * w ^ 2 * n ^ H / ε ^ 2)] with p good large
  filter_upwards [eventually_forall_ge_atTop.2 (eventually_comap.1 far), eventually_ge_atTop ((n : ℝ) ^ (4⁻¹ : ℝ))] with ξ far high k Δ deep
  have := half_le_log p; have b := M.bddFlags_marks (N := N) (n := n) c μ .zero
  set Δ' := ((n : ℝ) ^ H)⁻¹ * log p * exp ξ
  have pΔ : 0 < Δ' := by positivity
  have lΔ : Δ' ≤ Δ := le_trans (by unfold Δ'; grw [← n1]; simp) deep
  rw [mean_lift T k]
  refine Box.mean_le (fun x => d2 (X[n] x.1) (γ • X[n] x.1) - rampDist x.2 (Δ' * D.ord p x.2) (X[n] x.1) (γ • X[n] x.1) +
    2 * rampDist x.2 (Δ' * D.ord p x.2) (X[n] x.1) (X[n] (x.1 * T.θ (p, x.2) ^ k))) (ae_both.mono fun x ⟨m, o⟩ => max_le ?_ ?_) ?_
  · grw [← rampDist_mono _ _ _ (mul_pos pΔ o) (mul_le_mul_of_nonneg_right lΔ o.le)]
    linarith [far _ m.1 _ rfl, rampDist_move x.2 (Δ' * D.ord p x.2) γ (X[n] x.1) (X[n] (x.1 * T.θ (p, x.2) ^ k))]
  · exact add_nonneg (sub_nonneg.2 (rampDist_le_l2Dist ..)) (mul_nonneg zero_le_two (rampDist_nonneg ..))
  rw [Box.mean_add (by fun_prop) (by fun_prop), integral_const_mul]
  grw [law n n.le_succ ξ high p good k Δ' pΔ le_rfl, pow_one, inv_le_of_inv_le₀ e big]
  rw [← le_sub_iff_add_le, mean_both]
  refine Box.mean_le (fun _ => 2 * ε) ((ae_restrict_mem (band_measurableSet Z ξ)).mono fun z m => ?_) (by simp [Measure.real]; linarith)
  have f := (T.isAverage W b 0 z).finite
  have l := d2_le_integral_rampDist (z := γ • X[n] z) D p pΔ f (by rwa [height_aut])
  have s : √(2 * (X[n] z).height.toReal / Δ') ≤ ε := by
    have u := (weigh_le W T z (fun i => (b i).norm) fun i _ ζ _ => M.norm_marks_le c μ i ζ).trans ((mul_one _).trans_le (le z))
    have := T.weigh_nonneg W z fun i _ ζ _ => Flag.norm_nonneg (M.marks c μ N n 0 i ζ)
    replace large : _ ≤ log p * _ := (div_le_iff₀ (by positivity)).1 large
    grw [sqrt_le_left e.le, T.height_mixed_le W b, u, ← one, m.2.le, sub_zero, exp_add]
    unfold Δ'; field_simp; nlinarith [show 0 ≤ log p * ε ^ 2 by positivity]
  dsimp only; rw [Box.mean_sub (by fun_prop) (by fun_prop), integral_const, probReal_univ, one_smul]; rw [height_aut] at l; linarith

variable (h : M.Integral T) (fix : ∀ n, γ • top R M.D n = top R M.D n)
include h fix

theorem descend (lies : ∀ᶠ n : ℕ in atTop, ∀ z, LiesOn R (↑(digits M.D n (n + 1 : ℕ)))ᶜ (γ • X[n] z)) :
    ∃ (A : ℝ) (G : Set Nat.Primes), G ∈ cofinite ∧ ∀ᶠ n : ℕ in atTop, ∀ ξ ≥ (n : ℝ) ^ (4⁻¹ : ℝ), ∀ p ∈ G, log p + A < ξ → ∀ k : ℕ,
    ∀ Δ ≥ log p * exp ξ, ∀ a, ∫ x, max (a - rampDist x.2 (Δ * D.ord p x.2) (X[n + 1] x.1) (γ • X[n + 1] x.1)) 0 ∂both D Z p (ξ + k * log p) ≤
      (∫ x, max (a - rampDist x.2 (Δ * D.ord p x.2) (X[n] x.1) (γ • X[n] x.1)) 0 ∂both D Z p (ξ + k * log p)) + ((n : ℝ)⁻¹ - (n + 1 : ℝ)⁻¹) := by
  obtain ⟨d, B, g, f⟩ := exists_fits (ℓ := ℓ) W μ N .zero one smooth fun _ _ => .const _
  obtain ⟨A, G, good, law⟩ := rampPairing_top c μ N one smooth h 6
  obtain ⟨C, k, pC⟩ := ((h.d2_top c).and (eventually_gt_atTop 0)).exists
  obtain ⟨ε, t, k⟩ := k d g B
  obtain ⟨w, _, le⟩ := exists_burden_le W T
  refine ⟨A, G, good, ?_⟩
  filter_upwards [lies, f C pC, law, k, t 3, eventually_cast_ge 1, eventually_cast_ge (4 * (2 + w * (√M.D + 1)))]
    with n lies' ⟨F, _⟩ law small t n1 big ξ far p good low k Δ deep a
  refine Box.mean_le (fun x => max (a - rampDist x.2 (Δ * D.ord p x.2) (X[n] x.1) (γ • X[n] x.1)) 0 +
    2 * (d2 (X[n + 1] x.1 + T.burden W x.1 • top R M.D n) (X[n] x.1 + T.burden W x.1 • top R M.D n) +
      (w * n ^ 3 * response x.2 (Δ * D.ord p x.2) (X[n + 1] x.1) (top R M.D n) + ((n : ℝ) ^ 3)⁻¹))) (.of_forall fun (z, v) => ?_) ?_
  · dsimp only; generalize Δ * D.ord p v = o
    have b := T.burden_nonneg W z; have q := M.pair_top_nonneg T c W μ N (n + 1) M.D n 0 z
    have r := q.trans (pair_le_rampPairing v o ..)
    have e : γ • T.burden W z • top R M.D n = T.burden W z • top R M.D n := by rw [aut_smul, fix]
    have h₁ := rampDist_move v o γ (X[n] z + T.burden W z • top R M.D n) (X[n + 1] z + T.burden W z • top R M.D n)
    rw [aut_add, aut_add, e, rampDist_add_apart v o (M.liesOn_below T c W μ N n 0 z) (lies' z) (((liesOn_ones R _).smul _).compl disjoint_compl_right),
      rampDist_comm v o (X[n] z + _)] at h₁
    have h₂ := rampDist_add_le v o (X[n + 1] z) (γ • X[n + 1] z) (T.burden W z • top R M.D n)
    have e₁ := rampPairing_aut v o γ (X[n + 1] z) (T.burden W z • top R M.D n); have e₂ := pair_aut γ (X[n + 1] z) (T.burden W z • top R M.D n)
    rw [e] at e₁ e₂; rw [e₁, e₂] at h₂
    have h₃ : √(2 * (response v o (X[n + 1] z) (T.burden W z • top R M.D n) - pair (X[n + 1] z) (T.burden W z • top R M.D n))) ≤
        w * n ^ 3 * response v o (X[n + 1] z) (top R M.D n) + ((n : ℝ) ^ 3)⁻¹ := by
      rw [rampPairing_smul_right _ _ _ _ b, pair_smul_right _ _ b]
      refine sqrt_le_iff.2 ⟨by positivity, le_trans ?_ (four_mul_le_sq_add _ _)⟩
      grw [← mul_nonneg b q, le z]; field_simp; nlinarith
    have h₄ := rampDist_le_l2Dist v o (X[n + 1] z + T.burden W z • top R M.D n) (X[n] z + T.burden W z • top R M.D n)
    have := (rampDist_nonneg ..).trans h₄
    exact max_le (by grw [← le_max_left]; linarith) (by positivity)
  rw [Box.mean_add (by fun_prop) (by fun_prop), integral_const_mul, Box.mean_add (by fun_prop) (by fun_prop), Box.mean_add (by fun_prop) (by fun_prop),
    integral_const_mul, integral_fun_fst fun z => d2 (X[n + 1] z + T.burden W z • top R M.D n) (X[n] z + T.burden W z • top R M.D n), integral_const]
  simp only [probReal_univ, one_smul, add_le_add_iff_left]
  grw [law ξ far p good low k Δ deep, small F 0 _ (le_add_of_le_of_nonneg far (by positivity)), le_of_abs_le t]
  field_simp; nlinarith

theorem apart (lies : ∀ᶠ n : ℕ in atTop, ∀ z, LiesOn R (↑(digits M.D n (n + 1 : ℕ)))ᶜ (γ • X[n] z))
    (far : ∀ᶠ n in atTop, ∀ᶠ z in comap Z.pos atTop, a ≤ d2 (X[n] z) (γ • X[n] z)) (e : 0 < ε) :
    ∀ᶠ p in cofinite, ∀ᶠ n : ℕ in atTop, ∀ ξ ≥ 3 * (n : ℝ) ^ (4⁻¹ : ℝ),
      ∫ x, max (a - rampDist x.2 (exp (2 * ξ / 3) * D.ord p x.2) (X[n] x.1) (γ • X[n] x.1)) 0 ∂both D Z p ξ ≤ ε := by
  obtain ⟨A, G, good, step⟩ := descend c μ N one smooth h fix lies
  have e : 0 < ε / 5 := by positivity
  obtain ⟨m, base, step, big⟩ := ((bottom c μ N one smooth far e).and ((eventually_forall_ge_atTop.2 step).and (eventually_cast_ge (ε / 5)⁻¹))).exists
  filter_upwards [good, base] with p good base
  filter_upwards [eventually_ge_atTop m, tendsto_root.eventually ((eventually_forall_ge_atTop.2 base).and
    ((eventually_gt_atTop (log p + A)).and (eventually_ge_atTop (2 * log p))))] with n le ⟨base, low, two⟩ ξ high
  have pos : 0 < log p := lt_of_lt_of_le (by simp) (half_le_log p)
  obtain ⟨k, ξ', eq, l, u⟩ : ∃ (k : ℕ) (ξ' : ℝ), ξ = ξ' + k * log p ∧ ξ / 3 ≤ ξ' ∧ ξ' ≤ ξ / 3 + log p :=
    ⟨⌊2 * ξ / 3 / log p⌋₊, _, (sub_add_cancel ..).symm, by linarith [(le_div_iff₀ pos).1 (Nat.floor_le (div_nonneg (a := 2 * ξ / 3) (by linarith) pos.le))],
      by linarith [(div_lt_iff₀ pos).1 (Nat.lt_floor_add_one (2 * ξ / 3 / log p))]⟩
  have deep : log p * exp ξ' ≤ exp (2 * ξ / 3) :=
    calc _ ≤ exp (log p) * exp ξ' := by gcongr; linarith [add_one_le_exp (log p)]
      _ ≤ _ := by rw [← exp_add, exp_le_exp]; linarith
  generalize exp (2 * ξ / 3) = Δ at deep
  have main j (lo : m ≤ j) (hi : j ≤ n) :
      ∫ x, max (a - rampDist x.2 (Δ * D.ord p x.2) (X[j] x.1) (γ • X[j] x.1)) 0 ∂both D Z p (ξ' + k * log p) ≤ ε - (j : ℝ)⁻¹ := by
    induction j, lo using Nat.le_induction with
    | base => linarith [base ξ' (by linarith) k Δ deep, inv_le_of_inv_le₀ e big]
    | succ j lo ih => push_cast; linarith [ih (by omega), step j lo ξ' (by grw [show j ≤ n by omega]; linarith) p good (by linarith) k Δ deep a]
  exact eq ▸ (main n le le_rfl).trans (by simp)

end FiniteCoverTheory.Rigid.Persist
