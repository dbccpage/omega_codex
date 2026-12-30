import Gln.GaussianModel.FiniteCovers.Rigidity.LevelInduction.Main

noncomputable section
namespace FiniteCoverTheory.Rigid.Persist
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions MeasureTheory Filter Topology Real
open Integers (placesOver)

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (T : SlidingFunctions.Tower D Z) {p : Nat.Primes} {ξ : ℝ}
  {f : Z × L.Place → ℝ}

variable (D Z) in
abbrev both (p : Nat.Primes) (ξ : ℝ) : Measure (Z × L.Place) := (volume.restrict (unitBand Z ξ)).prod (placesOver D p)

theorem mean_both (h : BddReal f := by fun_prop) : ∫ x, f x ∂both D Z p ξ = ∫ z in unitBand Z ξ, ∫ v, f (z, v) ∂placesOver D p :=
  integral_prod _ h.integrable

theorem mean_lift (k : ℕ) (h : BddReal f := by fun_prop) :
    ∫ x, f x ∂both D Z p (ξ + k * log p) = ∫ x, f (x.1 * T.θ (p, x.2) ^ k, x.2) ∂both D Z p ξ := by
  rw [integral_prod_symm _ h.integrable, integral_prod_symm _ (h.comp (by fun_prop)).integrable]
  congr 1; ext v; dsimp only; rw [Box.mean_translate fun z => f (z, v)]; simp [T.pos_θ]

theorem ae_both : ∀ᵐ x ∂both D Z p ξ, x.1 ∈ unitBand Z ξ ∧ 0 < D.ord p x.2 :=
  (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (band_measurableSet Z ξ))).and (Measure.quasiMeasurePreserving_snd.ae (ae_ord_pos D p))

theorem half_le_log (p : Nat.Primes) : 2⁻¹ ≤ log p := by
  linarith [log_le_log (y := p) two_pos (mod_cast p.2.two_le), one_sub_inv_le_log_of_pos (x := 2) two_pos]

variable [SlidingFunctions.Values T] [LieValues T] {ℓ : ℕ} [Fact ℓ.Prime] {R : Digits L ℓ} (M : Frame Z) (c : Entropy.Leads R) {ι : Type} {W : Loads Z ι}
  (μ : ι → ℕ) (N : ℕ) [NeZero N] (one : 1 ≤ W.price) (smooth : ∀ i, Smooth (W.κ i))
include one smooth

local notation:max "X[" n "]" => SlidingFunctions.Frobenius.mixed (SlidingFunctions.Tower.toFrobenius T) W (Frame.marks M c μ N n 0) 0

theorem thin (B : ℕ) : ∃ (H : ℕ) (G : Set Nat.Primes), G ∈ cofinite ∧ ∀ᶠ n : ℕ in atTop, ∀ m ≤ n + 1, ∀ ξ ≥ (n : ℝ) ^ (4⁻¹ : ℝ), ∀ p ∈ G, ∀ k : ℕ,
    ∀ Δ > 0, Δ ≤ ((n : ℝ) ^ H)⁻¹ * log p * exp ξ →
      ∫ x, rampDist x.2 (Δ * D.ord p x.2) (X[m] x.1) (X[m] (x.1 * T.θ (p, x.2) ^ k)) ∂both D Z p ξ ≤ ((n : ℝ) ^ B)⁻¹ := by
  obtain ⟨d, A, g, f⟩ := exists_fits (ℓ := ℓ) W μ N .zero one smooth fun _ _ => .const _
  obtain ⟨H, G, good, h⟩ := M.level_thin c T g A B
  refine ⟨H, G, good, ?_⟩
  filter_upwards [f 1 one_pos, h] with n f h m le ξ far p good k Δ pos l
  refine le_trans ?_ (h f.1 m le 0 ξ far p good k)
  refine Box.mean_le (fun x => rampDist x.2 (D.thick ((n : ℝ) ^ H)⁻¹ (Z.pos x.1 - 0) (p, x.2)) (X[m] x.1) (X[m] (x.1 * T.θ (p, x.2) ^ k)))
    (ae_both.mono fun x ⟨b, o⟩ => rampDist_mono _ _ _ (by positivity) ?_) (mean_both ..).le
  grw [l, b.1, sub_zero]; rfl

variable {T M}

theorem rampPairing_top (h : M.Integral T) (B : ℕ) : ∃ (A : ℝ) (G : Set Nat.Primes), G ∈ cofinite ∧ ∀ᶠ n : ℕ in atTop, ∀ ξ ≥ (n : ℝ) ^ (4⁻¹ : ℝ), ∀ p ∈ G,
    log p + A < ξ → ∀ k : ℕ, ∀ Δ ≥ log p * exp ξ,
      ∫ x, response x.2 (Δ * D.ord p x.2) (X[n + 1] x.1) (top R M.D n) ∂both D Z p (ξ + k * log p) ≤ (√M.D + 1) * ((n : ℝ) ^ B)⁻¹ := by
  obtain ⟨d, A, g, f⟩ := exists_fits (ℓ := ℓ) W μ N .zero one smooth fun _ _ => .const _
  obtain ⟨H, G, good, law⟩ := thin T M c μ N one smooth B
  obtain ⟨C, k, pC⟩ := ((h.pair_top c).and (eventually_gt_atTop 0)).exists
  obtain ⟨ε, t, k⟩ := k d g A
  obtain ⟨w, _, le⟩ := exists_burden_le W T
  have t : Tiny fun n => 2 * ε n + 4 * w * √(√(ε n)) + 4 * exp 1 * M.D * n ^ H * √(ε n) := by tiny
  refine ⟨A, G, good, ?_⟩
  filter_upwards [f C pC, law, k, t B, eventually_cast_ge 1] with n ⟨F, _⟩ law ⟨pε, small⟩ t n1 ξ far p good low k Δ deep
  have := half_le_log p; have b := M.bddFlags_marks (N := N) (n := n + 1) c μ .zero
  set Δ' := ((n : ℝ) ^ H)⁻¹ * log p * exp ξ
  have pΔ : 0 < Δ' := by positivity
  have lΔ : Δ' ≤ Δ := le_trans (by unfold Δ'; grw [← n1]; simp) deep
  rw [mean_lift T k]
  refine Box.mean_le (fun x => rampDist x.2 (Δ' * D.ord p x.2) (X[n + 1] x.1) (X[n + 1] (x.1 * T.θ (p, x.2) ^ k)) * √M.D +
    response x.2 (Δ' * D.ord p x.2) (X[n + 1] x.1) (top R M.D n)) (ae_both.mono fun x ⟨_, o⟩ => ?_) ?_
  · refine (rampPairing_anti _ _ _ (mul_pos pΔ o) (by gcongr)).trans ?_
    rw [← norm_top R M.D n, rampDist_comm, ← sub_le_iff_le_add]; exact le_of_abs_le (abs_rampPairing_sub_left ..)
  rw [Box.mean_add (by fun_prop) (by fun_prop), integral_mul_const, add_one_mul, mul_comm √_]
  refine add_le_add (by grw [law _ le_rfl ξ far p good k Δ' pΔ le_rfl]) (le_trans ?_ (le_of_abs_le t))
  replace small := small F 0 ξ far
  have px : 0 < √(√(ε n)) := by positivity
  have e₂ := (sq_sqrt (sqrt_nonneg (ε n))).symm
  generalize √(√(ε n)) = x at px e₂
  have e₄ : ε n = (x ^ 2) ^ 2 := by rw [← e₂, sq_sqrt pε.le]
  rw [mean_both]
  refine Box.mean_le (fun z => (pair (X[n + 1] z) (top R M.D n) + ε n) * (1 + 2 * w / x ^ 3 + 2 * exp 1 * M.D * n ^ H / x ^ 2))
    ((ae_restrict_mem (band_measurableSet Z ξ)).mono fun z ⟨z₁, z₂⟩ => ?_) ?_
  · have q := M.pair_top_nonneg T c W μ N (n + 1) M.D n 0 z
    refine (T.mixed_unmarked (η := pair (X[n + 1] z) (top R M.D n) + ε n) W b 0 z (R.neutral_q _) (fun i m ζ e => by_contra fun s => by
      linarith [neg_le_of_abs_le (F.support i m ζ s)]) pΔ (by linarith) (by linarith [M.weigh_top_nonneg T c W μ N (n + 1) M.D n z])).trans ?_
    replace q := e₄.ge.trans (le_add_of_nonneg_left q)
    generalize pair (X[n + 1] z) (top R M.D n) + ε n = η at q
    have pη : 0 < η := lt_of_lt_of_le (by positivity) q
    have u {a y : ℝ} (o : 0 < a) (l : a ^ 2 ≤ y) : √y ≤ y / a := by
      rw [le_div_iff₀ o]; grw [le_sqrt_of_sq_le l, mul_self_sqrt ((sq_nonneg a).trans l)]
    grw [u px (le_sqrt_of_sq_le q), u (by positivity) q, norm_top, sq_sqrt M.D.cast_nonneg, norm_le_burden W T b (M.norm_marks_le c μ), le z, ← one, z₂.le]
    unfold Δ'; grw [← this, sub_zero, exp_add]; exact le_of_eq (by field_simp)
    all_goals exact Flag.norm_nonneg _
  rw [integral_mul_const, Box.mean_add (by fun_prop) (by fun_prop), integral_const, probReal_univ, one_smul]
  grw [small, e₂, e₄]; exact le_of_eq (by field_simp; ring)

end FiniteCoverTheory.Rigid.Persist
