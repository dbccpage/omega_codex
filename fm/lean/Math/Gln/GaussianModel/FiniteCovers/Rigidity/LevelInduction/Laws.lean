import Gln.GaussianModel.FiniteCovers.Rigidity.LevelInduction.LevelFits
import Gln.GaussianModel.FiniteCovers.Rigidity.LevelInduction.TopDigit

noncomputable section
namespace FiniteCoverTheory.Rigid
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions MeasureTheory Filter Topology Real
open Integers (placesOver)

variable {L : Lin} [World L] {Z : Flow} {ι : Type} {ℓ A C N n : ℕ} {d : Z → ℝ} {R : Digits L ℓ} (M : Frame Z) (c : Entropy.Leads R)

theorem tiny_perturbationRadius {ε} (h : Tiny ε) : Tiny fun n => perturbationRadius c (ε n) := by unfold perturbationRadius; tiny

variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} (T : SlidingFunctions.Tower D Z)

theorem Fits.burden_le {W : Loads Z ι} {μ} (h : Fits ℓ d A C W μ N n) (z) : T.burden W z ≤ n ^ A * (n ^ A * (8 * A + 4)) := by
  refine (Finset.sum_le_card_nsmul _ _ _ fun i m => T.total_le (B := n ^ A) (fun ζ => ?_) A.cast_nonneg (h.support i m) z).trans ?_
  · rw [abs_of_nonneg (W.nonneg ..)]; exact (W.κ_le m ζ).trans h.price.2
  · rw [nsmul_eq_mul]; gcongr; exact mod_cast h.card

theorem Ladder.eventually_index {K : ℕ} (k : K ≠ 0) (B : ℕ) {P : ℕ → Prop} (h : ∀ᶠ j in atTop, P j) : ∀ᶠ n : ℕ in atTop,
    P (n ^ K) ∧ log (n ^ K : ℕ) ^ 2 ≤ (n : ℝ) ^ (4⁻¹ : ℝ) ∧ (((n ^ K : ℕ) : ℝ) ^ B)⁻¹ ≤ ((n : ℝ) ^ B)⁻¹ := by
  filter_upwards [(tendsto_pow_atTop k).eventually h, Ladder.eventually_far K, eventually_gt_atTop 0] with n a b p
  exact ⟨a, b, by gcongr; exact Nat.le_self_pow k n⟩

variable [Fact ℓ.Prime]

variable (ℓ) in
theorem tiny_size (h : 4 ≤ C) : Tiny fun n => exp (n / C) / ℓ ^ n := by
  refine (Tiny.exp_neg (Motives.eventually_far (c := 4⁻¹) (by simp) one_pos)).of_le (.of_forall fun n => ?_)
  rw [abs_of_nonneg (by positivity), ← exp_log (base_pos (ℓ := ℓ)), ← exp_nat_mul, ← exp_sub, exp_le_exp, rpow_one]
  have : (n / C : ℝ) ≤ n / 4 := by gcongr; exact mod_cast h
  nlinarith [log_le_log two_pos (two_le_base (ℓ := ℓ)), one_sub_inv_le_log_of_pos (x := 2) two_pos, n.cast_nonneg (α := ℝ)]

namespace Frame
variable [SlidingFunctions.Values T] [LieValues T] (g : IsGauge d) (A : ℕ)
include g

theorem level_norm : ∃ ε, Tiny ε ∧ ∀ᶠ n in atTop, 0 < ε n ∧ ∀ ⦃ι C N⦄ ⦃W : Loads Z ι⦄ ⦃μ δ⦄, Fits ℓ d A C W μ N n → Gentle d W N n δ →
    ∀ m ≤ n + 1, ∀ t, ∀ ξ ≥ (n : ℝ) ^ (4⁻¹ : ℝ), ∫ z in unitBand Z ξ, |‖T.mixed W (M.marks c μ N m δ) t z‖ ^ 2 - T.remoteBandCoherence W (M.marks c μ N m δ)| ≤ ε n := by
  obtain ⟨Z', _, q, K, k, f⟩ := M.exists_fine c g A
  refine exists_tiny (P := fun n ε => ∀ ⦃ι C N⦄ ⦃W : Loads Z ι⦄ ⦃μ δ⦄, Fits ℓ d A C W μ N n → Gentle d W N n δ → ∀ m ≤ n + 1, ∀ t,
    ∀ ξ ≥ (n : ℝ) ^ (4⁻¹ : ℝ), ∫ z in unitBand Z ξ, |‖T.mixed W (M.marks c μ N m δ) t z‖ ^ 2 - T.remoteBandCoherence W (M.marks c μ N m δ)| ≤ ε) fun B => ?_
  filter_upwards [f, Ladder.eventually_index k B (T.mixed_norm q B)] with n f ⟨a, b, l⟩ ι C N W μ δ F G m le t ξ h
  exact (a _ _ _ (f F G m le) t ξ (b.trans h)).trans l

theorem level_pairing (B : ℕ) : ∀ᶠ n in atTop, ∀ ⦃ι C N⦄ ⦃W : Loads Z ι⦄ ⦃μ⦄, Fits ℓ d A C W μ N n → ∀ t, ∀ j ≤ M.D, ∃ a,
    ∀ ξ ≥ (n : ℝ) ^ (4⁻¹ : ℝ), ∫ z in unitBand Z ξ, |pair (T.mixed W (M.marks c μ N (n + 1) 0) t z) (top R j n) - a| ≤ ((n : ℝ) ^ B)⁻¹ := by
  obtain ⟨Z', _, q, K, k, f⟩ := M.exists_fine c g A
  filter_upwards [f, Ladder.eventually_index k B ((T.mixed_pairing q B).and (eventually_cast_ge (M.D ^ 2 * gauss4)))]
    with n f ⟨⟨a, four⟩, b, l⟩ ι C N W μ F t j le
  refine (a _ _ _ (f F .zero _ le_rfl) t (top R j n) (R.neutral_q _) (R.mean_q _) (.mono (M := j ^ 2 * gauss4) ?_ ?_)).imp
    fun _ h ξ m => (h ξ (b.trans m)).trans l
  · simp [MomentLE, R.law_ones, Boxes.lintegral_gauss4]
  · have := gauss4_nonneg; grw [le, four]

theorem level_thin (B : ℕ) : ∃ (H : ℕ) (G : Set Nat.Primes), G ∈ cofinite ∧ ∀ᶠ n in atTop, ∀ ⦃ι C N⦄ ⦃W : Loads Z ι⦄ ⦃μ⦄, Fits ℓ d A C W μ N n →
    ∀ m ≤ n + 1, ∀ t, ∀ ξ ≥ (n : ℝ) ^ (4⁻¹ : ℝ), ∀ p ∈ G, ∀ k : ℕ, ∫ z in unitBand Z ξ, ∫ v, rampDist v (D.thick ((n : ℝ) ^ H)⁻¹ (Z.pos z - t) (p, v))
      (T.mixed W (M.marks c μ N m 0) t z) (T.mixed W (M.marks c μ N m 0) t (z * T.θ (p, v) ^ k)) ∂placesOver D p ≤ ((n : ℝ) ^ B)⁻¹ := by
  obtain ⟨Z', lin, q, K, k, f⟩ := M.exists_fine c g A
  obtain ⟨H, h⟩ := T.mixed_thin q B
  refine ⟨K * H, _, T.eventually_good ((⟨(Matrix.unitaryGroup _ ℂ).subtype, continuous_subtype_val⟩ : _ →ₜ* _).comp (lin.π.comp q.hom)), ?_⟩
  filter_upwards [f, Ladder.eventually_index k B h] with n f ⟨a, b, l⟩ ι C N W μ F m le t ξ h p good j
  rw [pow_mul, ← Nat.cast_pow]
  refine (a _ _ _ (f F .zero m le) t ξ (b.trans h) p (fun u i => dist_eq_zero.1 ?_) j).trans l
  simp [lin.dist_eq, show (lin.π (q u)).1 = 1 from good u i, q.pos_hom, T.pos_inertia p u i]

end Frame
end FiniteCoverTheory.Rigid
