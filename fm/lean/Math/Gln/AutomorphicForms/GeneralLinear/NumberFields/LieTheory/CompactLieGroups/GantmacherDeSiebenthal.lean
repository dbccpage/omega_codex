import Gln.AutomorphicForms.GeneralLinear.NumberFields.LieTheory.CompactLieGroups.ActionOnPinning
import Gln.GaussianModel.Foundations.CompactLieGroups.NearestOrbitPoint

open Matrix Function Complex Module Topology
open GaussianFoundations.Lie (IsLie Exp Ad diff dmap)
open ModelCorollaries.Statement (Rep)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Unique.HuntMaximumMethod
open GaussianFoundations.Lie

theorem second {f f' : ℝ → ℝ} {c : ℝ} (h : ∀ t, HasDerivAt f (f' t) t) (h' : HasDerivAt f' c 0) (m : ∀ t, f t ≤ f 0) : f' 0 = 0 ∧ c ≤ 0 := by
  have M : IsLocalMax f 0 := .of_forall m
  have e : deriv f = f' := funext fun t => (h t).deriv
  refine ⟨M.hasDerivAt_eq_zero (h 0), le_of_not_gt fun p => ?_⟩
  have N := isLocalMin_of_deriv_deriv_pos (f := f) (by rw [e, h'.deriv]; exact p) M.deriv_eq_zero (h 0).continuousAt
  have q : f =ᶠ[𝓝 0] fun _ => f 0 := N.mono fun t k => le_antisymm (m t) k
  have := q.deriv.deriv_eq
  rw [e, h'.deriv] at this
  simp [this] at p

variable {G : Cpt} [IsLie G]
theorem lie_eq_zero_of_inner_ad_max {A B : CompactLieAlgebra G} (m : ∀ W, inner ℝ (Ad (Exp W) A) B ≤ inner ℝ A B) : ⁅A, B⁆ = 0 ∧ ∀ W : CompactLieAlgebra G, 0 ≤ inner ℝ ⁅A, W⁆ ⁅B, W⁆ := by
  have k : ∀ (W A : CompactLieAlgebra G) t, HasDerivAt (fun t : ℝ => inner ℝ (Ad (Exp (t • W)) A) B) (inner ℝ (Ad (Exp (t • W)) ⁅W, A⁆) B) t := fun W A t => by
    simpa [diff_Ad_apply] using (hasDerivAt_orbit continuous_Ad A W t).inner ℝ (hasDerivAt_const t B)
  have s := fun W : CompactLieAlgebra G => second (k W A) (k W ⁅W, A⁆ 0) fun t => by simpa [Exp_zero] using m (t • W)
  simp only [zero_smul, Exp_zero, map_one, one_apply_eq_self] at s
  refine ⟨inner_self_eq_zero.1 (by rw [← (s ⁅A, B⁆).1, inner_lie ⁅A, B⁆]), fun W => ?_⟩
  have := (s W).2
  rw [← lie_skew, inner_neg_left, inner_lie] at this
  rw [← lie_skew A, ← lie_skew B, inner_neg_neg]; linarith
end GeneralLinearForms.Unique.HuntMaximumMethod

namespace GeneralLinearForms.Unique
open ActP HuntMaximumMethod GaussianFoundations.Lie
theorem gantmacher_de_siebenthal_by_hunt_of_roots (h19 : St_roots) : GantmacherDeSiebenthal := by
  intro G _ g₀
  obtain ⟨r, j, H, R⟩ := (h19 G).1
  obtain ⟨fin, cen⟩ := (h19 G).2.2 r j R.1
  have k : IsClosed {g : G | g₀⁻¹ * g ∈ G0 G} := isClosed_connectedComponent.preimage (continuous_const_mul g₀⁻¹)
  obtain ⟨g, m, mx⟩ := k.isCompact.exists_isMaxOn ⟨g₀, by simp⟩ (f := fun g => inner ℝ (Ad g (j H)) (j H))
    ((continuous_Ad.clm_apply continuous_const).inner continuous_const).continuousOn
  obtain ⟨c0, c2⟩ := lie_eq_zero_of_inner_ad_max (A := j H) (B := Ad g⁻¹ (j H)) fun W => by
    rw [← inner_Ad g, ← inner_Ad g (j H), Ad_Ad_inv, ← Ad_mul]
    exact mx (show g₀⁻¹ * (g * Exp W) ∈ G0 G from mul_assoc g₀⁻¹ g _ ▸ mul_mem m (Exp_mem_component W))
  obtain ⟨K, e⟩ := (cen H).1 R _ c0
  obtain ⟨β, b⟩ := exists_beta (g := g) R.1.1 fun Z => (cen H).1 R _ (by rw [← Ad_Ad_inv g (j H), ← Ad_lie, ← e, R.1.lie, map_zero])
  have pos : ∀ c ∈ Roots j, 0 < c H → 0 < c (β.symm H) := fun c hc p => by
    refine lt_of_le_of_ne ?_ (R.2 _ (roots_Ad b hc)).symm
    obtain ⟨-, X, Y, x, q⟩ := hc
    have y : Y ≠ 0 := fun y => by simpa [y, x, p.ne'] using (q H).2
    have := c2 X
    rw [beta_inv b, (q _).1, (q _).1, real_inner_smul_left, real_inner_smul_right] at this
    exact nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_right this p) (real_inner_self_pos.2 y)
  obtain ⟨Z₁, Z₂, f, s⟩ := split R.1.1 b H
  have pos' : ∀ c ∈ Roots j, 0 < c H → 0 < c Z₂ := fun c hc p => lt_of_not_ge fun n => by
    obtain ⟨c, ⟨hc, p, n⟩, mn⟩ := Set.exists_min_image {c ∈ Roots j | 0 < c H ∧ c Z₂ ≤ 0} (fun c => c Z₁) (fin.subset fun _ h => h.1) ⟨c, hc, p, n⟩
    have : c Z₁ ≤ c (β.symm Z₁) := mn _ ⟨roots_Ad b hc, pos c hc p, show c (β.symm Z₂) ≤ 0 by rwa [β.symm_apply_eq.2 f.symm]⟩
    rw [s, map_sub, map_add] at p; linarith
  refine ⟨g, r, j, Z₂, m, ⟨R.1, fun c hc => ?_⟩, by rw [b, f]⟩
  rcases lt_or_gt_of_ne (R.2 c hc) with p | p
  · obtain ⟨n, X, Y, x, q⟩ := hc
    exact (neg_pos.1 (pos' (-c) ⟨neg_ne_zero.2 n, X, -Y, x, fun Z => by simp [q Z]⟩ (neg_pos.2 p))).ne
  · exact (pos' c hc p).ne'
end GeneralLinearForms.Unique
