import Gln.ArtinConjecture.GaloisFields.Statements.ZetaCocycle.ThetaDerivativeDecay
import Gln.ArtinConjecture.GaloisFields.Analysis.ThetaSeries.TermDerivative
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K ArtinGalois.Z ArtinGalois.QuotientStokesForms
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.z6thd

section cauchy
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]

theorem fderiv_le {g : E → F} {s : Set E} (hs : IsOpen s) (hg : DifferentiableOn ℂ g s) {x : E} {ρ S : ℝ}
    (hρ : 0 < ρ) (hsub : Metric.closedBall x ρ ⊆ s) (hS : ∀ y ∈ Metric.closedBall x ρ, ‖g y‖ ≤ S) :
    ‖fderiv ℂ g x‖ ≤ S / ρ := by
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS x (Metric.mem_closedBall_self hρ.le))
  refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hS0 hρ.le) fun v => ?_
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  set R := ρ / ‖v‖ with hR
  have hR0 : 0 < R := div_pos hρ hv'
  have hmaps : ∀ t ∈ Metric.closedBall (0 : ℂ) R, x + t • v ∈ Metric.closedBall x ρ := by
    intro t ht
    rw [Metric.mem_closedBall, dist_zero_right] at ht
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul]
    calc ‖t‖ * ‖v‖ ≤ R * ‖v‖ := by gcongr
      _ = ρ := by rw [hR]; field_simp
  have hdiff : DifferentiableOn ℂ (fun t : ℂ => g (x + t • v)) (Metric.closedBall 0 R) := by
    intro t ht
    have hxs : x + t • v ∈ s := hsub (hmaps t ht)
    have h1 : DifferentiableAt ℂ g (x + t • v) := hg.differentiableAt (hs.mem_nhds hxs)
    have h2 : DifferentiableAt ℂ (fun t : ℂ => x + t • v) t := by fun_prop
    exact (h1.comp t h2).differentiableWithinAt
  have hd : DiffContOnCl ℂ (fun t : ℂ => g (x + t • v)) (Metric.ball 0 R) := by
    apply DifferentiableOn.diffContOnCl
    rwa [closure_ball _ hR0.ne']
  have hC := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR0 hd
    (fun z hz => hS _ (hmaps z (Metric.sphere_subset_closedBall hz)))
  have hderiv : deriv (fun t : ℂ => g (x + t • v)) 0 = fderiv ℂ g x v := by
    have hgx : DifferentiableAt ℂ g x :=
      hg.differentiableAt (hs.mem_nhds (hsub (Metric.mem_closedBall_self hρ.le)))
    have h1 : HasDerivAt (fun t : ℂ => x + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add x
    have h2 := hgx.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) h1 (by simp)
    exact h2.deriv
  rw [← hderiv]
  calc _ ≤ S / R := hC
    _ = S / ρ * ‖v‖ := by rw [hR]; field_simp

def cst : ℕ → ℝ
  | 0 => 1
  | k + 1 => 2 ^ (k + 1) * cst k

theorem iter_le (k : ℕ) : ∀ {f : E → ℂ} {s : Set E}, IsOpen s → ContDiffOn ℂ ∞ f s → ∀ {x : E} {ρ S : ℝ},
    0 < ρ → Metric.closedBall x ρ ⊆ s → (∀ y ∈ Metric.closedBall x ρ, ‖f y‖ ≤ S) →
    ‖iteratedFDeriv ℂ k f x‖ ≤ cst k * S / ρ ^ k := by
  induction k with
  | zero =>
    intro f s hs hf x ρ S hρ hsub hS
    simp only [norm_iteratedFDeriv_zero, cst, pow_zero, div_one, one_mul]
    exact hS x (Metric.mem_closedBall_self hρ.le)
  | succ k ih =>
    intro f s hs hf x ρ S hρ hsub hS
    have hd : DifferentiableOn ℂ (iteratedFDeriv ℂ k f) s := by
      have := hf.differentiableOn_iteratedFDerivWithin (m := k) (by exact_mod_cast ENat.natCast_lt_top k)
        hs.uniqueDiffOn
      exact this.congr (fun y hy => (iteratedFDerivWithin_of_isOpen k hs hy).symm)
    have hρ2 : 0 < ρ / 2 := by positivity
    have hb : ∀ y ∈ Metric.closedBall x (ρ / 2), ‖iteratedFDeriv ℂ k f y‖ ≤ cst k * S / (ρ / 2) ^ k := by
      intro y hy
      rw [Metric.mem_closedBall] at hy
      have hy' : Metric.closedBall y (ρ / 2) ⊆ Metric.closedBall x ρ :=
        Metric.closedBall_subset_closedBall' (by linarith)
      exact ih hs hf hρ2 (hy'.trans hsub) fun z hz => hS z (hy' hz)
    have h1 := fderiv_le hs hd hρ2 ((Metric.closedBall_subset_closedBall (by linarith)).trans hsub) hb
    rw [← norm_fderiv_iteratedFDeriv]
    refine h1.trans (le_of_eq ?_)
    simp only [cst, div_pow]
    field_simp
    ring

theorem norm_real_iter [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] {f : E → ℂ} {x : E} (k : ℕ)
    (h : ContDiffAt ℂ k f x) : ‖iteratedFDeriv ℝ k f x‖ = ‖iteratedFDeriv ℂ k f x‖ := by
  rw [← h.restrictScalars_iteratedFDeriv (𝕜 := ℝ), Function.comp_apply]
  exact ContinuousMultilinearMap.norm_restrictScalars _

end cauchy
end ArtinGaloisProofs.z6thd
