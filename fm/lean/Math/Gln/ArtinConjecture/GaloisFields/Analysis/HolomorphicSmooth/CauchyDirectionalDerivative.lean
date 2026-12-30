import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Gln.ArtinConjecture.GaloisFields.Analysis.ThetaSeries.CauchyEstimate
set_option autoImplicit false
open Metric Filter Topology MeasureTheory Complex

namespace ArtinGaloisProofs.z6holo

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem line_repr {f : E → ℂ} {s : Set E} (hs : IsOpen s) (hf : DifferentiableOn ℂ f s)
    {x v : E} {r : ℝ} (hr0 : 0 < r) (hr : ∀ z : ℂ, ‖z‖ ≤ r → x + z • v ∈ s) :
    fderiv ℂ f x v =
      (2 * Real.pi * I : ℂ)⁻¹ • ∮ z in C(0, r), ((z - 0) ^ 2)⁻¹ • f (x + z • v) := by
  set U := {z : ℂ | x + z • v ∈ s}
  have hU : IsOpen U := hs.preimage (continuous_const.add (continuous_id.smul continuous_const))
  have hc : closedBall (0 : ℂ) r ⊆ U := fun z hz => hr z (by simpa using hz)
  have hfU : DifferentiableOn ℂ (fun z : ℂ => f (x + z • v)) U := by
    intro z hz
    have h1 : DifferentiableAt ℂ f (x + z • v) := hf.differentiableAt (hs.mem_nhds hz)
    exact (h1.comp z ((differentiableAt_const _).add (differentiableAt_id.smul_const v))).differentiableWithinAt
  rw [Complex.two_pi_I_inv_smul_circleIntegral_sub_sq_inv_smul_of_differentiable hU hc hfU
    (mem_ball_self hr0)]
  have h1 : HasDerivAt (fun w : ℂ => x + w • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add x
  have hx : x ∈ s := by simpa using hr 0 (by simp [hr0.le])
  have h2 : HasFDerivAt f (fderiv ℂ f (x + (0 : ℂ) • v)) (x + (0 : ℂ) • v) := by
    simp only [zero_smul, add_zero]
    exact (hf.differentiableAt (hs.mem_nhds hx)).hasFDerivAt
  have h3 : HasDerivAt (fun z : ℂ => f (x + z • v)) (fderiv ℂ f (x + (0 : ℂ) • v) v) 0 :=
    h2.comp_hasDerivAt (0 : ℂ) h1
  rw [h3.deriv]
  simp

end ArtinGaloisProofs.z6holo
