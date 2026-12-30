import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FibreIntegralSmooth.ExteriorDerivativeUnderIntegral
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex Filter
open scoped Classical ContDiff ComplexOrder Topology
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinGaloisProofs.FiberIntegralSmoothness
open ArtinGalois.Z ArtinGalois.ConeSegmentHomotopy ArtinGaloisProofs.ThetaIntegralHolomorphy

theorem fibreIntegral_smooth_aux : ArtinGalois.ConeSegmentHomotopy.FibreIntegralDifferentiation := by
  unfold ArtinGalois.ConeSegmentHomotopy.FibreIntegralDifferentiation ArtinGalois.Z.ForallSetups
  intro hyp308 hGam hKer K _ _ N X M
  obtain ⟨P, hP⟩ := hKer K N X
  obtain ⟨r, hr⟩ := hGam K N X (P + M)
  refine ⟨r, fun s hs m Ω hΩ hG a => ?_⟩
  obtain ⟨Lv, hLv⟩ := Ev_left X (m := m)
  obtain ⟨h1, h2, h3⟩ := fib_gen (V := X.δ → ℂ) hyp308.2.2.2.1 (ArtinGaloisProofs.StabilizerFiniteness.cone_open X) volume
    (fun x x' => BundledFibreKernel X s Ω a x x') (fun x' hx' => contDiffOn_BA_left X s (hΩ a) Lv hLv hx')
    (fun x hx => continuousOn_BA_right X s (hΩ a) Lv hLv hx)
    (fun x₀ hx₀ k => by
      obtain ⟨c, hc0, hKc⟩ := hP s x₀ hx₀
      exact dom_bound X hx₀ hKc (hΩ a) (hG a x₀ hx₀).1 hc0 Lv hLv (hr s.re (c / 2) hs (half_pos hc0)) k)
  refine ⟨fun x => ∫ x' in X.cone, BundledFibreKernel X s Ω a x x', h1, fun x hx v => ?_, fun x hx v => ?_⟩
  · rw [h2 x hx v]
    simp only [BA_apply_eq_kig]
    rfl
  · rw [h3 x hx v]
    congr 1
    funext x'
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [BA_apply_eq_kig]
    rw [show ((-1 : ℂ) ^ (i : ℕ)) = (((-1 : ℝ) ^ (i : ℕ) : ℝ) : ℂ) by push_cast; ring, Complex.coe_smul]
end ArtinGaloisProofs.FiberIntegralSmoothness

theorem ArtinGalois.ConeSegmentHomotopy.fibreIntegral_smooth_holds : ArtinGalois.ConeSegmentHomotopy.FibreIntegralDifferentiation := ArtinGaloisProofs.FiberIntegralSmoothness.fibreIntegral_smooth_aux
theorem ArtinGalois.ConeSegmentHomotopy.kernelIntegralEquivariant_holds : ArtinGalois.ConeSegmentHomotopy.KernelIntegralEquivariant := ArtinGaloisProofs.FiberIntegralSmoothness.kernelIntegralEquivariant_aux
