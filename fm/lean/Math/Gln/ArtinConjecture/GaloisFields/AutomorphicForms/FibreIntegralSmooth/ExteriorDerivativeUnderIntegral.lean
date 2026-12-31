import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FibreIntegralSmooth.DominatingFunction
set_option autoImplicit false
open MeasureTheory Filter
open scoped ContDiff Topology
noncomputable section
namespace ArtinGaloisProofs.FiberIntegralSmoothness

theorem fib_gen {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {m : ℕ} (hDom : ArtinGalois.Z.DominatedParametricIntegralSmooth)
    {O : Set E} (hO : IsOpen O) (μ : Measure E) (f : E → E → E [⋀^Fin m]→L[ℝ] V)
    (hsm : ∀ x' ∈ O, ContDiffOn ℝ ∞ (fun x => f x x') O)
    (hco : ∀ x ∈ O, ContinuousOn (f x) O)
    (hbd : ∀ x₀ ∈ O, ∀ k : ℕ, ∃ b : E → ℝ, Integrable b (μ.restrict O) ∧
      ∀ᶠ x in 𝓝 x₀, ∀ᵐ x' ∂(μ.restrict O), ‖iteratedFDeriv ℝ k (fun x => f x x') x‖ ≤ b x') :
    ContDiffOn ℝ ∞ (fun x => ∫ x' in O, f x x' ∂μ) O ∧
      (∀ x ∈ O, ∀ v, (∫ x' in O, f x x' ∂μ) v = ∫ x' in O, f x x' v ∂μ) ∧
      ∀ x ∈ O, ∀ v : Fin (m + 1) → E, extDeriv (fun x => ∫ x' in O, f x x' ∂μ) x v =
        ∫ x' in O, ∑ i : Fin (m + 1), ((-1 : ℝ) ^ (i : ℕ)) • fderiv ℝ (fun y => f y x' (Fin.removeNth i v)) x (v i) ∂μ := by
  have hOm := hO.measurableSet
  have hmeas : ∀ x ∈ O, AEStronglyMeasurable (f x) (μ.restrict O) := fun x hx => (hco x hx).aestronglyMeasurable hOm
  have hsm' : ∀ᵐ x' ∂(μ.restrict O), ContDiffOn ℝ ∞ (fun x => f x x') O :=
    (ae_restrict_mem hOm).mono fun x' hx' => hsm x' hx'
  obtain ⟨hB, hD⟩ := hDom E O hO (E [⋀^Fin m]→L[ℝ] V) E (μ.restrict O) f hsm' hmeas hbd
  have hint : ∀ x ∈ O, Integrable (f x) (μ.restrict O) := by
    intro x hx
    obtain ⟨b, hb, hev⟩ := hbd x hx 0
    refine hb.mono' (hmeas x hx) ?_
    filter_upwards [hev.self_of_nhds] with x' hx'
    simpa [norm_iteratedFDeriv_zero] using hx'
  refine ⟨hB, fun x hx v => ?_, fun x hx v => ?_⟩
  · exact ((ContinuousAlternatingMap.apply ℝ E V v).integral_comp_comm (hint x hx)).symm
  · obtain ⟨hDi, hDe⟩ := hD x hx
    let Lc : Fin (m + 1) → (E →L[ℝ] (E [⋀^Fin m]→L[ℝ] V)) →L[ℝ] V := fun i =>
      (ContinuousAlternatingMap.apply ℝ E V (Fin.removeNth i v)).comp
        (ContinuousLinearMap.apply ℝ (E [⋀^Fin m]→L[ℝ] V) (v i))
    have hpt : ∀ i, ∀ x' ∈ O, Lc i (fderiv ℝ (fun y => f y x') x) =
        fderiv ℝ (fun y => f y x' (Fin.removeNth i v)) x (v i) := by
      intro i x' hx'
      have hdiff : DifferentiableAt ℝ (fun y => f y x') x :=
        ((hsm x' hx').differentiableOn (by simp)).differentiableAt (hO.mem_nhds hx)
      show (fderiv ℝ (fun y => f y x') x (v i)) (Fin.removeNth i v) = _
      rw [fderiv_continuousAlternatingMap_apply_const_apply hdiff]
    have hti : ∀ i, Integrable (fun x' => fderiv ℝ (fun y => f y x' (Fin.removeNth i v)) x (v i)) (μ.restrict O) :=
      fun i => ((Lc i).integrable_comp hDi).congr ((ae_restrict_mem hOm).mono fun x' hx' => hpt i x' hx')
    have hterm : ∀ i, ((∫ x', fderiv ℝ (fun y => f y x') x ∂(μ.restrict O)) (v i)) (Fin.removeNth i v) =
        ∫ x' in O, fderiv ℝ (fun y => f y x' (Fin.removeNth i v)) x (v i) ∂μ := by
      intro i
      change Lc i (∫ x', fderiv ℝ (fun y => f y x') x ∂(μ.restrict O)) = _
      rw [← (Lc i).integral_comp_comm hDi]
      exact setIntegral_congr_fun hOm fun x' hx' => hpt i x' hx'
    unfold extDeriv
    rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply, hDe, integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [hterm i, integral_smul, ← Int.cast_smul_eq_zsmul ℝ]
      push_cast
      rfl
    · intro i _
      exact (hti i).smul ((-1 : ℝ) ^ (i : ℕ))
end ArtinGaloisProofs.FiberIntegralSmoothness
