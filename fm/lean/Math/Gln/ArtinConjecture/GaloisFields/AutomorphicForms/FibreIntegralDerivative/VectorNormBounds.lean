import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FibreIntegralDerivative.Continuity
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FibreIntegralSmooth.ExponentialDecay
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
open NumberField Matrix Complex MeasureTheory
open scoped Classical ContDiff ComplexOrder Nat
noncomputable section
namespace ArtinGaloisProofs.FiberIntegralDerivative
open ArtinGalois.Z ArtinGalois.ConeSegmentHomotopy ArtinGaloisProofs.t8inj

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

theorem one_le_sz' (x : X.H) : 1 ≤ X.sz x := by
  unfold Setup.sz
  have h1 := norm_nonneg x
  have h2 : 0 ≤ ∑ σ, ∑ i, ∑ j, ‖(hm (x σ))⁻¹ i j‖ := by positivity
  linarith

theorem pow_mul_pow_le_pow_mul_pow {S ρ : ℝ} (hS : 1 ≤ S) (hρ : 1 ≤ ρ) {a e P E : ℕ} (ha : a ≤ P) (he : e ≤ E) :
    S ^ a * ρ ^ e ≤ S ^ P * ρ ^ E :=
  mul_le_mul (pow_le_pow_right₀ hS ha) (pow_le_pow_right₀ hρ he) (by positivity) (by positivity)

theorem absorb' {x' : X.H} (hx' : x' ∈ X.cone) {c : ℝ} (hc : 0 < c) (E : ℕ) (t : ℝ) :
    X.detProduct₂ x' ^ t * Real.exp (-c * ∑ σ, ∑ i, x' σ i i) * (1 + ‖x'‖) ^ E ≤
      (E ! * (2 / c) ^ E * Real.exp (c / 2)) * (X.detProduct₂ x' ^ t * Real.exp (-(c / 2) * ∑ σ, ∑ i, x' σ i i)) := by
  have hT := ArtinGaloisProofs.FiberIntegralSmoothness.norm_le_tr X hx'
  have hT0 : 0 ≤ ∑ σ, ∑ i, x' σ i i := (norm_nonneg _).trans hT
  have h1 : (1 + ‖x'‖) ^ E ≤ (1 + ∑ σ, ∑ i, x' σ i i) ^ E := by gcongr
  have h2 := ArtinGaloisProofs.FiberIntegralSmoothness.absorb hc E hT0
  have hd : 0 ≤ X.detProduct₂ x' ^ t := Real.rpow_nonneg (coneDeterminant_pos X hx').le _
  calc X.detProduct₂ x' ^ t * Real.exp (-c * ∑ σ, ∑ i, x' σ i i) * (1 + ‖x'‖) ^ E
      ≤ X.detProduct₂ x' ^ t * ((1 + ∑ σ, ∑ i, x' σ i i) ^ E * Real.exp (-c * ∑ σ, ∑ i, x' σ i i)) := by
        rw [mul_assoc, mul_comm (Real.exp _)]; gcongr
    _ ≤ X.detProduct₂ x' ^ t * ((E ! * (2 / c) ^ E * Real.exp (c / 2)) *
        Real.exp (-(c / 2) * ∑ σ, ∑ i, x' σ i i)) := by gcongr
    _ = _ := by ring

theorem norm_Wn_le_sum_norm_Wn {m : ℕ} (v : Fin (m + 1) → X.H) (k : Fin (Fintype.card X.ι + (m + 1))) :
    ‖AppendedPairVectors X v k‖ ≤ ∑ k', ‖AppendedPairVectors X v k'‖ :=
  Finset.single_le_sum (f := fun k' => ‖AppendedPairVectors X v k'‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ k)

theorem norm_Wj_le_sum_norm_Wn {m : ℕ} (v : Fin (m + 1) → X.H) (j : X.ι) (k : Fin (Fintype.card X.ι + m)) :
    ‖VectorsWithOneRemoved X v j k‖ ≤ ∑ k', ‖AppendedPairVectors X v k'‖ := by
  simp only [VectorsWithOneRemoved, Fin.removeNth_apply]
  exact norm_Wn_le_sum_norm_Wn X v _

end ArtinGaloisProofs.FiberIntegralDerivative
