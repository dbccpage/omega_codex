import Gln.Functoriality.SmallRank.AutomorphicForms.GL2BaseChangeAutomorphy.SchwartzBruhatPureTensors
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open LocalHarmonicAnalysis.FlathNumberField (ideleToAdele)
namespace TateIntegralConvergence
variable {L : Type} [Field L] [NumberField L]
theorem doubleTateIntegral_eq_zero_of_eigenvalue_ne (m : Measure (IdeleGroup₃ L)) [m.IsHaarMeasure] (γ δ : IdeleGroup₃ L →* ℂˣ) (Ψ : V2 L → ℂ) (t : IdeleGroup₃ L) (c : ℂ) (ht : abI t = 1)
    (h : tr1 t Ψ = c • Ψ) (hc : c * (γ t : ℂ) ≠ 1) (s : ℂ) : DoubleTateIntegral Set.univ m γ δ Ψ s = 0 := by
  unfold DoubleTateIntegral
  simp only [Measure.restrict_univ]
  set F : IdeleGroup₃ L → ℂ := fun x => ∫ y, Ψ ![ideleToAdele x, ideleToAdele y] * (γ x * δ y * (abI (x * y) : ℂ) ^ s) ∂m with hF
  have e : ∀ x, F (x * t) = c * γ t * F x := fun x => by
    simp only [hF]
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y => ?_)
    have e1 : Ψ ![ideleToAdele (x * t), ideleToAdele y] = c * Ψ ![ideleToAdele x, ideleToAdele y] := by
      have := congrFun h ![ideleToAdele x, ideleToAdele y]
      simpa [tr1, map_mul] using this
    have e2 : abI (x * t * y) = abI (x * y) := by rw [ideleNorm_mul₃, ideleNorm_mul₃, ideleNorm_mul₃, ht, mul_one]
    beta_reduce
    rw [e1, e2, map_mul γ, Units.val_mul]
    ring
  have k : ∫ x, F x ∂m = c * γ t * ∫ x, F x ∂m := by
    rw [← integral_const_mul]
    conv_lhs => rw [← integral_mul_right_eq_self F t]
    exact integral_congr_ae (.of_forall e)
  by_contra n
  exact hc (by simpa using (mul_eq_right₀ n).1 k.symm)
theorem swapFourier_smul (c : ℂ) (Φ : V2 L → ℂ) : swappedFourierTransform (c • Φ) = c • swappedFourierTransform Φ := funext fun p => by
  simp only [swappedFourierTransform, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact integral_const_mul _ _
end TateIntegralConvergence
open TateIntegralConvergence
theorem tateIntegralCharacterIsolation_of_closure (sb : SchwartzTwoVariableClosure) : TateIntegralCharacterIsolation := by
  intro L _ _ w ξ α β Φ hΦ hI cα cβ ⟨u, hu, h1, h2⟩ m hm
  have ht : abI (localIdeleEmbedding₂ w u) = 1 := by rw [ideleNorm_localIdeleInclusion, hu]
  obtain ⟨-, -, -, -, -, hsw⟩ := sb L Φ hΦ
  have e1 : tr1 (localIdeleEmbedding₂ w u)⁻¹ (swappedFourierTransform Φ) = (ξ u : ℂ) • swappedFourierTransform Φ := by
    have := (hsw (localIdeleEmbedding₂ w u)).2
    rw [(hI u hu).2, swapFourier_smul, ht] at this
    simpa using this.symm
  refine ⟨fun _ => 0, fun a b => ⟨0, 0, fun s _ _ => by simp⟩, differentiable_const _, fun s _ => ?_, fun s _ => ?_⟩
  · refine (doubleTateIntegral_eq_zero_of_eigenvalue_ne m α β Φ _ _ ht (hI u hu).1 (fun c => h1 (Units.ext ?_)) s).symm
    simpa [mul_comm] using c
  · refine (doubleTateIntegral_eq_zero_of_eigenvalue_ne m β⁻¹ α⁻¹ (swappedFourierTransform Φ) _ _ (by rw [ideleNorm_inv, ht, inv_one]) e1 (fun c => h2 (Units.ext ?_)) _).symm
    simpa [mul_comm] using c
end CyclicBaseChange.E
