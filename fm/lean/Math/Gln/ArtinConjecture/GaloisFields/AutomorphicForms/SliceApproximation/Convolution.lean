import Gln.ArtinConjecture.GaloisFields.Statements.Slices.LocalSlicePieces
set_option autoImplicit false
set_option linter.unusedSectionVars false
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.SliceCentralCharacter MeasureTheory
noncomputable section
namespace ArtinGaloisProofs.SlicePoincareMembership
variable {k : Type} [Field k] [NumberField k] {r : ℕ}
instance borel₂ : BorelSpace (RamanujanSelberg.G k r) := ⟨rfl⟩
set_option synthInstance.maxHeartbeats 200000 in
theorem reg (Z : Fix k r) : Z.μ.Regular := by
  have := Z.h
  have i7 : TopologicalSpace.MetrizableSpace (RamanujanSelberg.G k r) := inferInstance
  have i8 : SigmaCompactSpace (RamanujanSelberg.G k r) := inferInstance
  exact Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _

set_option synthInstance.maxHeartbeats 200000 in
theorem dense (Z : Fix k r) (f : RamanujanSelberg.G k r → ℂ) (hf : Integrable f Z.μ) (e : ℝ) (he : 0 < e) :
    ∃ h : RamanujanSelberg.G k r → ℂ, Continuous h ∧ HasCompactSupport h ∧ Integrable h Z.μ ∧
      ∫ x, ‖f x - h x‖ ∂Z.μ ≤ e := by
  have := reg Z
  have i1 : NormalSpace (RamanujanSelberg.G k r) := inferInstance
  have i2 : WeaklyLocallyCompactSpace (RamanujanSelberg.G k r) := inferInstance
  obtain ⟨h, h1, h2, h3, h4⟩ := hf.exists_hasCompactSupport_integral_sub_le he
  exact ⟨h, h3, h1, h4, h2⟩

section gen
variable {X : Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [MeasurableSpace X] [BorelSpace X]
  [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]

theorem continuous_convolution_of_hasCompactSupport (μ : Measure X) [IsFiniteMeasureOnCompacts μ] (A G : X → ℂ) (hA : Continuous A)
    (hG : Continuous G) (hG' : HasCompactSupport G) : Continuous fun x => ∫ y, A (x * y⁻¹) * G y ∂μ := by
  have e : ∀ x, ∫ y, A (x * y⁻¹) * G y ∂μ = ∫ y in tsupport G, A (x * y⁻¹) * G y ∂μ := by
    intro x
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_).symm
    rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]
  simp_rw [e]
  refine continuous_parametric_integral_of_continuous (f := fun x y => A (x * y⁻¹) * G y) ?_ hG'
  exact (hA.comp (continuous_fst.mul continuous_snd.inv)).mul (hG.comp continuous_snd)

theorem hasCompactSupport_convolution_integral (μ : Measure X) (A G : X → ℂ) (hA : HasCompactSupport A) (hG : HasCompactSupport G) :
    HasCompactSupport fun x => ∫ y, A (x * y⁻¹) * G y ∂μ := by
  refine HasCompactSupport.intro (hA.isCompact.mul hG.isCompact) fun x hx => ?_
  have : ∀ y, A (x * y⁻¹) * G y = 0 := by
    intro y
    by_contra hne
    rcases mul_ne_zero_iff.mp hne with ⟨h1, h2⟩
    exact hx ⟨x * y⁻¹, subset_tsupport _ h1, y, subset_tsupport _ h2, by group⟩
  simp [this]

theorem convolution_mul_right_of_invariant (μ : Measure X) [μ.IsMulRightInvariant] (A G : X → ℂ) (c : X) (hG : ∀ z, G (z * c) = G z) (x : X) :
    ∫ y, A (x * c * y⁻¹) * G y ∂μ = ∫ y, A (x * y⁻¹) * G y ∂μ := by
  rw [← integral_mul_right_eq_self (fun y => A (x * c * y⁻¹) * G y) c]
  congr 1; funext y
  rw [hG]; congr 2; group

theorem convolution_mul_left_of_invariant (μ : Measure X) (A G : X → ℂ) (c : X) (hA : ∀ z, A (c * z) = A z) (x : X) :
    ∫ y, A (c * x * y⁻¹) * G y ∂μ = ∫ y, A (x * y⁻¹) * G y ∂μ := by
  congr 1; funext y; rw [mul_assoc, hA]
end gen
end ArtinGaloisProofs.SlicePoincareMembership
