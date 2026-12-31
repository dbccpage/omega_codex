import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UniformModerateGrowth.SmoothnessCriterion
import Gln.ArtinConjecture.GaloisFields.Statements.CuspForms.SmoothnessFromDerivatives
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open Filter Topology Set Matrix NumberField
noncomputable section
open scoped Classical Pointwise
namespace ArtinGaloisProofs.ArchimedeanOneParameterSmoothness
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities

variable {k : Type} [Field k] [NumberField k] {N : ℕ} [IsTotallyComplex k]

theorem adelicGroupTransfer_inv (t : GL (Fin N) (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct k)) : LocalHarmonicAnalysis.FlathNumberField.tG t⁻¹ = (LocalHarmonicAnalysis.FlathNumberField.tG t)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← UnitaryConverseTheorem.A.toGLAdeles_mul, inv_mul_cancel, adelicGroupTransfer_one]

theorem fin_T (e : RamanujanSelberg.G k N ≃ₜ* UnitaryConverseTheorem.GLAdeles k N) (he : RamanujanSelberg.IsAdelicModelComparison e) (t : GL (Fin N) (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct k))
    (ht : LocalHarmonicAnalysis.FlathNumberField.pF t = 1) (i j : Fin N) :
    (((e.symm (LocalHarmonicAnalysis.FlathNumberField.tG t) : RamanujanSelberg.G k N) : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) i j).2 = if i = j then 1 else 0 := by
  have h3 := (he (e.symm (LocalHarmonicAnalysis.FlathNumberField.tG t))).2.2
  rw [e.apply_symm_apply] at h3
  have := congrArg (fun g : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ k) => (g : Matrix (Fin N) (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ k)) i j) h3
  have h4 : (LocalHarmonicAnalysis.FlathNumberField.tG t).2 = 1 := ht
  simp only [h4, Units.val_one, Matrix.one_apply] at this
  rw [show (((e.symm (LocalHarmonicAnalysis.FlathNumberField.tG t) : RamanujanSelberg.G k N) : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) i j).2 =
    RingHom.snd (InfiniteAdeleRing k) (AutomorphicRepresentationsGL.FiniteAdeles₄ k) (((e.symm (LocalHarmonicAnalysis.FlathNumberField.tG t) : RamanujanSelberg.G k N) :
      Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) i j) from rfl]
  exact this.symm.trans (by split_ifs <;> rfl)

theorem inf_T (e : RamanujanSelberg.G k N ≃ₜ* UnitaryConverseTheorem.GLAdeles k N) (he : RamanujanSelberg.IsAdelicModelComparison e) (t : GL (Fin N) (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct k)) (w : InfinitePlace k)
    (i j : Fin N) : ‖(InfinitePlace.Completion.ringEquivComplexOfIsComplex (isC w))
      ((((e.symm (LocalHarmonicAnalysis.FlathNumberField.tG t) : RamanujanSelberg.G k N) : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) i j).1 w)‖ ≤ ‖LocalHarmonicAnalysis.FlathNumberField.matL t‖ := by
  have h2 := (he (e.symm (LocalHarmonicAnalysis.FlathNumberField.tG t))).2.1 ⟨w, isC w⟩
  rw [e.apply_symm_apply] at h2
  have := congrArg (fun g : GL (Fin N) ℂ => (g : Matrix (Fin N) (Fin N) ℂ) i j) h2
  have e1 : (InfinitePlace.Completion.ringEquivComplexOfIsComplex (isC w))
      ((((e.symm (LocalHarmonicAnalysis.FlathNumberField.tG t) : RamanujanSelberg.G k N) : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) i j).1 w) =
      ((LocalHarmonicAnalysis.FlathNumberField.matL t i j).2 ⟨w, isC w⟩) := this.symm
  rw [e1]
  calc _ ≤ ‖(LocalHarmonicAnalysis.FlathNumberField.matL t i j).2‖ := norm_le_pi_norm _ _
    _ ≤ ‖LocalHarmonicAnalysis.FlathNumberField.matL t i j‖ := norm_snd_le _
    _ ≤ ‖LocalHarmonicAnalysis.FlathNumberField.matL t‖ := (norm_le_pi_norm (LocalHarmonicAnalysis.FlathNumberField.matL t) i).trans' (norm_le_pi_norm _ j)

end ArtinGaloisProofs.ArchimedeanOneParameterSmoothness
