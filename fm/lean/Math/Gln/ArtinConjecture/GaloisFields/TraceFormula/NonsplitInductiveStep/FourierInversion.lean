import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitInductiveStep.LastColumnSplitting
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerInversion.FourierInversion
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Matrix MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.InertOrbitStepPositive
open ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
variable {G : Glob F k} (Q : QL G)

def eL (l : ℕ) (hl : 0 < l) : Fin l → Q.y.K := Pi.single ⟨l - 1, by omega⟩ 1

theorem lastBasisVector_dotProduct {l : ℕ} (hl : 0 < l) (c : Fin l → Q.y.K) : eL Q l hl ⬝ᵥ c = c ⟨l - 1, by omega⟩ := by
  simp only [eL, dotProduct]
  rw [Finset.sum_eq_single (⟨l - 1, by omega⟩ : Fin l)]
  · simp
  · intro t _ ht; simp [Pi.single_apply, ht]
  · simp

theorem inv_last {l : ℕ} (hl : 0 < l) (f : (Fin l → Q.y.K) → ℂ) (h1 : IsLocallyConstant f) (h2 : HasCompactSupport f) :
    (∫ c, (∫ x, f x * (Q.Dy.ψ (∑ i, x i * c i) : ℂ) ∂Measure.pi fun _ => Q.Dy.dx) *
        conj (Q.Dy.ψ (c ⟨l - 1, by omega⟩) : ℂ) ∂Measure.pi fun _ => Q.Dy.dx) = f (eL Q l hl) := by
  have : Q.Dy.dx.IsAddHaarMeasure := Q.Dy.haar
  have hI := ArtinGaloisProofs.WhittakerUnipotentIntegral₂.inversion Q.Dy h1 h2 (eL Q l hl)
  rw [← hI]
  rw [← integral_neg_eq_self]
  refine integral_congr_ae (Filter.Eventually.of_forall fun c => ?_)
  simp only [lastBasisVector_dotProduct, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
  congr 1
  rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj, Complex.conj_conj]

end ArtinGaloisProofs.InertOrbitStepPositive
