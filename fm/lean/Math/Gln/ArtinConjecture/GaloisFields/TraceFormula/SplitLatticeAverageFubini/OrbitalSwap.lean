import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitLatticeAverageFubini.IntegralExchange
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate ENNReal
noncomputable section
namespace ArtinGaloisProofs.SplitLatticeFubini
set_option linter.unusedSectionVars false
open ArtinGalois.EllipticWhittakerLocal LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal.QS

theorem sFinite_dk {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) (m : ℕ) : SFinite (D.dk m) := by
  have : CompactSpace (RamanujanSelberg.KO x.v m) := (LocalCorrespondence.LocalFunctionalEquation.integralGLContinuousMulEquiv x m).symm.toHomeomorph.compactSpace
  have := D.haarK m
  infer_instance

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
variable {G : Glob F k} (Q : QS G)

def box (r' L : ℕ) : Set ((Fin (r' + 1) → Q.x.K) × (Fin (r' + 1) → Q.x.K)) :=
  {z | ∀ i, ‖z.1 i‖ ≤ (Q.x.q : ℝ) ^ L ∧ ‖z.2 i‖ ≤ (Q.x.q : ℝ) ^ L}

abbrev zm (r' : ℕ) : Measure ((Fin (r' + 1) → Q.x.K) × (Fin (r' + 1) → Q.x.K)) :=
  (Measure.pi fun _ => Q.D.dx).prod (Measure.pi fun _ => Q.D.dx)

abbrev om (n r : ℕ) : Measure ((QL.TA n r → Q.x.K) × (((QL.UpperTriangularTailIndex n r → Q.x.K) × (Fin r × Fin (n - r - 1) → Q.x.K)) ×
      ((QL.UpperTriangularTailIndex n r → Q.x.K) × (Fin r × Fin (n - r - 1) → Q.x.K)))) :=
  (Measure.pi fun _ => Q.splitQuotientMeasure).prod
      (((Measure.pi fun _ => Q.D.dx).prod (Measure.pi fun _ => Q.D.dx)).prod
        ((Measure.pi fun _ => Q.D.dx).prod (Measure.pi fun _ => Q.D.dx)))

def lastCoordinateWeightCharacter {r' : ℕ} (z : (Fin (r' + 1) → Q.x.K) × (Fin (r' + 1) → Q.x.K)) : ℂ :=
  (Q.D.ψ (z.2 (Fin.last r') - z.1 (Fin.last r')) : ℂ)

def unipotentTwoSidedTranslate (n r' : ℕ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (z : (Fin (r' + 1) → Q.x.K) × (Fin (r' + 1) → Q.x.K)) :
    Matrix (Fin n) (Fin n) Q.x.K → ℂ :=
  Q.twoSidedTranslate (Q.nUp n (r' + 1) (r' + 1) z.1) (Q.nUp n (r' + 1) (r' + 1) z.2) Φ

def translatedOrbitalIntegrand (n r' : ℕ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (a₁ a₂ : Matrix (Fin (r' + 1)) (Fin (r' + 1)) Q.x.K)
    (z : (Fin (r' + 1) → Q.x.K) × (Fin (r' + 1) → Q.x.K))
    (p : (QL.TA n (r' + 1) → Q.x.K) × (((QL.UpperTriangularTailIndex n (r' + 1) → Q.x.K) × (Fin (r' + 1) × Fin (n - (r' + 1) - 1) → Q.x.K)) ×
      ((QL.UpperTriangularTailIndex n (r' + 1) → Q.x.K) × (Fin (r' + 1) × Fin (n - (r' + 1) - 1) → Q.x.K)))) : ℂ :=
  unipotentTwoSidedTranslate Q n r' Φ z ((Q.splitUnipotentSection n (r' + 1) p.1 p.2.1.1 p.2.1.2 * upperLeftBlockEmbed n a₁)⁻¹ * Q.sX n (r' + 1) (Q.eRS n (r' + 1)) *
                             (Q.splitUnipotentSection n (r' + 1) 0 p.2.2.1 p.2.2.2 * upperLeftBlockEmbed n a₂)) *
    conj (Q.splitOrbitalSuperdiagonalCharacter (Q.splitUnipotentSection n (r' + 1) p.1 p.2.1.1 p.2.1.2)) * Q.splitOrbitalSuperdiagonalCharacter (Q.splitUnipotentSection n (r' + 1) 0 p.2.2.1 p.2.2.2)

theorem splitOrbital_unipotentTwoSidedTranslate (n r' : ℕ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (a₁ a₂ : Matrix (Fin (r' + 1)) (Fin (r' + 1)) Q.x.K) z :
    Q.OrS n (r' + 1) (unipotentTwoSidedTranslate Q n r' Φ z) a₁ a₂ = ∫ p, translatedOrbitalIntegrand Q n r' Φ a₁ a₂ z p ∂om Q n (r' + 1) := rfl

theorem integral_splitOrbital_translate_eq_latAvg (n r' L : ℕ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (a₁ a₂ : Matrix (Fin (r' + 1)) (Fin (r' + 1)) Q.x.K)
    [SFinite (om Q n (r' + 1))] [SFinite (zm Q r')]
    (hI : Integrable (fun q => lastCoordinateWeightCharacter Q q.1 * translatedOrbitalIntegrand Q n r' Φ a₁ a₂ q.1 q.2) (((zm Q r').restrict (box Q r' L)).prod (om Q n (r' + 1)))) :
    ∫ z in box Q r' L, lastCoordinateWeightCharacter Q z * Q.OrS n (r' + 1) (unipotentTwoSidedTranslate Q n r' Φ z) a₁ a₂ ∂zm Q r' =
      Q.OrS n (r' + 1) (Q.latAvg n r' L Φ) a₁ a₂ := by
  simp only [splitOrbital_unipotentTwoSidedTranslate]
  simp only [← integral_const_mul]
  rw [integral_integral_swap hI]
  unfold QS.OrS QS.latAvg
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  simp only [← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only [translatedOrbitalIntegrand, unipotentTwoSidedTranslate, lastCoordinateWeightCharacter, QS.twoSidedTranslate]
  ring

end ArtinGaloisProofs.SplitLatticeFubini
