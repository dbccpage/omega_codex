import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitInductiveStep.Shear
import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitInductiveStep.MergedPointwiseStep
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerInversion.BlockUnipotent
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Matrix MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.InertOrbitStepPositive
open ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

theorem nonsplit_upperLeft_mul {G : Glob F k} (Q : QL G) {n r : ℕ} (h : r ≤ n) (a b : Matrix (Fin r) (Fin r) Q.x.K) :
    Q.ul n (a * b) = Q.ul n a * Q.ul n b :=
  (ArtinGaloisProofs.WhittakerUnipotentIntegral₂.upperLeftBlockEmbed_mul₂ (x := Q.x) h a b).symm

def ColumnPointwiseStepIdentity : Prop := ∀ (G : Glob F k) (m r' : ℕ), 2 * (r' + 1) < m + 1 →
  ∀ (Q : QL G) (a : LocalCorrespondence.ArtinMapFamily) (εf : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec) (lam : ℂ),
    LocalCorrespondence.IsLocalLanglandsData a εf rr → Q.Lam εf lam → IsCompactMeasureNormalized Q.Dx → IsCompactMeasureNormalized Q.Dy → ∀ j l : ℕ, r' + 1 < j → j < m + 1 →
    j + (r' + 1) = m + 1 + (l + 1) →
    ∃ (c : kˣ) (j' : ℤ), ∀ (ω : Q.x.Kˣ →* ℂˣ) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ), Q.Test ω Φ →
    ∀ η : (Fin (r' + 1) → Q.x.K) → ℂ, IsLocallyConstant η → HasCompactSupport η →
    ∀ b : Matrix (Fin (r' + 1)) (Fin (r' + 1)) Q.x.K, IsUnit b.det →
      Iin Q (m + 1) (r' + 1) (j - 1) (avR Q (m + 1) (r' + 1) j η Φ) (Q.ul (m + 1) b) =
        ((‖algebraMap k Q.x.K c‖ : ℝ) : ℂ) ^ (1 / 2 : ℂ) * lam ^ j' * ((‖b.det‖ : ℝ) : ℂ) *
        ∫ cc : Fin (l + 1) → Q.y.K,
          (∫ p : (Fin (j - (r' + 1)) × Fin (r' + 1) → Q.y.K) × ((TYd (m + 1) (r' + 1) j → Q.y.K) ×
              ((TYk (m + 1) (r' + 1) j → Q.x.K) × (Fin (r' + 1) × Fin (m + 1 - j - 1) → Q.x.K))),
            avC Q (m + 1) (r' + 1) j η Φ (Q.act (Q.sX (m + 1) (r' + 1) (Q.eJ (m + 1) (r' + 1) j))
              (Q.nCol (m + 1) (r' + 1) j (zc Q (r' + 1) (l + 1) cc) *
                (Q.stabiliserQuotientSection (m + 1) (r' + 1) j p.1 p.2.1 p.2.2.1 p.2.2.2 * Q.ul (m + 1) b))) *
              conj (Q.inertSuperdiagonalCharacter (Q.stabiliserQuotientSection (m + 1) (r' + 1) j p.1 p.2.1 p.2.2.1 p.2.2.2))
            ∂((Measure.pi fun _ => Q.Dy.dx).prod ((Measure.pi fun _ => Q.Dy.dx).prod
              ((Measure.pi fun _ => Q.Dx.dx).prod (Measure.pi fun _ => Q.Dx.dx))))) *
          conj (Q.Dy.ψ (cc ⟨l, by omega⟩) : ℂ) ∂Measure.pi fun _ => Q.Dy.dx

theorem mergedPointwiseStep_of_columnPointwiseStep (hP : ColumnPointwiseStepIdentity (F := F) (k := k)) : MergedPointwiseStepIdentity (F := F) (k := k) := by
  intro G m r' hr Q a εf rr lam hL hLam hNx hNy j l hj1 hj2 hl
  obtain ⟨c, j', H⟩ := hP G m r' hr Q a εf rr lam hL hLam hNx hNy j l hj1 hj2 hl
  refine ⟨c, j', fun ω Φ hΦ η h1 h2 b hb => ?_⟩
  rw [H ω Φ hΦ η h1 h2 b hb]
  refine congrArg (_ * ·) (integral_congr_ae (Filter.Eventually.of_forall fun cc => ?_))
  rw [nonsplit_upperLeft_mul Q (by omega), colMove Q (L := l + 1) (by omega) (by omega) hj2 (by omega) hj1 cc]

theorem inductiveStep_of_columnPointwiseStep (h : ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k],
    ColumnPointwiseStepIdentity (F := F) (k := k)) : ArtinGalois.EllipticWhittakerLocal.InertStepPosOfJointIntegrable := by
  unfold ArtinGalois.EllipticWhittakerLocal.InertStepPosOfJointIntegrable
  intro F k _ _ _ _ _ hI _
  exact reduce (pointwiseStep_of_mergedPointwiseStepIdentity (mergedPointwiseStep_of_columnPointwiseStep (h F k))) hI

end ArtinGaloisProofs.InertOrbitStepPositive
