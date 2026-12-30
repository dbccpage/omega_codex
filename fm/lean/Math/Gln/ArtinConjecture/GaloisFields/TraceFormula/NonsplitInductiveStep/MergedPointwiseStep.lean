import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitInductiveStep.PointwiseForm
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Matrix MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.InertOrbitStepPositive
open ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

theorem det_upperLeftEmbed_pU {G : Glob F k} (Q : QL G) (l r : ℕ) (U : Tri l → Q.y.K) : (Q.upperLeftEmbed l r (Q.unipotentQuotientRepresentative U)).det = 1 := by
  rw [Matrix.det_of_upperTriangular]
  · refine Finset.prod_eq_one fun i _ => ?_
    simp only [QL.upperLeftEmbed, QL.unipotentQuotientRepresentative, of_apply]
    split_ifs <;> simp_all
  · intro i c hci
    simp only [QL.upperLeftEmbed, QL.unipotentQuotientRepresentative, of_apply]
    have h1 : i ≠ c := fun h => (lt_irrefl _ (h ▸ hci))
    have hci' : c.val < i.val := hci
    split_ifs with h2 h3 h4 <;> first | rfl | (exfalso; simp only [Fin.mk.injEq, Fin.mk_lt_mk] at *; omega)

def MergedPointwiseStepIdentity : Prop := ∀ (G : Glob F k) (m r' : ℕ), 2 * (r' + 1) < m + 1 →
  ∀ (Q : QL G) (a : LocalCorrespondence.ArtinMapFamily) (εf : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec) (lam : ℂ),
    LocalCorrespondence.IsLocalLanglandsData a εf rr → Q.Lam εf lam → IsCompactMeasureNormalized Q.Dx → IsCompactMeasureNormalized Q.Dy → ∀ j l : ℕ, r' + 1 < j → j < m + 1 →
    j + (r' + 1) = m + 1 + (l + 1) →
    ∃ (c : kˣ) (j' : ℤ), ∀ (ω : Q.x.Kˣ →* ℂˣ) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ), Q.Test ω Φ →
    ∀ η : (Fin (r' + 1) → Q.x.K) → ℂ, IsLocallyConstant η → HasCompactSupport η →
    ∀ b : Matrix (Fin (r' + 1)) (Fin (r' + 1)) Q.x.K, IsUnit b.det →
      Iin Q (m + 1) (r' + 1) (j - 1) (avR Q (m + 1) (r' + 1) j η Φ) (Q.ul (m + 1) b) =
        ((‖algebraMap k Q.x.K c‖ : ℝ) : ℂ) ^ (1 / 2 : ℂ) * lam ^ j' * ((‖b.det‖ : ℝ) : ℂ) *
        ∫ cc : Fin (l + 1) → Q.y.K, Iin Q (m + 1) (r' + 1) j (avC Q (m + 1) (r' + 1) j η Φ)
          (Q.ul (m + 1) (uR Q (r' + 1) (l + 1) cc * b)) *
          conj (Q.Dy.ψ (cc ⟨l, by omega⟩) : ℂ) ∂Measure.pi fun _ => Q.Dy.dx

theorem pointwiseStep_of_mergedPointwiseStepIdentity (hP : MergedPointwiseStepIdentity (F := F) (k := k)) : PtSt (F := F) (k := k) := by
  intro G m r' hr Q a εf rr lam hL hLam hNx hNy j l hj1 hj2 hl
  obtain ⟨c, j', H⟩ := hP G m r' hr Q a εf rr lam hL hLam hNx hNy j l hj1 hj2 hl
  refine ⟨c, j', fun ω Φ hΦ η h1 h2 g U' => ?_⟩
  have hdet : (Q.upperLeftEmbed (l + 1) (r' + 1) (Q.unipotentQuotientRepresentative U') * g.val).det = g.val.det := by
    rw [Matrix.det_mul, det_upperLeftEmbed_pU, one_mul]
  have hu : IsUnit (Q.upperLeftEmbed (l + 1) (r' + 1) (Q.unipotentQuotientRepresentative U') * g.val).det := by
    rw [hdet]; exact isUnit_iff_ne_zero.2 (Matrix.GeneralLinearGroup.det_ne_zero g)
  have key := H ω Φ hΦ η h1 h2 _ hu
  rw [hdet] at key
  rw [key]
  refine congrArg (_ * ·) (integral_congr_ae (Filter.Eventually.of_forall fun cc => ?_))
  have e : Q.upperLeftEmbed (l + 1 + 1) (r' + 1) (Q.unipotentQuotientRepresentative (joinLastColumn (l + 1) U' cc)) * g.val =
      uR Q (r' + 1) (l + 1) cc * (Q.upperLeftEmbed (l + 1) (r' + 1) (Q.unipotentQuotientRepresentative U') * g.val) := by
    rw [upperLeftEmbed_pU_join Q (by omega), Matrix.mul_assoc]
  show _ = Iin Q (m + 1) (r' + 1) j (avC Q (m + 1) (r' + 1) j η Φ)
      (Q.ul (m + 1) (Q.upperLeftEmbed (l + 1 + 1) (r' + 1) (Q.unipotentQuotientRepresentative (joinLastColumn (l + 1) U' cc)) * g.val)) * _
  rw [e]

end ArtinGaloisProofs.InertOrbitStepPositive
