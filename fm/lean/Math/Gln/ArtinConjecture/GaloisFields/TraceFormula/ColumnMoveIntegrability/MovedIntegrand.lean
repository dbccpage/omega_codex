import Gln.ArtinConjecture.GaloisFields.TraceFormula.ColumnMoveIntegrability.MatrixIdentities
import Gln.ArtinConjecture.GaloisFields.TraceFormula.ColumnMoveIntegrability.Character
import Gln.ArtinConjecture.GaloisFields.TraceFormula.ColumnMoveIntegrability.MeasurePreserving
set_option autoImplicit false
open MeasureTheory Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.ColumnMoveIntegrability
open ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QS LocalCorrespondence LocalCorrespondence.LF

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
variable {G : Glob F k} (Q : QS G)

section
variable {n r j : ℕ} (h2r : 2 * r < n) (hr0 : 0 < r) (hrj : r < j) (hjn : j < n) (hnj : n < j + r)
include h2r hr0 hrj hjn hnj

theorem mixedIntegrand_columnMove (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (a₁ a₂ : Matrix (Fin r) (Fin r) Q.x.K)
    (h : j - 1 + r - n + 1 + 1 = j + r - n + 1) (U : QL.Tri (j - 1 + r - n + 1) → Q.x.K)
    (c : Fin (j - 1 + r - n + 1) → Q.x.K) (q : MixedParameterSpace Q n r j) :
    MixedIntegrand Q n r j Φ a₁ a₂ (extendByColumn Q h U c) (Tm Q c q) =
      MixedIntegrand Q n r j Φ a₁ a₂ (extendByZeroColumn Q h U) q * (Q.D.ψ (-(∑ i, lastRow Q q.1 i * cHat Q r c i)) : ℂ) := by
  have e1 := m1 Q h2r hr0 hrj hjn hnj h U c a₁
  have e2 := m2 Q h2r hr0 hrj hjn hnj c q
  have e3 := m3 Q h2r hr0 hrj hjn hnj c q.2.2.2.1 q.2.2.2.2
  have e4 := m4 Q h2r hr0 hrj hjn hnj c
  have e5 := m5 Q h2r hr0 hrj c
  have e6 := ps Q h2r hr0 hrj hjn hnj c q
  have t1 : (Tm Q c q).2.2.1.1 = q.2.2.1.1 := rfl
  have t2 : (Tm Q c q).2.2.2.1 = q.2.2.2.1 := rfl
  have t3 : (Tm Q c q).2.2.2.2 = fun p => q.2.2.2.2 p - cHat Q r c p.1 * sectionUnipotentRowEntry Q q.2.2.2.1 p.2 := rfl
  unfold MixedIntegrand
  rw [t1, t2, t3, ← e3]
  set N := upperUnipotentColumn n r j (-(cHat Q r c)) with hN
  set P := upperLeftBlockEmbed n (cMat Q r c) * N with hP
  have hPS : P⁻¹ * (Q.sX n r (Q.shiftedIndicatorMatrix n r j) * N) = Q.sX n r (Q.shiftedIndicatorMatrix n r j) := by
    rw [e4, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ e5, Matrix.one_mul]
  rw [e1, ← Matrix.mul_assoc _ (upperLeftBlockEmbed n (cMat Q r c)), e2, Matrix.mul_assoc P, Matrix.mul_inv_rev]
  rw [show (Q.splitBlockSectionMatrix n r j q.1 q.2.1 q.2.2.1.1 (fun _ => 0) * Q.nZS n r (j - 1) q.2.2.1.2 *
        upperLeftBlockEmbed n (Q.upperLeftEmbedSplit (j + r - n + 1) r (Q.uT (extendByZeroColumn Q h U)) * a₁))⁻¹ * P⁻¹ * Q.sX n r (Q.shiftedIndicatorMatrix n r j) *
      (N * (Q.splitBlockSectionMatrix n r j 0 0 q.2.2.2.1 (fun _ => 0) * Q.nZS n r (j - 1) q.2.2.2.2) * upperLeftBlockEmbed n a₂) =
      (Q.splitBlockSectionMatrix n r j q.1 q.2.1 q.2.2.1.1 (fun _ => 0) * Q.nZS n r (j - 1) q.2.2.1.2 *
        upperLeftBlockEmbed n (Q.upperLeftEmbedSplit (j + r - n + 1) r (Q.uT (extendByZeroColumn Q h U)) * a₁))⁻¹ * (P⁻¹ * (Q.sX n r (Q.shiftedIndicatorMatrix n r j) * N)) *
      (Q.splitBlockSectionMatrix n r j 0 0 q.2.2.2.1 (fun _ => 0) * Q.nZS n r (j - 1) q.2.2.2.2 * upperLeftBlockEmbed n a₂) by
    simp only [Matrix.mul_assoc], hPS]
  rw [e6, map_mul]
  have : conj (Q.D.ψ (∑ i, lastRow Q q.1 i * cHat Q r c i) : ℂ) = (Q.D.ψ (-(∑ i, lastRow Q q.1 i * cHat Q r c i)) : ℂ) := by
    rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]
  rw [this]
  ring
end

end ArtinGaloisProofs.ColumnMoveIntegrability
