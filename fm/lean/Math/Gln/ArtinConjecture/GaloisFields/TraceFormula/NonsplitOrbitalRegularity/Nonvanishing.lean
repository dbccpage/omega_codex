import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitOrbitalRegularity.ProperOrbitMap
import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitOrbitalConvergence.CoordinateBounds
import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitBaseStep.UnipotentCommutation
set_option autoImplicit false
set_option linter.all false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.a5y_reg
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL
open ArtinGaloisProofs.InertOrbitStepZero (nRow_mul nRow_zero nRow_cont)
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  {G : Glob F k} (Q : QL G)

section alg
variable {n : ℕ}

theorem act_def (s g : Matrix (Fin n) (Fin n) Q.x.K) : Q.act s g = g⁻¹ * s * Q.entrywiseConjugate g := rfl

theorem conjMatrix_map_mul₂ (A B : Matrix (Fin n) (Fin n) Q.x.K) : Q.entrywiseConjugate (A * B) = Q.entrywiseConjugate A * Q.entrywiseConjugate B := by
  ext i j; simp [QL.entrywiseConjugate, Matrix.mul_apply]

theorem act_act_eq_act_mul (s g h : Matrix (Fin n) (Fin n) Q.x.K) : Q.act (Q.act s g) h = Q.act s (g * h) := by
  unfold QL.act
  rw [conjMatrix_map_mul₂, Matrix.mul_inv_rev]
  simp only [Matrix.mul_assoc]

theorem act_back (s A B : Matrix (Fin n) (Fin n) Q.x.K) (hB : IsUnit B.det) :
    Q.act s A = B * Q.act s (A * B) * Q.entrywiseConjugate B⁻¹ := by
  rw [← act_act_eq_act_mul Q s A B, act_def Q (Q.act s A) B]
  have h1 : B * B⁻¹ = 1 := mul_nonsing_inv B hB
  have h2 : Q.entrywiseConjugate B * Q.entrywiseConjugate B⁻¹ = 1 := by rw [← conjMatrix_map_mul₂, h1, conjMatrix_map_one]
  calc Q.act s A = (B * B⁻¹) * Q.act s A * (Q.entrywiseConjugate B * Q.entrywiseConjugate B⁻¹) := by
        rw [h1, h2, Matrix.one_mul, Matrix.mul_one]
    _ = B * (B⁻¹ * Q.act s A * Q.entrywiseConjugate B) * Q.entrywiseConjugate B⁻¹ := by simp only [Matrix.mul_assoc]
end alg

section main
variable {n r j L : ℕ}

theorem zeroExtension_add (y Δ : Fin L → Q.y.K) : Q.zc r L (y + Δ) = Q.zc r L y + Q.zc r L Δ := by
  funext i; simp only [QL.zc, Pi.add_apply]; split_ifs <;> simp [map_add]

theorem columnVector_zero : Q.zc r L (0 : Fin L → Q.y.K) = 0 := by
  funext i; simp only [QL.zc, Pi.zero_apply]; split_ifs <;> simp

theorem continuous_zeroExtension : Continuous fun y : Fin L → Q.y.K => Q.zc r L y := by
  have hf := Q.e.cont
  refine continuous_pi fun i => ?_
  simp only [QL.zc]
  split_ifs <;> fun_prop

theorem Ty_add_eq_act_nRow (hrj : r < j) (y Δ : Fin L → Q.y.K) :
    Q.LowerTranslatedPoint n r j L (y + Δ) = Q.act (Q.LowerTranslatedPoint n r j L y) (Q.nRow n r j (-(Q.δv • Q.zc r L Δ))) := by
  unfold QL.LowerTranslatedPoint
  rw [act_act_eq_act_mul, nRow_mul Q hrj, zeroExtension_add, smul_add, neg_add]

theorem nRow_neg (hrj : r < j) (x : Fin r → Q.x.K) : Q.nRow n r j x * Q.nRow n r j (-x) = 1 := by
  rw [nRow_mul Q hrj, add_neg_cancel, nRow_zero]

theorem nRow_neg' (hrj : r < j) (x : Fin r → Q.x.K) : Q.nRow n r j (-x) * Q.nRow n r j x = 1 := by
  rw [nRow_mul Q hrj, neg_add_cancel, nRow_zero]

theorem exists_ne_zero_of_rowAverage_ne_zero {η : (Fin r → Q.x.K) → ℂ} {Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ} (s : Matrix (Fin n) (Fin n) Q.x.K)
    (hs : Q.avR n r j η Φ s ≠ 0) : ∃ x, η x ≠ 0 ∧ Φ (Q.act s (Q.nRow n r j x)) ≠ 0 := by
  by_contra hc
  push_neg at hc
  apply hs
  unfold QL.avR
  have : (fun x => η x * Φ (Q.act s (Q.nRow n r j x))) = fun _ => 0 := funext fun x => by
    by_cases hx : η x = 0
    · rw [hx, zero_mul]
    · rw [hc x hx, mul_zero]
  rw [this, integral_zero]

theorem exists_ne_zero_of_Oy_ne_zero {Ψ : Matrix (Fin n) (Fin n) Q.x.K → ℂ} {M : Matrix (Fin n) (Fin n) Q.x.K} {y : Fin L → Q.y.K}
    (hO : Q.OrbitalIntegralAtTranslatedPoint n r j L y Ψ M ≠ 0) :
    ∃ p, Ψ (Q.act (Q.LowerTranslatedPoint n r j L y) (Q.uP n r (j - 1) p * M)) ≠ 0 := by
  by_contra hc
  push_neg at hc
  apply hO
  unfold QL.OrbitalIntegralAtTranslatedPoint
  have : (fun p => Ψ (Q.act (Q.LowerTranslatedPoint n r j L y) (Q.uP n r (j - 1) p * M)) * conj (Q.inertSuperdiagonalCharacter (Q.uP n r (j - 1) p))) =
      fun _ => 0 := funext fun p => by rw [hc p, zero_mul]
  rw [this, integral_zero]

end main
end ArtinGaloisProofs.a5y_reg
