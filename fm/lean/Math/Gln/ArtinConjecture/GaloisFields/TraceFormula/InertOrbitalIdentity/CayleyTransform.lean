import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertOrbitalIdentity.BlockAssembly
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.a5_x2
open ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL LocalCorrespondence LocalCorrespondence.LF

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  {G : Glob F k} (Q : QL G)

theorem δv_ne : Q.δv ≠ 0 := by
  unfold QL.δv; exact (map_ne_zero _).2 G.δne

theorem two_ne : (2 : Q.x.K) ≠ 0 := by
  have : (2 : Q.x.K) = algebraMap k Q.x.K 2 := (map_ofNat (algebraMap k Q.x.K) 2).symm
  rw [this]; exact (map_ne_zero _).2 two_ne_zero

def StrictUpperPartMap {n : ℕ} (B : Tri n → Q.y.K) : Matrix (Fin n) (Fin n) Q.x.K := (StrictUpperOfCoordinates Q B).map Q.e.f

theorem conjMatrix_pureUnipotent {n : ℕ} (B : Tri n → Q.y.K) : Q.entrywiseConjugate (Q.unipotentQuotientRepresentative B) = 1 - Q.δv • StrictUpperPartMap Q B := by
  rw [pureUnipotent_eq_one_add_smul]
  refine Matrix.ext fun i j => ?_
  simp only [QL.entrywiseConjugate, StrictUpperPartMap, map_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, map_add,
    map_mul, σδ, σf, one_apply]
  split_ifs <;> simp only [map_one, map_zero] <;> ring

theorem det_pureUnipotent {n : ℕ} (B : Tri n → Q.y.K) : (Q.unipotentQuotientRepresentative B).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · exact Finset.prod_eq_one fun i _ => by simp [QL.unipotentQuotientRepresentative]
  · intro i j hij
    simp only [id] at hij
    simp only [QL.unipotentQuotientRepresentative, of_apply, if_neg (ne_of_gt hij), dif_neg (not_lt.2 hij.le)]

def cay (n : ℕ) (R : Matrix (Fin n) (Fin n) Q.x.K) : Matrix (Fin n) (Fin n) Q.x.K :=
  (Q.δv⁻¹ * ((2 : Q.x.K) ^ n)⁻¹) • (adjugate (1 + R) * (1 - R))

theorem continuous_cayley₂ (n : ℕ) : Continuous (cay Q n) := by
  unfold cay
  exact ((continuous_const.add continuous_id : Continuous fun R : Matrix (Fin n) (Fin n) Q.x.K => 1 + R).matrix_adjugate.matrix_mul (continuous_const.sub continuous_id)).const_smul (Q.δv⁻¹ * ((2 : Q.x.K) ^ n)⁻¹)

theorem cayley_act_pU_eq_Nf {n : ℕ} (B : Tri n → Q.y.K) : cay Q n (Q.act 1 (Q.unipotentQuotientRepresentative B)) = StrictUpperPartMap Q B := by
  set U := Q.unipotentQuotientRepresentative B with hU
  have hu : IsUnit U.det := by rw [det_pureUnipotent]; exact isUnit_one
  set R := Q.act 1 U with hR
  have hR' : R = U⁻¹ * Q.entrywiseConjugate U := by rw [hR, QL.act, Matrix.mul_one]
  have hUR : U * R = Q.entrywiseConjugate U := by rw [hR', mul_nonsing_inv_cancel_left _ _ hu]
  have hsum : U + Q.entrywiseConjugate U = (2 : Q.x.K) • 1 := by
    rw [hU, conjMatrix_pureUnipotent, pureUnipotent_eq_one_add_smul]; unfold StrictUpperPartMap; module
  have hdiff : U - Q.entrywiseConjugate U = (2 * Q.δv) • StrictUpperPartMap Q B := by
    rw [hU, conjMatrix_pureUnipotent, pureUnipotent_eq_one_add_smul]; unfold StrictUpperPartMap; module
  set V : Matrix (Fin n) (Fin n) Q.x.K := ((2 : Q.x.K)⁻¹) • U
  have hV : V * (1 + R) = 1 := by
    simp only [V, Matrix.smul_mul, Matrix.mul_add, Matrix.mul_one, hUR]
    rw [← smul_add, hsum, smul_smul, inv_mul_cancel₀ (two_ne Q), one_smul]
  have hV' : (1 + R) * V = 1 := by
    rw [Matrix.inv_eq_left_inv hV |>.symm]
    exact Matrix.mul_nonsing_inv _ (isUnit_det_of_left_inverse hV)
  have hdet : (1 + R).det = (2 : Q.x.K) ^ n := by
    have := congrArg Matrix.det hV
    rw [det_mul, det_one, Matrix.det_smul, det_pureUnipotent, mul_one, Fintype.card_fin, inv_pow] at this
    have h2 : ((2 : Q.x.K) ^ n) ≠ 0 := pow_ne_zero _ (two_ne Q)
    field_simp at this
    exact this
  have hadj : adjugate (1 + R) = ((2 : Q.x.K) ^ n) • V := by
    calc adjugate (1 + R) = adjugate (1 + R) * ((1 + R) * V) := by rw [hV', Matrix.mul_one]
      _ = ((2 : Q.x.K) ^ n) • V := by rw [← Matrix.mul_assoc, adjugate_mul, hdet, Matrix.smul_mul, Matrix.one_mul]
  have hVd : V * (1 - R) = Q.δv • StrictUpperPartMap Q B := by
    simp only [V, Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_one, hUR]
    rw [← smul_sub, hdiff, smul_smul, ← mul_assoc, inv_mul_cancel₀ (two_ne Q), one_mul]
  rw [cay, hadj, Matrix.smul_mul, hVd, smul_smul, smul_smul]
  have h2 : ((2 : Q.x.K) ^ n) ≠ 0 := pow_ne_zero _ (two_ne Q)
  rw [show Q.δv⁻¹ * ((2 : Q.x.K) ^ n)⁻¹ * (2 : Q.x.K) ^ n * Q.δv = 1 by field_simp [δv_ne Q], one_smul]

end ArtinGaloisProofs.a5_x2
