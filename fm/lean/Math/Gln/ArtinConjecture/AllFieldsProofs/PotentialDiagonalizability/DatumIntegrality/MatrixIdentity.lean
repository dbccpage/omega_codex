import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.SpecialFibre
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.MatrixIdentityNearUnits
open scoped Matrix

section star
variable {B : Type} [CommRing B] {m : ℕ}

theorem star (T U K : B) (X gX P P' gP gP' ρ ρi D : Matrix (Fin m) (Fin m) B)
    (hrel : (T • (1 : Matrix (Fin m) (Fin m) B) + X) * P' = T • P)
    (hg : ((U * T) • (1 : Matrix (Fin m) (Fin m) B) + gX) * gP' = (U * T) • gP)
    (hres : ρ * gP = P) (hK : K • gP' = D * P') (hinv : ρi * ρ = 1)
    (hcancel : ∀ Y Z : Matrix (Fin m) (Fin m) B, Y * P' = Z * P' → Y = Z) :
    (U * T) • (K • ρi - D) = gX * D - (K * U) • (ρi * X) := by
  have e1 : ((K * U) • (T • (1 : Matrix (Fin m) (Fin m) B) + X)) * P' =
      (ρ * ((U * T) • (1 : Matrix (Fin m) (Fin m) B) + gX) * D) * P' := by
    rw [Matrix.smul_mul, hrel, Matrix.mul_assoc, Matrix.mul_assoc, ← hK, Matrix.mul_smul, Matrix.mul_smul, hg,
      Matrix.mul_smul, hres, smul_smul, smul_smul]
    congr 1; ring
  have e2 := congrArg (ρi * ·) (hcancel _ _ e1)
  simp only [← Matrix.mul_assoc, hinv, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul] at e2
  rw [smul_sub, sub_eq_sub_iff_add_eq_add, smul_smul, add_comm (gX * D), ← e2, smul_add, smul_smul,
    show U * T * K = K * U * T by ring]
end star

section unit
variable {A : Type} [CommRing A] {m : ℕ}

theorem unit_near (q : A) (hq : IsAdicComplete (Ideal.span {q}) A) (r R d : Matrix (Fin m) (Fin m) A)
    (hrR : r * R = 1) (hd : ∀ i j, q ∣ (R - d) i j) :
    ∃ r' : Matrix (Fin m) (Fin m) A, r' * d = 1 ∧ d * r' = 1 ∧ ∀ i j, q ∣ (r' - r) i j := by
  choose E hE using hd
  have hRd : R - d = q • Matrix.of E := by
    ext i j; rw [hE i j, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  have hRr : R * r = 1 := mul_eq_one_comm.mp hrR
  have hdR : d = R - q • Matrix.of E := by rw [← hRd]; abel
  have hW : r * d = 1 - q • (r * Matrix.of E) := by
    rw [hdR, Matrix.mul_sub, hrR, Matrix.mul_smul]
  have hdet : IsUnit (r * d).det := by
    have h1 : Ideal.Quotient.mk (Ideal.span {q}) (r * d).det = 1 := by
      rw [RingHom.map_det, hW]
      have hq0 : Ideal.Quotient.mk (Ideal.span {q}) q = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self q)
      have : (Ideal.Quotient.mk (Ideal.span {q})).mapMatrix (1 - q • (r * Matrix.of E)) = 1 := by
        ext i j
        simp [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, hq0,
          Matrix.one_apply]
      rw [this, Matrix.det_one]
    have h2 : (r * d).det - 1 ∈ Ideal.span {q} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, h1, map_one, sub_self]
    have h3 := (@IsAdicComplete.le_jacobson_bot A _ (Ideal.span {q}) hq) h2
    rw [Ideal.mem_jacobson_bot] at h3
    simpa using h3 1
  have hinv : (r * d)⁻¹ * (r * d) = 1 := Matrix.nonsing_inv_mul _ hdet
  have h1 : ((r * d)⁻¹ * r) * d = 1 := by rw [Matrix.mul_assoc]; exact hinv
  refine ⟨(r * d)⁻¹ * r, h1, mul_eq_one_comm.mp h1, fun i j => ?_⟩
  have key : (r * d)⁻¹ * r - r = ((r * d)⁻¹ * r) * (R - d) * r := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc _ R r, hRr, Matrix.mul_one, h1, Matrix.one_mul]
  rw [key, hRd, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
  exact dvd_mul_right _ _
end unit

end ArtinAllFieldsProofs.MatrixIdentityNearUnits
