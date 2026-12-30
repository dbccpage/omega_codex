import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.GaloisActionOnPeriods.Cancellation
set_option autoImplicit false
open scoped Matrix
noncomputable section
namespace ArtinAllFieldsProofs.PeriodGaloisAction

variable {R : Type} [CommRing R] {N : ℕ}

theorem gen_K (m : ℕ) (T : R) (Q Q' Ξ G Δ Nn : Matrix (Fin N) (Fin N) R) (W W₁ : GL (Fin N) R)
    (h2 : Q * Ξ = W.val * Δ) (h3 : Q * (Ξ * G) * Q' * Nn = T ^ (2 * m) • W₁.val) :
    Δ * G * (Q' * Nn) = T ^ (2 * m) • (W⁻¹ * W₁).val := by
  have e : Q * (Ξ * G) * Q' * Nn = W.val * (Δ * G * (Q' * Nn)) := by
    rw [← Matrix.mul_assoc Q Ξ G, h2]; simp only [Matrix.mul_assoc]
  rw [e] at h3
  have := congrArg (fun X => W⁻¹.val * X) h3
  simp only [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul,
    Matrix.mul_smul] at this
  rw [← Matrix.mul_assoc]; exact this

theorem gen_det (m : ℕ) (T : R) (hT : T ∈ nonZeroDivisors R) (Q Q' Ξ Ξ' G Δ Nn : Matrix (Fin N) (Fin N) R)
    (W W₁ : GL (Fin N) R) (h1 : Q' * Q = T ^ m • 1) (h2 : Q * Ξ = W.val * Δ) (hΞ : Ξ * Ξ' = 1)
    (h3 : Q * (Ξ * G) * Q' * Nn = T ^ (2 * m) • W₁.val) :
    ∃ v : Rˣ, G.det * Nn.det = T ^ (m * N) * v := by
  have hK := gen_K m T Q Q' Ξ G Δ Nn W W₁ h2 h3
  have E1 := congrArg Matrix.det hK
  simp only [Matrix.det_mul, Matrix.det_smul, Fintype.card_fin] at E1
  have E2 := congrArg Matrix.det h1
  simp only [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one] at E2
  have E3 := congrArg Matrix.det h2
  simp only [Matrix.det_mul] at E3
  have E4 := congrArg Matrix.det hΞ
  simp only [Matrix.det_mul, Matrix.det_one] at E4
  have hTm : T ^ (m * N) ∈ nonZeroDivisors R := pow_mem hT _
  have e2' : Q'.det * Q.det = T ^ (m * N) := by rw [E2, ← pow_mul]
  have hq : Q.det ∈ nonZeroDivisors R := mem_nonZeroDivisors_of_mul_eq_zero_imp fun z hz => eq_zero_of_mem_nonZeroDivisors_of_mul_eq_zero hTm (by rw [← e2']; linear_combination Q'.det * hz)
  have ha : Δ.det ∈ nonZeroDivisors R := mem_nonZeroDivisors_of_mul_eq_zero_imp fun z hz => by
    have : Q.det * (Ξ.det * z) = 0 := by linear_combination E3 * z + W.val.det * hz
    have h0 : Ξ.det * z = 0 := eq_zero_of_mem_nonZeroDivisors_of_mul_eq_zero hq this
    linear_combination Ξ'.det * h0 - z * E4
  set u := (W⁻¹ * W₁).val.det
  have e1 : Δ.det * G.det * (Q'.det * Nn.det) = T ^ (m * N) * T ^ (m * N) * u := by
    rw [E1, ← pow_mul, ← pow_add]; congr 2; ring
  have eA : Δ.det * G.det * Nn.det = T ^ (m * N) * u * Q.det := by
    refine sub_eq_zero.1 (eq_zero_of_mem_nonZeroDivisors_of_mul_eq_zero hTm ?_)
    linear_combination Q.det * e1 - Δ.det * G.det * Nn.det * e2'
  have eB : Δ.det * (G.det * Nn.det * Ξ.det - T ^ (m * N) * u * W.val.det) = 0 := by
    linear_combination Ξ.det * eA + T ^ (m * N) * u * E3
  have eC := eq_zero_of_mem_nonZeroDivisors_of_mul_eq_zero ha eB
  have hu : IsUnit u := (W⁻¹ * W₁).isUnit.map Matrix.detMonoidHom
  have hw : IsUnit W.val.det := W.isUnit.map Matrix.detMonoidHom
  have hx : IsUnit Ξ'.det := IsUnit.of_mul_eq_one Ξ.det (by rw [mul_comm]; exact E4)
  refine ⟨(hu.mul hw).mul hx |>.unit, ?_⟩
  simp only [IsUnit.unit_spec]
  linear_combination Ξ'.det * eC - G.det * Nn.det * E4

theorem gen_Z (m : ℕ) (T S d : R) (hT : T ∈ nonZeroDivisors R) (K Mι Mσ Pι Nι adj V Ug : Matrix (Fin N) (Fin N) R)
    (U : GL (Fin N) R) (hK : K * Mι = T ^ (2 * m) • U.val) (hσ : K * Mσ = S • (V * Ug))
    (hP : Pι * Mι = T ^ m • Nι) (hadj : adj * Nι = d • 1) :
    T ^ (2 * m) • (adj * Pι * Mσ) = (T ^ m * d * S) • (U⁻¹.val * (V * Ug)) := by
  have hc : K * (Mι * U⁻¹.val) = T ^ (2 * m) • 1 := by
    rw [← Matrix.mul_assoc, hK, Matrix.smul_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hc' := comm_of_mul (pow_mem hT _) hc
  calc T ^ (2 * m) • (adj * Pι * Mσ) = adj * Pι * ((T ^ (2 * m) • 1) * Mσ) := by
        rw [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]
    _ = adj * (Pι * Mι) * U⁻¹.val * (K * Mσ) := by rw [← hc']; simp only [Matrix.mul_assoc]
    _ = (T ^ m * S) • ((adj * Nι) * U⁻¹.val * (V * Ug)) := by
        rw [hP, hσ]; simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]; congr 1; ring
    _ = _ := by
        rw [hadj, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, smul_smul]; congr 1; ring

theorem matrix_map_smul_ringEnd (f : R →+* R) (s : R) (X : Matrix (Fin N) (Fin N) R) : (s • X).map f = f s • X.map f := by
  ext i j; simp

theorem gen_Zφ (φ σ : R →+* R) (hσφ : ∀ y, φ (σ y) = σ (φ y)) (adj P P' Nm AB : Matrix (Fin N) (Fin N) R)
    (s₁ s₂ : R) (hadj : adj.map φ = s₁ • adj) (hP : P.map φ = P * AB) (hN : Nm.map φ = s₂ • Nm)
    (hA : AB * P'.map φ = s₂ • P') (hAB : AB.map σ = AB) (hs₂ : σ s₂ = s₂) :
    (adj * P * (P' * Nm).map σ).map φ = (s₁ * s₂ * s₂) • (adj * P * (P' * Nm).map σ) := by
  have e0 : ((P' * Nm).map σ).map φ = ((P' * Nm).map φ).map σ := by
    rw [Matrix.map_map, Matrix.map_map]; congr 1; funext y; exact hσφ y
  have e1 : ((P' * Nm).map σ).map φ = s₂ • ((P'.map φ).map σ * Nm.map σ) := by
    rw [e0, Matrix.map_mul, hN, Matrix.map_mul, matrix_map_smul_ringEnd, hs₂, Matrix.mul_smul]
  have e2 : AB * (P'.map φ).map σ = s₂ • P'.map σ := by
    conv_lhs => rw [← hAB]
    rw [← Matrix.map_mul, hA, matrix_map_smul_ringEnd, hs₂]
  rw [Matrix.map_mul, Matrix.map_mul, hadj, hP, e1, Matrix.map_mul (L := P')]
  calc s₁ • adj * (P * AB) * (s₂ • ((P'.map φ).map σ * Nm.map σ))
      = (s₁ * s₂) • (adj * (P * ((AB * (P'.map φ).map σ) * Nm.map σ))) := by
        simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]; congr 1; ring
    _ = _ := by
        rw [e2]; simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]

theorem gen_σK (gD : R →+* R) (Δ G Mι Mιg U : Matrix (Fin N) (Fin N) R) (V : GL (Fin N) R) (T' : R)
    (hK : Δ * G * Mι = T' • U) (hG : G.map gD = G) (hV : V.val * Δ.map gD = Δ) (hMg : Mι.map gD = Mιg) :
    Δ * G * Mιg = gD T' • (V.val * U.map gD) := by
  have e := congrArg (fun X => X.map gD) hK
  simp only [Matrix.map_mul, hG, hMg, matrix_map_smul_ringEnd] at e
  rw [← hV]
  calc V.val * Δ.map gD * G * Mιg = V.val * (Δ.map gD * G * Mιg) := by simp only [Matrix.mul_assoc]
    _ = V.val * (gD T' • U.map gD) := by rw [e]
    _ = _ := Matrix.mul_smul _ _ _

end ArtinAllFieldsProofs.PeriodGaloisAction
