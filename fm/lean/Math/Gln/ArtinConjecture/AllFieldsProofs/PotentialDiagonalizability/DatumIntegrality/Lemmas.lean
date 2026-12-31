import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.SpecialFibre
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Statements
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.MatrixIdentityNearUnits
open PadicHodge
open scoped Matrix
variable {p : ℕ} [Fact p.Prime]

theorem unif_dvd_p {E : PadicCoeffField p} {ϖ : OE E} (h : IsUnif E (ϖ : Qp p)) : ϖ ∣ (p : OE E) := by
  obtain ⟨-, hne, -, hmax⟩ := h
  have hpE : (p : Qp p) ∈ E := natCast_mem E p
  have hplt : ‖(p : Qp p)‖ < 1 := by
    have := PadicAlgCl.norm_extends p (p : ℚ_[p])
    simp only [map_natCast] at this
    rw [this]; exact Padic.norm_p_lt_one
  have hle := hmax _ hpE hplt
  have hϖE : (ϖ : Qp p) ∈ E := ϖ.2.1
  have hw : (p : Qp p) / (ϖ : Qp p) ∈ OE E := by
    refine ⟨div_mem hpE hϖE, ?_⟩
    rw [norm_div]
    exact div_le_one_of_le₀ hle (norm_nonneg _)
  refine ⟨⟨_, hw⟩, Subtype.ext ?_⟩
  simp only [Subalgebra.coe_mul]
  rw [mul_div_cancel₀ _ hne]
  rfl
section
variable {A : Type} [CommRing A] [Algebra ℤ_[p] A] {n : ℕ}

theorem cancel_right (hM : T.AmaxCoefficientProperties p A) (P Q : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)) (c : ℕ)
    (hPQ : P * Q = tB p A ^ c • (1 : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A))) (Y Z : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A))
    (h : Y * P = Z * P) : Y = Z := by
  have e := congrArg (· * Q) h
  simp only [Matrix.mul_assoc, hPQ, Matrix.mul_smul, Matrix.mul_one] at e
  ext i j
  have e2 := congrFun (congrFun e i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at e2
  exact (mul_cancel_left_mem_nonZeroDivisors (pow_mem hM.t_nzd c)).1 e2

theorem gal_t (hM : T.AmaxCoefficientProperties p A) (g : Γ p) (h : ℕ) :
    ∃ U U' : BmaxPlusWithCoefficients p A, (mσ A g).B (tB p A ^ h) = U * tB p A ^ h ∧ U' * U = 1 ∧
      (∃ w : AmaxWithCoefficients p A, U = algebraMap (AmaxWithCoefficients p A) (BmaxPlusWithCoefficients p A) w) ∧ (∃ w : AmaxWithCoefficients p A, U' = algebraMap (AmaxWithCoefficients p A) (BmaxPlusWithCoefficients p A) w) := by
  set χ := (cyclotomicCharacter (Qp p) p) g.toRingEquiv
  refine ⟨(rB p A ((iR p A) ((algebraMap ℤ_[p] (Ainf p)) ↑χ))) ^ h,
    (rB p A ((iR p A) ((algebraMap ℤ_[p] (Ainf p)) ↑χ⁻¹))) ^ h, ?_, ?_, ?_, ?_⟩
  · rw [map_pow, hM.t_σ g, mul_pow]
  · rw [← mul_pow, ← map_mul, ← map_mul, ← map_mul, Units.inv_mul, map_one, map_one, map_one, one_pow]
  · exact ⟨(algebraMap (AinfWithCoefficients p A) (AmaxWithCoefficients p A) ((iR p A) ((algebraMap ℤ_[p] (Ainf p)) ↑χ))) ^ h, by rw [map_pow]; rfl⟩
  · exact ⟨(algebraMap (AinfWithCoefficients p A) (AmaxWithCoefficients p A) ((iR p A) ((algebraMap ℤ_[p] (Ainf p)) ↑χ⁻¹))) ^ h, by rw [map_pow]; rfl⟩

theorem map_rel {B : Type} [CommRing B] (f : B →+* B) (T : B) (X P P' : Matrix (Fin n) (Fin n) B)
    (hrel : (T • (1 : Matrix (Fin n) (Fin n) B) + X) * P' = T • P) :
    (f T • (1 : Matrix (Fin n) (Fin n) B) + X.map f) * P'.map f = f T • P.map f := by
  have e := congrArg (fun M => M.map f) hrel
  simp only [Matrix.map_mul] at e
  have h0 : (T • (1 : Matrix (Fin n) (Fin n) B) + X).map f = (T • (1 : Matrix (Fin n) (Fin n) B)).map f + X.map f := by
    ext i j; simp [Matrix.map_apply]
  have h1 : (T • (1 : Matrix (Fin n) (Fin n) B)).map f = f T • (1 : Matrix (Fin n) (Fin n) B) := by
    ext i j; by_cases hij : i = j <;> simp [Matrix.map_apply, Matrix.smul_apply, hij]
  have h2 : (T • P).map f = f T • P.map f := by
    ext i j; simp [Matrix.map_apply, Matrix.smul_apply]
  rw [h0, h1, h2] at e
  exact e
end
end ArtinAllFieldsProofs.MatrixIdentityNearUnits
