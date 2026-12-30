import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Main02
set_option autoImplicit false
open PadicHodge PadicHodge.W PadicHodge.G Matrix
noncomputable section
namespace ArtinAllFieldsProofs.CrystallineAdmissibility
variable {p : ℕ} [Fact p.Prime]

def CompanionMatrixOfRow {T : Type} [CommRing T] {N : ℕ} (a : Fin N → T) : Matrix (Fin N) (Fin N) T :=
  Matrix.of fun i j => if i.val = 0 then a j else if i.val = j.val + 1 then 1 else 0

def DlH {T : Type} [CommRing T] {N : ℕ} (x₀ x₁ y : T) (l₀ l₁ : Fin N → ℕ) : Matrix (Fin N) (Fin N) T :=
  x₀ • Matrix.diagonal (fun i => y ^ l₀ i) + x₁ • Matrix.diagonal (fun i => y ^ l₁ i)

def CompanionDiagonalMatrix {T : Type} [CommRing T] {N : ℕ} (x₀ x₁ y : T) (a : Fin N → T) (l₀ l₁ : Fin N → ℕ) :
    Matrix (Fin N) (Fin N) T :=
  (x₀ • CompanionMatrixOfRow a + x₁ • (1 : Matrix (Fin N) (Fin N) T)) * DlH x₀ x₁ y l₀ l₁

theorem idempotentPowerMatrix_eq_diagonal {T : Type} [CommRing T] {N : ℕ} (x₀ x₁ y : T) (l₀ l₁ : Fin N → ℕ) :
    DlH x₀ x₁ y l₀ l₁ = Matrix.diagonal (fun i => x₀ * y ^ l₀ i + x₁ * y ^ l₁ i) := by
  ext i j
  by_cases h : i = j
  · subst h; simp [DlH]
  · simp [DlH, Matrix.diagonal_apply_ne _ h]

theorem mul_eq_smul_one_comm_of_mem_nonZeroDivisors {T : Type} [CommRing T] {N : ℕ} (A Q : Matrix (Fin N) (Fin N) T) (s : T)
    (hs : s ∈ nonZeroDivisors T) (h : Q * A = s • (1 : Matrix (Fin N) (Fin N) T)) :
    A * Q = s • (1 : Matrix (Fin N) (Fin N) T) := by
  have hd : Q.det * A.det = s ^ N := by
    rw [← Matrix.det_mul, h, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  have hA : A.det ∈ nonZeroDivisors T := by
    refine mem_nonZeroDivisors_iff_right.2 fun x hx => ?_
    have := pow_mem hs N
    rw [← hd] at this
    exact (mem_nonZeroDivisors_iff_right.1 this) x (by rw [← mul_assoc, mul_comm x, mul_assoc, hx, mul_zero])
  have e1 : (A * Q - s • 1) * A = 0 := by
    rw [Matrix.sub_mul, Matrix.mul_assoc, h, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, sub_self]
  have e2 : (A * Q - s • 1) * (A * A.adjugate) = 0 := by rw [← Matrix.mul_assoc, e1, Matrix.zero_mul]
  rw [Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one] at e2
  have e3 : A * Q - s • 1 = 0 := by
    ext i j
    have := congrFun (congrFun e2 i) j
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at this
    exact (mem_nonZeroDivisors_iff_right.1 hA) _ (by rw [mul_comm]; exact this)
  exact sub_eq_zero.1 e3

theorem smul_cancel {T : Type} [CommRing T] {N M : ℕ} (s : T) (hs : s ∈ nonZeroDivisors T)
    (X X' : Matrix (Fin N) (Fin M) T) (h : s • X = s • X') : X = X' := by
  ext i j
  have := congrFun (congrFun h i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at this
  have h2 : (X i j - X' i j) * s = 0 := by rw [sub_mul, mul_comm, this, mul_comm, sub_self]
  exact sub_eq_zero.1 ((mem_nonZeroDivisors_iff_right.1 hs) _ h2)

theorem t_mem_nonZeroDivisors_periodRing (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] : tB p (OE E) ∈ nonZeroDivisors (BmaxPlusWithCoefficients p (OE E)) :=
  mem_nonZeroDivisors_iff_right.2 fun x hx => eq_zero_of_t_mul_eq_zero₂ (integers_isCoefficientRing E) x (by rw [mul_comm]; exact hx)

theorem prime_mul_tB_pow_mem_nonZeroDivisors (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (m : ℕ) :
    ((p : BmaxPlusWithCoefficients p (OE E)) * tB p (OE E)) ^ m ∈ nonZeroDivisors (BmaxPlusWithCoefficients p (OE E)) :=
  pow_mem (mul_mem (isUnit_p_bmaxPlusWithCoefficients (A := OE E)).mem_nonZeroDivisors (t_mem_nonZeroDivisors_periodRing E)) m

theorem phi_Y (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] {N : ℕ} (P P' M Ab : Matrix (Fin N) (Fin N) (BmaxPlusWithCoefficients p (OE E))) (m : ℕ)
    (hP : P.map (mφ p _).B = P * Ab) (hPP : P' * P = tB p (OE E) ^ m • (1 : Matrix (Fin N) (Fin N) _))
    (hM : M.map (mφ p _).B = (p : BmaxPlusWithCoefficients p (OE E)) ^ m • M) :
    Ab * (P' * M).map (mφ p _).B = (p : BmaxPlusWithCoefficients p (OE E)) ^ (2 * m) • (P' * M) := by
  have h1 : (P'.map (mφ p _).B * P) * Ab = ((p : BmaxPlusWithCoefficients p (OE E)) * tB p (OE E)) ^ m • (1 : Matrix (Fin N) (Fin N) _) := by
    rw [Matrix.mul_assoc, ← hP, ← Matrix.map_mul, hPP, Matrix.map_smul' _ _ _ (map_mul _),
      Matrix.map_one _ (map_zero _) (map_one _), map_pow, t_phi]
  have h2 := mul_eq_smul_one_comm_of_mem_nonZeroDivisors Ab _ _ (prime_mul_tB_pow_mem_nonZeroDivisors E m) h1
  have h3 : P * P' = tB p (OE E) ^ m • (1 : Matrix (Fin N) (Fin N) _) :=
    mul_eq_smul_one_comm_of_mem_nonZeroDivisors P P' _ (pow_mem (t_mem_nonZeroDivisors_periodRing E) m) hPP
  have h4 : tB p (OE E) ^ m • (Ab * P'.map (mφ p _).B) = tB p (OE E) ^ m • ((p : BmaxPlusWithCoefficients p (OE E)) ^ m • P') := by
    have := congrArg (· * P') h2
    simp only [Matrix.mul_assoc, h3, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul] at this
    rw [this, smul_smul, mul_pow, mul_comm]
  have h5 := smul_cancel _ (pow_mem (t_mem_nonZeroDivisors_periodRing E) m) _ _ h4
  rw [Matrix.map_mul, ← Matrix.mul_assoc, h5, hM, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_add, two_mul]

theorem iota_mul (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] {N : ℕ} (A B : Matrix (Fin N) (Fin N) (BmaxPlusWithCoefficients p (OE E))) :
    (A * B).map (iota p (OE E)) = A.map (iota p (OE E)) * B.map (iota p (OE E)) := by
  rw [← coe_bmaxToDeRham_eq_iota (integers_isCoefficientRing E), Matrix.map_mul]

end ArtinAllFieldsProofs.CrystallineAdmissibility
