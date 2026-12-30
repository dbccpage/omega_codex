import Gln.ZilberPink.Shimura.SiegelSpace.UnimodularLatticeEmbedding

set_option autoImplicit false
noncomputable section
namespace AbelianUniformBounds.P.ZarhinTrick₂
open Matrix ShimuraZilberPink.PS
open scoped Kronecker

section
variable {ι μ ν R : Type} [CommRing R]
def stk (φ : K8 → Matrix ι μ R) : Matrix (ι × K8) μ R := of fun a c => φ a.2 a.1 c
theorem stackedMatrix_mul [Fintype μ] (φ : K8 → Matrix ι μ R) (u : Matrix μ ν R) : stk φ * u = stk fun b => φ b * u := rfl
variable [Fintype ι]
theorem kronecker_one_mul_stackedMatrix (x : Matrix ι ι R) (φ : K8 → Matrix ι μ R) : x ⊗ₖ (1 : Matrix K8 K8 R) * stk φ = stk fun b => x * φ b := by
  ext a c; simp only [stk, mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, of_apply, one_apply, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
theorem transpose_stackedMatrix_mul_stackedMatrix (φ : K8 → Matrix ι μ R) (ψ : K8 → Matrix ι ν R) : (stk φ)ᵀ * stk ψ = ∑ b, (φ b)ᵀ * ψ b := by
  ext a c; simp only [stk, mul_apply, Fintype.sum_prod_type_right, transpose_apply, of_apply, Matrix.sum_apply]
variable [DecidableEq ι]
variable (ι) in
def cl (v : K8 → R) : Matrix (ι × K8) ι R := stk fun b => v b • 1
theorem mul_col (x : Matrix ι ι R) (v : K8 → R) : x ⊗ₖ (1 : Matrix K8 K8 R) * cl ι v = cl ι v * x := by
  simp only [cl, kronecker_one_mul_stackedMatrix, stackedMatrix_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
theorem col_mul (x : Matrix ι ι R) (v : K8 → R) : (cl ι v)ᵀ * x ⊗ₖ (1 : Matrix K8 K8 R) = x * (cl ι v)ᵀ := by
  have := congrArg transpose (mul_col xᵀ v)
  rwa [transpose_mul, transpose_mul, kronecker_transpose_eq, transpose_transpose, transpose_one] at this
end

variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem zarhin_integral_basis (S S' : Matrix ι ι ℚ) (z : IsIntegralRatMatrix S) (h : Sᵀ = -S) (hi : S' * S = 1) :
    ∃ (G : ℕ) (Q : Matrix (ι × K8) (Fin G ⊕ Fin G) ℚ) (Q' : Matrix (Fin G ⊕ Fin G) (ι × K8) ℚ) (v w : K8 → ℚ),
      Q * Q' = 1 ∧ Q' * Q = 1 ∧ Qᵀ * (S ⊗ₖ (1 : Matrix K8 K8 ℚ)) * Q = J (Fin G) ℚ ∧
      (∀ x : Matrix ι ι ℚ, IsIntegralRatMatrix x → IsIntegralRatMatrix (S * x * S') → IsIntegralRatMatrix (Q' * (x ⊗ₖ (1 : Matrix K8 K8 ℚ)) * Q)) ∧
      IsIntegralRatMatrix Q' ∧ IsIntegralRatMatrix (Q' * cl ι v) ∧ IsIntegralRatMatrix ((cl ι w)ᵀ * Q) ∧ (cl ι w)ᵀ * cl ι v = (1 : Matrix ι ι ℚ) := by
  obtain ⟨n, hn, zn⟩ := exists_isIntegralMatrix_nat_smul S'
  obtain ⟨s, rfl⟩ : ∃ s, n = s + 1 := ⟨n - 1, by omega⟩
  obtain ⟨p₁, p₂, q₁, q₂, ⟨z1, z2, z3, z4⟩, t1, t2, t3, t4, t5, t6, t7, -, t9⟩ := eight s
  generalize ((s + 1 : ℕ) : ℚ) = n at zn t6 t7
  have hi' : S * S' = 1 := mul_eq_one_comm.1 hi
  have a2 : S'ᵀ * S = -1 := by
    rw [← neg_eq_iff_eq_neg, ← mul_neg, ← h, ← transpose_mul, hi', transpose_one]
  have a3 : S' * Sᵀ = -1 := by rw [h, mul_neg, hi]
  obtain ⟨P, hP⟩ : ∃ P, P = S' ⊗ₖ p₁ + (1 : Matrix ι ι ℚ) ⊗ₖ p₂ := ⟨_, rfl⟩
  obtain ⟨P', hP'⟩ : ∃ P', P' = S ⊗ₖ q₁ + (1 : Matrix ι ι ℚ) ⊗ₖ q₂ := ⟨_, rfl⟩
  have d : ∀ x : Matrix ι ι ℚ, P' * (x ⊗ₖ (1 : Matrix K8 K8 ℚ)) * P = (S * x * S') ⊗ₖ q₁ + x ⊗ₖ p₂ := fun x => by
    simp only [hP, hP', add_mul, mul_add, ← mul_kronecker_mul, mul_one, one_mul, t1, t2, t3, t4, kronecker_zero,
      add_zero, zero_add]
  have d1 : P' * P = 1 := by
    have := d 1
    rwa [one_kronecker_one, mul_one, mul_one, hi', ← kronecker_add, t5, one_kronecker_one] at this
  have d2 : P * P' = 1 := mul_eq_one_comm.1 d1
  have e1 : Pᵀ * (S ⊗ₖ (1 : Matrix K8 K8 ℚ)) * P = (-1 * (n • S')) ⊗ₖ q₁ + (-1 : Matrix ι ι ℚ) ⊗ₖ (p₁ᵀ * p₂) +
      (1 : Matrix ι ι ℚ) ⊗ₖ (p₂ᵀ * p₁) + S ⊗ₖ (p₂ᵀ * p₂) := by
    simp only [hP, transpose_add, kronecker_transpose_eq, transpose_one, add_mul, mul_add, ← mul_kronecker_mul, mul_one, one_mul, a2, hi', t6,
      kronecker_smul, smul_kronecker, mul_smul_comm]
    abel
  have e2 : P' * (S' ⊗ₖ (1 : Matrix K8 K8 ℚ)) * P'ᵀ = Sᵀ ⊗ₖ (q₁ * q₁ᵀ) + (1 : Matrix ι ι ℚ) ⊗ₖ (q₁ * q₂ᵀ) +
      (-1 : Matrix ι ι ℚ) ⊗ₖ (q₂ * q₁ᵀ) + (n • S') ⊗ₖ p₂ := by
    simp only [hP', transpose_add, kronecker_transpose_eq, transpose_one, add_mul, mul_add, ← mul_kronecker_mul, mul_one, one_mul, a3, hi', t7,
      kronecker_smul, smul_kronecker]
    abel
  obtain ⟨G, R, R', r1, r2, r3, r4, r5⟩ := exists_integral_symplectic_basis (Pᵀ * (S ⊗ₖ (1 : Matrix K8 K8 ℚ)) * P)
    (P' * (S' ⊗ₖ (1 : Matrix K8 K8 ℚ)) * P'ᵀ)
    (by rw [e1]; exact ((((isIntegralMatrix_one.neg.mul zn).kr z3).add (isIntegralMatrix_one.neg.kr (z1.tr.mul z2))).add
      (isIntegralMatrix_one.kr (z2.tr.mul z1))).add (z.kr (z2.tr.mul z2)))
    (by rw [e2]; exact (((z.tr.kr (z3.mul z3.tr)).add (isIntegralMatrix_one.kr (z3.mul z4.tr))).add
      (isIntegralMatrix_one.neg.kr (z4.mul z3.tr))).add (zn.kr z2))
    (by
      have : (-S) ⊗ₖ (1 : Matrix K8 K8 ℚ) = -(S ⊗ₖ (1 : Matrix K8 K8 ℚ)) := by ext i j; simp
      rw [transpose_mul, transpose_mul, transpose_transpose, kronecker_transpose_eq, h, transpose_one, this, neg_mul, mul_neg, mul_assoc])
    (by
      rw [mul_assoc _ P'ᵀ, mul_assoc Pᵀ, ← mul_assoc P'ᵀ, ← transpose_mul, d2, transpose_one, one_mul, mul_assoc P',
        ← mul_assoc (S' ⊗ₖ _), ← mul_kronecker_mul, hi, mul_one, one_kronecker_one, one_mul, d1])
  have zq : IsIntegralRatMatrix (R' * P') := r2.mul (hP' ▸ (z.kr z3).add (isIntegralMatrix_one.kr z4))
  refine ⟨G, P * R, R' * P', fun b => p₂ b (.inr 0), q₂ (.inr 0), ?_, ?_, ?_, fun x x1 x2 => ?_, zq,
    zq.mul fun a c => mul_mem (z2 _ _) (isIntegralMatrix_one _ _), ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc R, r3, one_mul, d2]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc P', d1, Matrix.one_mul, r4]
  · rw [← r5, transpose_mul]; simp only [Matrix.mul_assoc]
  · have := (r2.mul ((x2.kr z3).add (x1.kr z2))).mul r1
    rw [← d] at this; simpa only [Matrix.mul_assoc] using this
  · have e : (cl ι (q₂ (.inr 0)))ᵀ = ((1 : Matrix ι ι ℚ) ⊗ₖ q₂).submatrix (·, .inr 0) id := by
      ext a c; simp [cl, stk, one_apply, eq_comm]
    have f : (1 : Matrix ι ι ℚ) ⊗ₖ q₂ * P = (1 : Matrix ι ι ℚ) ⊗ₖ p₂ := by
      simp only [hP, mul_add, ← mul_kronecker_mul, t3, t4, kronecker_zero, zero_add, one_mul]
    rw [← Matrix.mul_assoc, e]
    exact ((f ▸ isIntegralMatrix_one.kr z2 : IsIntegralRatMatrix ((1 : Matrix ι ι ℚ) ⊗ₖ q₂ * P)).sm (·, .inr 0) id).mul r1
  · rw [cl, cl, transpose_stackedMatrix_mul_stackedMatrix]
    simp only [transpose_smul, transpose_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul, ← Finset.sum_smul]
    rw [← t4, mul_apply] at t9
    simp only [mul_comm (p₂ _ _), t9, one_smul]

section
variable {a b c d : Type} {D : ℕ} {n m : ℤ}
def V (D : ℕ) (n : ℤ) (A : Matrix a b ℚ) : Prop := IsIntegralRatMatrix ((D : ℚ) ^ n • A)
theorem v0 {A : Matrix a b ℚ} : V D 0 A ↔ IsIntegralRatMatrix A := by rw [V, zpow_zero, one_smul]
theorem V.sub {A B : Matrix a b ℚ} (h : V D n A) (k : V D n B) : V D n (A - B) := by rw [V, smul_sub]; exact IsIntegralRatMatrix.sub h k
theorem V.tr {A : Matrix a b ℚ} (h : V D n A) : V D n Aᵀ := IsIntegralRatMatrix.tr h
theorem V.sm {A : Matrix a b ℚ} (h : V D n A) (e : c → a) (f : d → b) : V D n (A.submatrix e f) := IsIntegralRatMatrix.sm h e f
theorem V.mul [Fintype b] (o : 0 < D) {A : Matrix a b ℚ} {B : Matrix b c ℚ} (h : V D n A) (k : V D m B) : V D (n + m) (A * B) := by
  have := IsIntegralRatMatrix.mul h k
  rwa [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← zpow_add₀ (Nat.cast_ne_zero.2 o.ne')] at this
theorem V.zi (o : 0 < D) {A : Matrix a b ℚ} (h : V D n A) (l : n ≤ 0) : IsIntegralRatMatrix A := by
  obtain ⟨k, rfl⟩ := Int.exists_eq_neg_ofNat l
  have := IsIntegralRatMatrix.smul h (D ^ k)
  rwa [smul_smul, Nat.cast_pow, ← zpow_natCast, ← zpow_add₀ (Nat.cast_ne_zero.2 o.ne'), add_neg_cancel, zpow_zero, one_smul] at this
theorem v_den [Fintype a] [Fintype b] (A : Matrix a b ℚ) : ∃ n > 0, ∀ D, n ∣ D → V D 1 A := by
  obtain ⟨n, o, z⟩ := exists_isIntegralMatrix_nat_smul A
  refine ⟨n, o, ?_⟩
  rintro _ ⟨k, rfl⟩
  have := z.smul k
  rwa [V, zpow_one, Nat.cast_mul, mul_comm, ← smul_smul]
theorem v_dvd (o : 0 < D) {N : ℕ} (h : D ^ 3 ∣ N) {A B : Matrix a b ℤ} (k : ∀ i j, (N : ℤ) ∣ (A - B) i j) : V D (-3) (zm A - zm B) := fun i j => by
  obtain ⟨t, e⟩ := (Int.natCast_dvd_natCast.2 h).trans (k i j)
  refine ⟨t, ?_⟩
  have e' := congrArg (Int.cast : ℤ → ℚ) e
  have : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.2 o.ne'
  simp only [Matrix.sub_apply, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Nat.cast_pow, Int.cast_pow] at e'
  simp only [Matrix.smul_apply, Matrix.sub_apply, zm, map_apply, e', smul_eq_mul, eq_intCast]
  field_simp
def rc (A : Matrix a b ℚ) : Matrix a b ℝ := A.map (Rat.cast : ℚ → ℝ)
theorem rc_mul [Fintype b] (A : Matrix a b ℚ) (B : Matrix b c ℚ) : rc (A * B) = rc A * rc B := Matrix.map_mul (f := Rat.castHom ℝ)
theorem rc_one [DecidableEq a] : rc (1 : Matrix a a ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
theorem rc_col (v : K8 → ℚ) : rc (cl ι v) = cl ι fun b => (v b : ℝ) := by
  ext i j; simp only [rc, cl, stk, map_apply, of_apply, Matrix.smul_apply, one_apply, smul_eq_mul]; split_ifs <;> simp
end

theorem deep {μ : Type} [Fintype μ] {D : ℕ} (o : 0 < D) {S S' r r' : Matrix ι ι ℚ} {Φ : Matrix (ι × K8) μ ℚ} {Ψ : Matrix μ (ι × K8) ℚ} {U : Matrix μ μ ℚ} {k : ℤ}
    (i : S * S' = 1) (j : Φ * Ψ = 1) (zS : IsIntegralRatMatrix S) (zr : IsIntegralRatMatrix r) (zr' : IsIntegralRatMatrix r') (vS : V D 1 S') (vΨ : V D 1 Ψ) (c1 : V D (-2) (Φ * U - r ⊗ₖ (1 : Matrix K8 K8 ℚ) * Φ))
    (c2 : V D (-3) (Uᵀ * (Φᵀ * S ⊗ₖ (1 : Matrix K8 K8 ℚ) * Φ) * U - k • (Φᵀ * S ⊗ₖ (1 : Matrix K8 K8 ℚ) * Φ))) (c3 : V D (-3) (r * r' - 1)) :
    V D (-1) (Φ * U * Ψ - r ⊗ₖ (1 : Matrix K8 K8 ℚ)) ∧ IsIntegralRatMatrix (S * r * S') := by
  have y : V D (-1) (Φ * U * Ψ - r ⊗ₖ (1 : Matrix K8 K8 ℚ)) := by
    have := c1.mul o vΨ
    rwa [Matrix.sub_mul, Matrix.mul_assoc _ Φ, j, Matrix.mul_one] at this
  have x : V D (-1) ((Φ * U * Ψ)ᵀ * S ⊗ₖ (1 : Matrix K8 K8 ℚ) * (Φ * U * Ψ) - k • S ⊗ₖ (1 : Matrix K8 K8 ℚ)) := by
    have : V D (-1) _ := (vΨ.tr.mul o c2).mul o vΨ
    have e : Ψᵀ * (Φᵀ * S ⊗ₖ (1 : Matrix K8 K8 ℚ) * Φ) * Ψ = S ⊗ₖ (1 : Matrix K8 K8 ℚ) := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, j, Matrix.mul_one, ← Matrix.mul_assoc, ← transpose_mul, j, transpose_one, Matrix.one_mul]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, e] at this
    simpa only [transpose_mul, Matrix.mul_assoc] using this
  generalize Φ * U * Ψ = X at x y
  have zR := zr.kr (isIntegralMatrix_one (a := K8))
  have zX : IsIntegralRatMatrix X := sub_add_cancel X _ ▸ (y.zi o (by omega)).add zR
  have vE : V D 0 _ := v0.2 (zS.kr (isIntegralMatrix_one (a := K8)))
  have w := ((x.sub ((y.tr.mul o vE).mul o (v0.2 zX))).sub (((v0.2 zR.tr).mul o vE).mul o y)).sm (·, .inr 0) (·, .inr 0)
  have e : Xᵀ * S ⊗ₖ (1 : Matrix K8 K8 ℚ) * X - k • S ⊗ₖ (1 : Matrix K8 K8 ℚ) - (X - r ⊗ₖ 1)ᵀ * S ⊗ₖ (1 : Matrix K8 K8 ℚ) * X -
      (r ⊗ₖ (1 : Matrix K8 K8 ℚ))ᵀ * S ⊗ₖ (1 : Matrix K8 K8 ℚ) * (X - r ⊗ₖ 1) = (rᵀ * S * r) ⊗ₖ (1 : Matrix K8 K8 ℚ) - k • S ⊗ₖ (1 : Matrix K8 K8 ℚ) := by
    rw [show (rᵀ * S * r) ⊗ₖ (1 : Matrix K8 K8 ℚ) = (r ⊗ₖ (1 : Matrix K8 K8 ℚ))ᵀ * S ⊗ₖ (1 : Matrix K8 K8 ℚ) * r ⊗ₖ (1 : Matrix K8 K8 ℚ) by
      simp only [kronecker_transpose_eq, transpose_one, ← mul_kronecker_mul, mul_one], transpose_sub]
    noncomm_ring
  rw [e, show ((rᵀ * S * r) ⊗ₖ (1 : Matrix K8 K8 ℚ) - k • S ⊗ₖ (1 : Matrix K8 K8 ℚ)).submatrix (·, Sum.inr 0) (·, Sum.inr 0) = rᵀ * S * r - k • S by
    ext a b; simp only [submatrix_apply, Matrix.sub_apply, Matrix.smul_apply, kroneckerMap_apply, one_apply_eq, mul_one]] at w
  have zk : IsIntegralRatMatrix (k • r'ᵀ) := fun a b => zsmul_mem (zr' b a) k
  have := (((((v0.2 zr'.tr).mul o w).mul o vS).zi o (by omega)).add zk).sub ((((c3.tr.mul o (v0.2 zS)).mul o (v0.2 zr)).mul o vS).zi o (by omega))
  refine ⟨y, ?_⟩
  convert this using 1
  rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc r'ᵀ S, i, mul_one, transpose_sub, transpose_mul, transpose_one]
  noncomm_ring

theorem core {E : Matrix ι ι ℚ} {h : ℕ} (hh : h = 4 * Fintype.card ι) {φ : Fin 8 → Matrix ι (Fin h ⊕ Fin h) ℤ} (hE : Eᵀ = -E) (hJ : ∑ i, (zm (φ i))ᵀ * E * zm (φ i) = J (Fin h) ℚ) :
    ∃ α ∈ symplecticGroup (Fin h) ℚ, (∃ (a : Matrix (Fin h ⊕ Fin h) ι ℤ) (b : Matrix ι (Fin h ⊕ Fin h) ℤ), b * a = 1 ∧ ∀ (j : Matrix ι ι ℝ) (x y : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) ℝ),
      (∀ i, rc (zm (φ i)) * x = j * rc (zm (φ i))) → rc α * x = y * rc α → rc (zm a) * j = y * rc (zm a) ∧ rc (zm b) * y = j * rc (zm b)) ∧
    ∃ N₀ > 0, ∀ N : ℕ, N₀ ∣ N → ∀ (U : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) ℤ) (r r' : Matrix ι ι ℤ) (c : ℤ), (∀ i a b, (N : ℤ) ∣ (φ i * U - r * φ i) a b) →
      (∀ a b, (N : ℤ) ∣ (Uᵀ * J (Fin h) ℤ * U - c • J (Fin h) ℤ) a b) → (∀ a b, (N : ℤ) ∣ (r * r' - 1) a b) → IsIntegralRatMatrix (α * zm U * α⁻¹) := by
  obtain ⟨m, m0, zE⟩ := exists_isIntegralMatrix_nat_smul E
  have m0' : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 m0.ne'
  obtain ⟨S, hS⟩ : ∃ S, S = (m : ℚ) • (m : ℚ) • E := ⟨_, rfl⟩
  have zS : IsIntegralRatMatrix S := hS ▸ zE.smul m
  obtain ⟨e⟩ : Nonempty (K8 ≃ Fin 8) := ⟨finSumFinEquiv⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ, Φ = (m : ℚ)⁻¹ • zm (stk fun b => φ (e b)) := ⟨_, rfl⟩
  have f1 : Φᵀ * S ⊗ₖ (1 : Matrix K8 K8 ℚ) * Φ = J _ ℚ := by
    rw [← hJ, ← e.sum_comp, hΦ, hS]
    simp only [transpose_smul, smul_kronecker, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    rw [show zm (stk fun b => φ (e b)) = stk fun b => zm (φ (e b)) from rfl, kronecker_one_mul_stackedMatrix, transpose_stackedMatrix_mul_stackedMatrix]
    convert one_smul ℚ _ using 2
    field_simp
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ, Ψ = -J (Fin h) ℚ * Φᵀ * S ⊗ₖ (1 : Matrix K8 K8 ℚ) := ⟨_, rfl⟩
  have f2 : Ψ * Φ = 1 := by rw [hΨ, Matrix.mul_assoc (-J _ ℚ), Matrix.mul_assoc (-J _ ℚ), f1, neg_mul, J_squared, neg_neg]
  have f3 : Φ * Ψ = 1 := (mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq (by simp [hh]; ring))).1 f2
  obtain ⟨S', f4⟩ : ∃ S' : Matrix ι ι ℚ, S' * S = 1 := ⟨(Φ * (-J (Fin h) ℚ * Φᵀ)).submatrix (·, .inr 0) (·, .inr 0), by
    rw [hΨ, ← Matrix.mul_assoc] at f3
    generalize Φ * (-J (Fin h) ℚ * Φᵀ) = T at f3
    ext a b
    simpa [mul_apply, Fintype.sum_prod_type, one_apply, -Fintype.sum_sum_type] using congrFun (congrFun f3 (a, .inr 0)) (b, .inr 0)⟩
  obtain ⟨G, Q, Q', v, w, q1, q2, q3, q4, q5, q6, q7, q8⟩ := zarhin_integral_basis S S' zS (by rw [hS, transpose_smul, transpose_smul, hE, smul_neg, smul_neg]) f4
  obtain rfl : G = h := by
    have := trace_mul_comm Q Q'
    rw [q1, q2, trace_one, trace_one, Nat.cast_inj] at this
    simp at this; omega
  have iv : Q' * Φ * (Ψ * Q) = 1 := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc Φ, f3, Matrix.one_mul, q2]
  refine ⟨Q' * Φ, SymplecticGroup.mem_iff'.2 ?_, ?_, ?_⟩
  · have : Q * (Q' * Φ) = Φ := by rw [← Matrix.mul_assoc, q1, Matrix.one_mul]
    rw [← this, transpose_mul] at f1
    conv_lhs => rw [← q3]
    simpa only [Matrix.mul_assoc] using f1
  · obtain ⟨a, ha⟩ := q6.ex
    obtain ⟨b, hb⟩ := q7.ex
    refine ⟨a, b, intCastMatrix_inj (by rw [intCastMatrix_mul, ha, hb, intMatrixCast_one, Matrix.mul_assoc, ← Matrix.mul_assoc Q, q1, Matrix.one_mul, q8]), fun j x y hj s2 => ?_⟩
    have g1 : rc Φ * x = j ⊗ₖ (1 : Matrix K8 K8 ℝ) * rc Φ := by
      rw [show rc Φ = (m : ℝ)⁻¹ • stk fun b => rc (zm (φ (e b))) by rw [hΦ]; ext; simp [rc, zm, stk], Matrix.smul_mul, Matrix.mul_smul, kronecker_one_mul_stackedMatrix, stackedMatrix_mul]
      simp only [hj]
    have g2 : y = rc Q' * (j ⊗ₖ (1 : Matrix K8 K8 ℝ) * rc Q) := by
      rw [← mul_one y, ← rc_one, ← iv, rc_mul, ← mul_assoc, ← s2, rc_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (rc Φ), g1, Matrix.mul_assoc,
        ← rc_mul, ← Matrix.mul_assoc Φ, f3, Matrix.one_mul]
    constructor
    · rw [g2, ha, Matrix.mul_assoc, Matrix.mul_assoc, ← rc_mul, ← Matrix.mul_assoc Q, q1, Matrix.one_mul, rc_mul, rc_col, mul_col, Matrix.mul_assoc]
    · rw [g2, hb, ← Matrix.mul_assoc, ← rc_mul, Matrix.mul_assoc _ Q, q1, Matrix.mul_one, rc_mul, show rc (cl ι w)ᵀ = (rc (cl ι w))ᵀ from rfl, rc_col,
        ← Matrix.mul_assoc, col_mul, Matrix.mul_assoc]
  obtain ⟨n1, o1, v1⟩ := v_den S'
  obtain ⟨n2, o2, v2⟩ := v_den Ψ
  obtain ⟨n3, o3, v3⟩ := v_den Q
  obtain ⟨n4, o4, v4⟩ := v_den ((m : ℚ)⁻¹ • (1 : Matrix (ι × K8) (ι × K8) ℚ))
  have o : 0 < n1 * n2 * n3 * n4 := by positivity
  refine ⟨_, pow_pos o 3, fun N dv U r r' c d1 d2 d3 => ?_⟩
  have c1 := (v4 _ (Dvd.intro_left _ rfl)).mul o (v_dvd o dv (A := (stk fun b => φ (e b)) * U) (B := r ⊗ₖ (1 : Matrix K8 K8 ℤ) * stk fun b => φ (e b)) fun a b => by
    rw [kronecker_one_mul_stackedMatrix]; exact d1 (e a.2) a.1 b)
  rw [Matrix.smul_mul, Matrix.one_mul, smul_sub, intCastMatrix_mul, intCastMatrix_mul, ← Matrix.smul_mul, ← Matrix.mul_smul, ← hΦ,
    show zm (r ⊗ₖ (1 : Matrix K8 K8 ℤ)) = zm r ⊗ₖ (1 : Matrix K8 K8 ℚ) by rw [← intMatrixCast_one]; ext; exact Int.cast_mul _ _] at c1
  have c2 := v_dvd o dv d2
  rw [intCastMatrix_mul, intCastMatrix_mul, show zm (c • J (Fin G) ℤ) = c • zm (J (Fin G) ℤ) by ext; exact (Int.cast_mul _ _).trans (zsmul_eq_mul _ _).symm, intCastMatrix_symplecticJ, ← f1] at c2
  have c3 := v_dvd o dv d3
  rw [intCastMatrix_mul, intMatrixCast_one] at c3
  obtain ⟨y, z⟩ := deep o (mul_eq_one_comm.1 f4) f3 zS (isIntegralMatrix_intCast r) (isIntegralMatrix_intCast r') (v1 _ ⟨n2 * n3 * n4, by ring⟩) (v2 _ ⟨n1 * n3 * n4, by ring⟩) c1 c2 c3
  have := ((((v0.2 q5).mul o y).mul o (v3 _ ⟨n1 * n2 * n4, by ring⟩)).zi o (by omega)).add (q4 _ (isIntegralMatrix_intCast r) z)
  rw [Matrix.mul_sub, Matrix.sub_mul, sub_add_cancel] at this
  rw [inv_eq_right_inv iv]
  simpa only [Matrix.mul_assoc] using this
end AbelianUniformBounds.P.ZarhinTrick₂
