import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.WhittakerGauges

open Matrix Finset

noncomputable section
namespace GeneralLinearForms.Proofs₂.PieriBound

variable {n : ℕ}

def UpperBidiagonalMatrix (z : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ := fun i j =>
  if j = i then z i else if j.val = i.val + 1 then 1 else 0

def ev (n : ℕ) : Fin n → ℂ := fun j => if j.val + 1 = n then 1 else 0

theorem Cm_low (z : Fin n → ℂ) {i j : Fin n} (h : j < i) : UpperBidiagonalMatrix z i j = 0 := by
  have h1 : j ≠ i := ne_of_lt h
  have h2 : j.val ≠ i.val + 1 := by have := Fin.lt_def.mp h; omega
  simp [UpperBidiagonalMatrix, h1, h2]

theorem det_Cm (z : Fin n → ℂ) : (UpperBidiagonalMatrix z).det = ∏ i, z i := by
  rw [det_of_isUpperTriangular]
  · simp [UpperBidiagonalMatrix]
  · intro i j h; exact Cm_low z h

theorem det_one_add (z : Fin n → ℂ) (x : ℂ) : (1 + x • UpperBidiagonalMatrix z).det = ∏ i, (1 + x * z i) := by
  rw [det_of_isUpperTriangular]
  · simp [UpperBidiagonalMatrix]
  · intro i j h
    have h1 : i ≠ j := (ne_of_lt h).symm
    simp only [Matrix.add_apply, Matrix.one_apply_ne h1, Matrix.smul_apply, Cm_low z (show j < i from h), smul_zero, add_zero]

def R (U : (Matrix (Fin n) (Fin n) ℂ)ˣ) (m : ℤ) : Fin n → ℂ :=
  ((U ^ m : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) *ᵥ ev n

def sh (k : Fin n) : ℤ := (n : ℤ) - 1 - k.val

def M (U : (Matrix (Fin n) (Fin n) ℂ)ˣ) (l : Fin n → ℤ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun k => R U (l k + sh k)

def pw (s : Finset (Fin n)) (B A : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ := Matrix.of (s.piecewise B A)

def ind (I : Finset (Fin n)) : Fin n → ℤ := fun j => if j ∈ I then 1 else 0

theorem R_succ (U : (Matrix (Fin n) (Fin n) ℂ)ˣ) (m : ℤ) : R U (m + 1) = (U : Matrix _ _ ℂ) *ᵥ R U m := by
  rw [R, R, add_comm, _root_.zpow_one_add, Units.val_mul, ← mulVec_mulVec]

theorem M_ind (U : (Matrix (Fin n) (Fin n) ℂ)ˣ) (l : Fin n → ℤ) (I : Finset (Fin n)) :
    M U (l + ind I) = pw I (Matrix.of fun k => (U : Matrix _ _ ℂ) *ᵥ M U l k) (M U l) := by
  funext k
  by_cases hk : k ∈ I
  · show R U ((l + ind I) k + sh k) = if k ∈ I then (U : Matrix _ _ ℂ) *ᵥ R U (l k + sh k) else R U (l k + sh k)
    rw [if_pos hk]
    show R U ((l + ind I) k + sh k) = (U : Matrix _ _ ℂ) *ᵥ R U (l k + sh k)
    rw [← R_succ]; congr 1; simp [ind, hk]; ring
  · show R U ((l + ind I) k + sh k) = if k ∈ I then (U : Matrix _ _ ℂ) *ᵥ R U (l k + sh k) else R U (l k + sh k)
    rw [if_neg hk]
    show R U ((l + ind I) k + sh k) = R U (l k + sh k)
    simp [ind, hk]

theorem det_expand (A B : Matrix (Fin n) (Fin n) ℂ) (x : ℂ) :
    (A + x • B).det = ∑ s : Finset (Fin n), x ^ s.card * (pw s B A).det := by
  calc (A + x • B).det = (detRowAlternating : (Fin n → ℂ) [⋀^Fin n]→ₗ[ℂ] ℂ).toMultilinearMap
        ((fun i => x • B i) + fun i => A i) := by rw [add_comm]; rfl
    _ = _ := by
      rw [MultilinearMap.map_add_univ]
      refine Finset.sum_congr rfl fun s _ => ?_
      have h2 : s.piecewise (fun i => x • B i) (fun i => A i) =
          s.piecewise (fun i => (fun _ => x) i • (s.piecewise (fun i => B i) (fun i => A i)) i)
            (s.piecewise (fun i => B i) (fun i => A i)) := by
        funext i
        by_cases hi : i ∈ s <;> simp [Finset.piecewise, hi]
      rw [h2, MultilinearMap.map_piecewise_smul, Finset.prod_const, smul_eq_mul]
      rfl

theorem coef (F G : Finset (Fin n) → ℂ) (h : ∀ x : ℂ, ∑ s, x ^ s.card * F s = ∑ s, x ^ s.card * G s) (i : ℕ) :
    ∑ s ∈ powersetCard i univ, F s = ∑ s ∈ powersetCard i univ, G s := by
  classical
  let p : Polynomial ℂ := ∑ s : Finset (Fin n), Polynomial.C (F s - G s) * Polynomial.X ^ s.card
  have hp : p = 0 := by
    apply Polynomial.funext
    intro x
    have hx := h x
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at hx
    simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_zero]
    rw [← hx]; exact Finset.sum_congr rfl fun s _ => by ring
  have hc := congrArg (fun q => Polynomial.coeff q i) hp
  simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at hc
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib, powersetCard_eq_filter, powerset_univ, Finset.sum_filter]
  refine (Finset.sum_congr rfl fun s _ => ?_).trans hc
  by_cases h1 : s.card = i
  · simp [h1]
  · simp [h1, Ne.symm h1]

theorem rule_M (U : (Matrix (Fin n) (Fin n) ℂ)ˣ) (z : Fin n → ℂ) (hU : (U : Matrix (Fin n) (Fin n) ℂ) = UpperBidiagonalMatrix z)
    (l : Fin n → ℤ) (i : ℕ) :
    ∑ I ∈ powersetCard i univ, (M U (l + ind I)).det = (∑ I ∈ powersetCard i univ, ∏ j ∈ I, z j) * (M U l).det := by
  rw [Finset.sum_mul]
  apply coef
  intro x
  have hB : (Matrix.of fun k => (U : Matrix _ _ ℂ) *ᵥ M U l k) = M U l * (U : Matrix _ _ ℂ)ᵀ := by
    ext k j; rw [Matrix.mul_apply]; simp only [Matrix.of_apply, Matrix.mulVec, dotProduct, transpose_apply]
    exact Finset.sum_congr rfl fun t _ => mul_comm _ _
  have e1 : ∑ s, x ^ s.card * (M U (l + ind s)).det =
      (M U l + x • (Matrix.of fun k => (U : Matrix _ _ ℂ) *ᵥ M U l k)).det := by
    rw [det_expand]; exact Finset.sum_congr rfl fun s _ => by rw [M_ind]
  have e2 : (M U l + x • (Matrix.of fun k => (U : Matrix _ _ ℂ) *ᵥ M U l k)).det = (M U l).det * ∏ j, (1 + x * z j) := by
    rw [hB, ← det_one_add z x, ← hU, ← det_transpose (1 + x • _), ← det_mul]
    congr 1
    rw [transpose_add, transpose_one, transpose_smul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul]
  rw [e1, e2, Finset.prod_one_add, powerset_univ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const]; ring

end GeneralLinearForms.Proofs₂.PieriBound
