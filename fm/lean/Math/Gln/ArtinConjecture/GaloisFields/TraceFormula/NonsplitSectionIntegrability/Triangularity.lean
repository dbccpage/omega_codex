import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitSectionIntegrability.OrbitPointEntries
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.CoreIntegrability
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  {G : Glob F k} (Q : QL G)
variable {n r j : ℕ}

theorem sX_eJ_mul_apply_of_add_le (h2 : 2 * r < n) (hjr : j + r ≤ n) (A : Matrix (Fin n) (Fin n) Q.x.K) (i c : Fin n) :
    (Q.sX n r (Q.eJ n r j) * A) i c = A i c +
      if h : n - r ≤ i.val then 2 * Q.δv * A ⟨i.val - (n - r), by have := i.isLt; omega⟩ c else 0 := by
  rw [Matrix.mul_apply]
  by_cases h : n - r ≤ i.val
  · rw [dif_pos h]
    have hne : i ≠ ⟨i.val - (n - r), by have := i.isLt; omega⟩ := by simp only [ne_eq, Fin.ext_iff]; omega
    rw [Fintype.sum_eq_add i ⟨i.val - (n - r), by have := i.isLt; omega⟩ hne (fun x hx => by
      rw [sX_eJ_apply_of_add_le Q h2 hjr, if_neg (fun e => hx.1 e.symm),
        if_neg (fun e => hx.2 (Fin.ext (by show x.val = i.val - (n - r); omega))), zero_mul])]
    rw [sX_eJ_apply_of_add_le Q h2 hjr, sX_eJ_apply_of_add_le Q h2 hjr, if_pos rfl, if_neg hne,
      if_pos ⟨h, by show i.val - (n - r) + (n - r) = i.val; omega⟩, one_mul]
  · rw [dif_neg h, add_zero, Fintype.sum_eq_single i (fun x hx => by
      rw [sX_eJ_apply_of_add_le Q h2 hjr, if_neg (Ne.symm hx), if_neg (by omega), zero_mul]),
      sX_eJ_apply_of_add_le Q h2 hjr, if_pos rfl, one_mul]

theorem barM_apply_eq_sigma {n : ℕ} (A : Matrix (Fin n) (Fin n) Q.x.K) (i c : Fin n) : Q.entrywiseConjugate A i c = Q.σ (A i c) := rfl

section M
variable (X : Fin (j - r) × Fin r → Q.y.K) (yd : TYd n r j → Q.y.K) (yk : TYk n r j → Q.x.K)
  (zz : Fin r × Fin (n - j - 1) → Q.x.K) (z : Fin r → Q.x.K)

theorem NN_apply_self (hrj : r < j) (c : Fin n) : NN Q n r j zz z c c = 1 := by
  by_cases hc : c.val < j
  · rw [NN_apply_of_col_lt Q zz z hrj c c hc, if_pos rfl]
  · rw [N_low Q zz z hrj c c (by omega), if_pos rfl]

theorem h_top (hrj : r < j) (i c : Fin n) (hi : i.val < r) :
    (U0 Q n r j X yd yk * NN Q n r j zz z) i c = NN Q n r j zz z i c := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single i (fun x hx => by
    rw [U_top Q X yd yk i x hi, if_neg (Ne.symm hx), zero_mul]), U_top Q X yd yk i i hi, if_pos rfl, one_mul]

theorem h_low (hrj : r < j) (i c : Fin n) (hi : j ≤ i.val) :
    (U0 Q n r j X yd yk * NN Q n r j zz z) i c = U0 Q n r j X yd yk i c := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single c (fun x hx => by
    by_cases hx' : x.val < r
    · rw [U_zero Q X yd yk i x (by omega) (by omega) (Or.inr hi), zero_mul]
    · rw [N_low Q zz z hrj x c (by omega), if_neg hx, mul_zero]), NN_apply_self Q zz z hrj, mul_one]

theorem h_unit (hrj : r < j) : IsUnit (U0 Q n r j X yd yk * NN Q n r j zz z).det := by
  rw [Matrix.det_mul, U_det Q X yd yk hrj, one_mul]
  exact Matrix.isUnit_det_of_right_inverse (N_inv Q zz z hrj)

def TriangularityOrbitPoint (n r j : ℕ) (X : Fin (j - r) × Fin r → Q.y.K) (yd : TYd n r j → Q.y.K) (yk : TYk n r j → Q.x.K)
    (zz : Fin r × Fin (n - j - 1) → Q.x.K) (z : Fin r → Q.x.K) : Matrix (Fin n) (Fin n) Q.x.K :=
  Q.act (Q.sX n r (Q.eJ n r j)) (U0 Q n r j X yd yk * NN Q n r j zz z)

theorem mainEq (hrj : r < j) :
    (U0 Q n r j X yd yk * NN Q n r j zz z) * TriangularityOrbitPoint Q n r j X yd yk zz z =
      Q.sX n r (Q.eJ n r j) * Q.entrywiseConjugate (U0 Q n r j X yd yk * NN Q n r j zz z) := by
  rw [TriangularityOrbitPoint, QL.act, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (h_unit Q X yd yk zz z hrj),
    Matrix.one_mul]

theorem rowEq (h2 : 2 * r < n) (hrj : r < j) (hjr : j + r ≤ n) (i c : Fin n) :
    ∑ k, (U0 Q n r j X yd yk * NN Q n r j zz z) i k * TriangularityOrbitPoint Q n r j X yd yk zz z k c =
      Q.σ ((U0 Q n r j X yd yk * NN Q n r j zz z) i c) + (if h : n - r ≤ i.val then 2 * Q.δv *
        Q.σ ((U0 Q n r j X yd yk * NN Q n r j zz z) ⟨i.val - (n - r), by have := i.isLt; omega⟩ c) else 0) := by
  have e := congrFun (congrFun (mainEq Q X yd yk zz z hrj) i) c
  rw [Matrix.mul_apply, sX_eJ_mul_apply_of_add_le Q h2 hjr] at e
  exact e

def H0 (n r j : ℕ) (X : Fin (j - r) × Fin r → Q.y.K) (yd : TYd n r j → Q.y.K) (yk : TYk n r j → Q.x.K)
    (zz : Fin r × Fin (n - j - 1) → Q.x.K) (z : Fin r → Q.x.K) : Matrix (Fin n) (Fin n) Q.x.K :=
  NN Q n r j zz z * TriangularityOrbitPoint Q n r j X yd yk zz z * Q.entrywiseConjugate (1 - (NN Q n r j zz z - 1))

theorem eq0 (hrj : r < j) :
    U0 Q n r j X yd yk * H0 Q n r j X yd yk zz z = Q.sX n r (Q.eJ n r j) * Q.entrywiseConjugate (U0 Q n r j X yd yk) := by
  have e := mainEq Q X yd yk zz z hrj
  unfold H0
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, e, barM_map_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← barM_map_mul,
    N_inv Q zz z hrj, barM_map_one, Matrix.mul_one]

theorem rowEq0 (h2 : 2 * r < n) (hrj : r < j) (hjr : j + r ≤ n) (i c : Fin n) :
    ∑ k, U0 Q n r j X yd yk i k * H0 Q n r j X yd yk zz z k c =
      Q.σ (U0 Q n r j X yd yk i c) + (if h : n - r ≤ i.val then 2 * Q.δv *
        Q.σ (U0 Q n r j X yd yk ⟨i.val - (n - r), by have := i.isLt; omega⟩ c) else 0) := by
  have e := congrFun (congrFun (eq0 Q X yd yk zz z hrj) i) c
  rw [Matrix.mul_apply, sX_eJ_mul_apply_of_add_le Q h2 hjr] at e
  exact e

theorem H0_top (h2 : 2 * r < n) (hrj : r < j) (hjr : j + r ≤ n) (i c : Fin n) (hi : i.val < r) :
    H0 Q n r j X yd yk zz z i c = if i = c then 1 else 0 := by
  have e := rowEq0 Q X yd yk zz z h2 hrj hjr i c
  rw [Fintype.sum_eq_single i (fun x hx => by rw [U_top Q X yd yk i x hi, if_neg (Ne.symm hx), zero_mul]),
    U_top Q X yd yk i i hi, if_pos rfl, one_mul, dif_neg (by omega), add_zero, U_top Q X yd yk i c hi] at e
  rw [e]; split_ifs <;> simp

theorem H0_tri (h2 : 2 * r < n) (hrj : r < j) (hjr : j + r ≤ n) :
    ∀ t : ℕ, ∀ i : Fin n, n - i.val = t → ∀ c : Fin n, r ≤ c.val → c.val < i.val →
      H0 Q n r j X yd yk zz z i c = 0 := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  intro i hit c hc hci
  have e := rowEq0 Q X yd yk zz z h2 hrj hjr i c
  rw [Fintype.sum_eq_single i (fun x hx => by
      by_cases hx1 : x.val < r
      · rw [H0_top Q X yd yk zz z h2 hrj hjr x c hx1, if_neg (by intro h; subst h; omega), mul_zero]
      · by_cases hx2 : x.val < i.val
        · rw [U_zero Q X yd yk i x (by omega) hx2 (Or.inl (by omega)), zero_mul]
        · rw [ih (n - x.val) (by have := Fin.val_ne_of_ne hx; have := x.isLt; omega) x rfl c hc
            (by have := Fin.val_ne_of_ne hx; omega), mul_zero]),
    U_diag, one_mul, U_zero Q X yd yk i c (by omega) hci (Or.inl hc), map_zero, zero_add] at e
  rw [e]
  split_ifs with h
  · rw [U_top Q X yd yk _ c (by simp only; omega), if_neg (by simp only [ne_eq, Fin.ext_iff]; omega), map_zero,
      mul_zero]
  · rfl

theorem H0_diag (h2 : 2 * r < n) (hrj : r < j) (hjr : j + r ≤ n) (c : Fin n) (hc : r ≤ c.val) :
    H0 Q n r j X yd yk zz z c c = 1 := by
  have e := rowEq0 Q X yd yk zz z h2 hrj hjr c c
  rw [Fintype.sum_eq_single c (fun x hx => by
      by_cases hx1 : x.val < r
      · rw [H0_top Q X yd yk zz z h2 hrj hjr x c hx1, if_neg hx, mul_zero]
      · by_cases hx2 : x.val < c.val
        · rw [U_zero Q X yd yk c x (by omega) hx2 (Or.inl (by omega)), zero_mul]
        · rw [H0_tri Q X yd yk zz z h2 hrj hjr _ x rfl c hc (by have := Fin.val_ne_of_ne hx; omega), mul_zero]),
    U_diag, one_mul, map_one] at e
  rw [e]
  split_ifs with h
  · rw [U_top Q X yd yk _ c (by simp only; omega), if_neg (by simp only [ne_eq, Fin.ext_iff]; omega), map_zero,
      mul_zero, add_zero]
  · rw [add_zero]
end M
end ArtinGaloisProofs.CoreIntegrability
