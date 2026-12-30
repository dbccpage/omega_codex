import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitSectionIntegrability.Integrability
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.CoreIntegrabilityPositiveCase
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL ArtinGaloisProofs.CoreIntegrability
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  {G : Glob F k} (Q : QL G)
variable {n r j : ℕ}

theorem sX_eJ_apply_of_lt_add (h2 : 2 * r < n) (hL : n < j + r) (i c : Fin n) : Q.sX n r (Q.eJ n r j) i c =
    if i = c then 1 else if j ≤ i.val ∧ c.val + (n - r) = i.val then 2 * Q.δv else 0 := by
  by_cases hic : i = c
  · simp [QL.sX, hic]
  simp only [QL.sX, Matrix.of_apply, if_neg hic]
  by_cases h : r ≤ i.val ∧ c.val < r
  · rw [dif_pos h]; simp only [QL.eJ]
    split_ifs with h3 h4 h4 <;> simp only [map_one, map_zero, mul_one, mul_zero] at * <;> omega
  · rw [dif_neg h, if_neg (by omega)]

theorem sX_eJ_mul_apply_of_lt_add (h2 : 2 * r < n) (hL : n < j + r) (A : Matrix (Fin n) (Fin n) Q.x.K) (i c : Fin n) :
    (Q.sX n r (Q.eJ n r j) * A) i c = A i c +
      if h : j ≤ i.val then 2 * Q.δv * A ⟨i.val - (n - r), by have := i.isLt; omega⟩ c else 0 := by
  rw [Matrix.mul_apply]
  by_cases h : j ≤ i.val
  · rw [dif_pos h]
    have hne : i ≠ ⟨i.val - (n - r), by have := i.isLt; omega⟩ := by simp only [ne_eq, Fin.ext_iff]; omega
    rw [Fintype.sum_eq_add i ⟨i.val - (n - r), by have := i.isLt; omega⟩ hne (fun x hx => by
      rw [sX_eJ_apply_of_lt_add Q h2 hL, if_neg (fun e => hx.1 e.symm),
        if_neg (fun e => hx.2 (Fin.ext (by show x.val = i.val - (n - r); omega))), zero_mul])]
    rw [sX_eJ_apply_of_lt_add Q h2 hL, sX_eJ_apply_of_lt_add Q h2 hL, if_pos rfl, if_neg hne,
      if_pos ⟨h, by show i.val - (n - r) + (n - r) = i.val; omega⟩, one_mul]
  · rw [dif_neg h, add_zero, Fintype.sum_eq_single i (fun x hx => by
      rw [sX_eJ_apply_of_lt_add Q h2 hL, if_neg (Ne.symm hx), if_neg (by omega), zero_mul]),
      sX_eJ_apply_of_lt_add Q h2 hL, if_pos rfl, one_mul]

section M
variable (X : Fin (j - r) × Fin r → Q.y.K) (yd : TYd n r j → Q.y.K) (yk : TYk n r j → Q.x.K)
  (zz : Fin r × Fin (n - j - 1) → Q.x.K) (z : Fin r → Q.x.K)

theorem sigma_U0_eq_neg_of_lt_add (hrj : r < j) (hL : n < j + r) (i c : Fin n) (hi : r ≤ i.val) (hic : i.val < c.val)
    (hk : ¬(j ≤ i.val ∧ j ≤ c.val)) : Q.σ (U0 Q n r j X yd yk i c) = -U0 Q n r j X yd yk i c := by
  have hne : i ≠ c := fun e => by subst e; omega
  simp only [U0, QL.uJ, Matrix.of_apply, if_neg hne]
  rw [dif_pos ⟨hi, by omega, hic⟩, dif_neg (by omega), map_mul, sig_d, sig_e]; ring

theorem U0_apply_TYd_of_lt_add (hrj : r < j) (hL : n < j + r) (d : TYd n r j) :
    U0 Q n r j X yd yk ⟨r + d.1.1.val, by have := d.1.1.isLt; omega⟩ ⟨r + d.1.2.val, by have := d.1.2.isLt; omega⟩ =
      Q.δv * Q.e.f (yd d) := by
  have h1 : d.1.1.val < d.1.2.val := d.2.1
  have h2 := d.2.2
  simp only [U0, QL.uJ, Matrix.of_apply]
  rw [if_neg (by simp only [ne_eq, Fin.ext_iff]; omega), dif_pos ⟨by omega, by omega, by omega⟩,
    dif_neg (by omega)]
  simp only [Nat.add_sub_cancel_left, Fin.eta, Prod.mk.eta, Subtype.coe_eta]

theorem U0_apply_TYk_of_lt_add (hrj : r < j) (hL : n < j + r) (e : TYk n r j) :
    U0 Q n r j X yd yk ⟨r + e.1.1.val, by have := e.1.1.isLt; omega⟩ ⟨r + e.1.2.val, by have := e.1.2.isLt; omega⟩ =
      yk e := by
  have h1 : e.1.1.val < e.1.2.val := e.2.1
  have h2 := e.2.2
  simp only [U0, QL.uJ, Matrix.of_apply]
  rw [if_neg (by simp only [ne_eq, Fin.ext_iff]; omega), dif_pos ⟨by omega, by omega, by omega⟩,
    dif_pos (by omega)]
  simp only [Nat.add_sub_cancel_left, Fin.eta, Prod.mk.eta, Subtype.coe_eta]

theorem U_X1 (hrj : r < j) (hjn : j < n) (p : Fin (j - r) × Fin r) :
    U0 Q n r j X yd yk ⟨r + p.1.val, by have := p.1.isLt; omega⟩ ⟨p.2.val, by have := p.2.isLt; omega⟩ =
      Q.δv * Q.e.f (X p) := by
  have h1 := p.1.isLt; have h2 := p.2.isLt
  simp only [U0, QL.uJ, Matrix.of_apply]
  rw [if_neg (by simp only [ne_eq, Fin.ext_iff]; omega), dif_neg (by omega), dif_pos ⟨by omega, by omega, by omega⟩]
  simp only [Nat.add_sub_cancel_left, Fin.eta, Prod.mk.eta]

theorem rowEq1 (h2 : 2 * r < n) (hrj : r < j) (hL : n < j + r) (i c : Fin n) :
    ∑ k, (U0 Q n r j X yd yk * NN Q n r j zz z) i k * TriangularityOrbitPoint Q n r j X yd yk zz z k c =
      Q.σ ((U0 Q n r j X yd yk * NN Q n r j zz z) i c) + (if h : j ≤ i.val then 2 * Q.δv *
        Q.σ ((U0 Q n r j X yd yk * NN Q n r j zz z) ⟨i.val - (n - r), by have := i.isLt; omega⟩ c) else 0) := by
  have e := congrFun (congrFun (mainEq Q X yd yk zz z hrj) i) c
  rw [Matrix.mul_apply, sX_eJ_mul_apply_of_lt_add Q h2 hL] at e
  exact e

theorem row_equation_conj (h2 : 2 * r < n) (hrj : r < j) (hL : n < j + r) (i c : Fin n) :
    ∑ k, U0 Q n r j X yd yk i k * H0 Q n r j X yd yk zz z k c =
      Q.σ (U0 Q n r j X yd yk i c) + (if h : j ≤ i.val then 2 * Q.δv *
        Q.σ (U0 Q n r j X yd yk ⟨i.val - (n - r), by have := i.isLt; omega⟩ c) else 0) := by
  have e := congrFun (congrFun (eq0 Q X yd yk zz z hrj) i) c
  rw [Matrix.mul_apply, sX_eJ_mul_apply_of_lt_add Q h2 hL] at e
  exact e

theorem H0_apply_of_row_lt (h2 : 2 * r < n) (hrj : r < j) (hL : n < j + r) (i c : Fin n) (hi : i.val < r) :
    H0 Q n r j X yd yk zz z i c = if i = c then 1 else 0 := by
  have e := row_equation_conj Q X yd yk zz z h2 hrj hL i c
  rw [Fintype.sum_eq_single i (fun x hx => by rw [U_top Q X yd yk i x hi, if_neg (Ne.symm hx), zero_mul]),
    U_top Q X yd yk i i hi, if_pos rfl, one_mul, dif_neg (by omega), add_zero, U_top Q X yd yk i c hi] at e
  rw [e]; split_ifs <;> simp

theorem H0_eq_zero_of_below_diag (h2 : 2 * r < n) (hrj : r < j) (hL : n < j + r) :
    ∀ t : ℕ, ∀ i : Fin n, n - i.val = t → ∀ c : Fin n, r ≤ c.val → c.val < i.val →
      H0 Q n r j X yd yk zz z i c = 0 := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  intro i hit c hc hci
  have e := row_equation_conj Q X yd yk zz z h2 hrj hL i c
  rw [Fintype.sum_eq_single i (fun x hx => by
      by_cases hx1 : x.val < r
      · rw [H0_apply_of_row_lt Q X yd yk zz z h2 hrj hL x c hx1, if_neg (by intro h; subst h; omega), mul_zero]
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

theorem H0_apply_self (h2 : 2 * r < n) (hrj : r < j) (hL : n < j + r) (c : Fin n) (hc : r ≤ c.val) :
    H0 Q n r j X yd yk zz z c c = 1 := by
  have e := row_equation_conj Q X yd yk zz z h2 hrj hL c c
  rw [Fintype.sum_eq_single c (fun x hx => by
      by_cases hx1 : x.val < r
      · rw [H0_apply_of_row_lt Q X yd yk zz z h2 hrj hL x c hx1, if_neg hx, mul_zero]
      · by_cases hx2 : x.val < c.val
        · rw [U_zero Q X yd yk c x (by omega) hx2 (Or.inl (by omega)), zero_mul]
        · rw [H0_eq_zero_of_below_diag Q X yd yk zz z h2 hrj hL _ x rfl c hc (by have := Fin.val_ne_of_ne hx; omega), mul_zero]),
    U_diag, one_mul, map_one] at e
  rw [e]
  split_ifs with h
  · rw [U_top Q X yd yk _ c (by simp only; omega), if_neg (by simp only [ne_eq, Fin.ext_iff]; omega), map_zero,
      mul_zero, add_zero]
  · rw [add_zero]
end M
end ArtinGaloisProofs.CoreIntegrabilityPositiveCase
