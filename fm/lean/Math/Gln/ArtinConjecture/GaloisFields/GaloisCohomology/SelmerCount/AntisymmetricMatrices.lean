import Gln.ArtinConjecture.GaloisFields.Statements.Selmer.CountingLemmas
set_option autoImplicit false
open scoped Matrix
noncomputable section
namespace ArtinGaloisProofs.ComplexConjugationFixedMatrices

lemma card_lt (n : ℕ) : Nat.card {x : Fin n × Fin n // x.1 < x.2} = n * (n - 1) / 2 := by
  let e : {x : Fin n × Fin n // x.1 < x.2} ≃ Σ j : Fin n, (Finset.Iio j : Set (Fin n)) :=
    { toFun := fun x => ⟨x.1.2, x.1.1, by simpa using x.2⟩
      invFun := fun y => ⟨(y.2.1, y.1), by simpa using y.2.2⟩
      left_inv := fun x => rfl
      right_inv := fun y => rfl }
  rw [Nat.card_congr e, Nat.card_sigma]
  simp only [Nat.card_eq_fintype_card, Finset.coe_sort_coe, Fintype.card_coe, Fin.card_Iio]
  rw [Fin.sum_univ_eq_sum_range (fun i => i) n, Finset.sum_range_id]

variable {R : Type} [CommRing R]

lemma two_cancel (p m : ℕ) (hp : Odd p) (hm : (p : R) ^ m = 0) (a : R) (ha : a + a = 0) : a = 0 := by
  obtain ⟨k, rfl⟩ := hp
  have h1 : ((2 * k + 1 : ℕ) : R) * a = a := by
    push_cast
    linear_combination (k : R) * ha
  have h2 : ∀ j : ℕ, ((2 * k + 1 : ℕ) : R) ^ j * a = a := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, mul_assoc, h1, ih]
  rw [← h2 m, hm, zero_mul]

lemma card_antisymmetric_matrices {n : ℕ} (hR : ∀ a : R, a + a = 0 → a = 0) :
    Nat.card {y : Matrix (Fin n) (Fin n) R // yᵀ = -y} = Nat.card R ^ (n * (n - 1) / 2) := by
  have hd : ∀ y : Matrix (Fin n) (Fin n) R, yᵀ = -y → ∀ i, y i i = 0 := by
    intro y hy i
    have := congrFun (congrFun hy i) i
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at this
    exact hR _ (by rw [eq_neg_iff_add_eq_zero] at this; exact this)
  have ho : ∀ y : Matrix (Fin n) (Fin n) R, yᵀ = -y → ∀ i j, y j i = -y i j := by
    intro y hy i j
    have := congrFun (congrFun hy i) j
    simpa [Matrix.transpose_apply] using this
  let e : {y : Matrix (Fin n) (Fin n) R // yᵀ = -y} ≃ ({x : Fin n × Fin n // x.1 < x.2} → R) :=
    { toFun := fun y x => y.1 x.1.1 x.1.2
      invFun := fun f => ⟨Matrix.of fun i j => if h : i < j then f ⟨(i, j), h⟩ else if h' : j < i then -f ⟨(j, i), h'⟩ else 0, by
        ext i j
        simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply]
        rcases lt_trichotomy i j with h | rfl | h
        · simp [h, not_lt.2 h.le]
        · simp
        · simp [h, not_lt.2 h.le]⟩
      left_inv := by
        rintro ⟨y, hy⟩
        apply Subtype.ext
        ext i j
        rcases lt_trichotomy i j with h | rfl | h
        · simp [h]
        · simp [hd y hy]
        · simp [h, not_lt.2 h.le, ho y hy j i]
      right_inv := by
        intro f
        funext x
        simp [x.2] }
  rw [Nat.card_congr e, Nat.card_fun, card_lt]

lemma fixed_card {n : ℕ} (hR : ∀ a : R, a + a = 0 → a = 0) (X : GL (Fin n) R) (hX : X.valᵀ = X.val) :
    Nat.card {x : Matrix (Fin n) (Fin n) R // -(X.val * xᵀ * (X⁻¹).val) = x} = Nat.card R ^ (n * (n - 1) / 2) := by
  have h1 : X.val * (X⁻¹).val = 1 := Units.mul_inv X
  have h2 : (X⁻¹).val * X.val = 1 := Units.inv_mul X
  let e : Matrix (Fin n) (Fin n) R ≃ Matrix (Fin n) (Fin n) R :=
    { toFun := fun x => x * X.val
      invFun := fun y => y * (X⁻¹).val
      left_inv := fun x => by simp [Matrix.mul_assoc]
      right_inv := fun y => by simp [Matrix.mul_assoc] }
  rw [← card_antisymmetric_matrices hR]
  refine Nat.card_congr (e.subtypeEquiv fun x => ?_)
  show -(X.val * xᵀ * (X⁻¹).val) = x ↔ (x * X.val)ᵀ = -(x * X.val)
  rw [Matrix.transpose_mul, hX]
  constructor
  · intro h
    conv_rhs => rw [← h]
    simp [Matrix.mul_assoc]
  · intro h
    rw [h]
    simp [Matrix.mul_assoc]

end ArtinGaloisProofs.ComplexConjugationFixedMatrices
