import Gln.ForMathlib.Elimination.Size
import Gln.ForMathlib.Height.Roots

open Set Height NumberField MvPolynomial

namespace Size

variable {g : ℕ}

theorem absoluteValue_le_of_mem_smallPolyValues {R : Type*} [CommRing R] [Nontrivial R]
    (v : AbsoluteValue R ℝ)
    {S : Set R} {M : ℝ} (hM : 1 ≤ M) (hS : ∀ c ∈ S, v c ≤ M) {a : R}
    (ha : a ∈ smallPolyValues g S) :
    v a ≤ (2 * M) ^ g := by
  simpa [mul_pow] using
    ha.seminorm_le_mul_pow v v.map_one.le hM hS

theorem valuation_le_of_mem_smallPolyValues {R Γ : Type*} [CommRing R]
    [LinearOrderedCommMonoidWithZero Γ]
    (v : Valuation R Γ) {S : Set R} {γ : Γ} (one_le : 1 ≤ γ) (hS : ∀ c ∈ S, v c ≤ γ) {a : R}
    (ha : a ∈ smallPolyValues g S) : v a ≤ γ ^ g := by
  rw [smallPolyValues, mem_ofPred] at ha
  generalize 2 ^ g = N at ha
  induction ha with
  | zero => simp
  | one => simp
  | neg _ ih => rwa [v.map_neg]
  | add _ _ iha ihb => exact v.map_add_le iha ihb
  | mul_left hx _ ih => grw [map_mul, pow_succ', hS _ hx, ih]
  | mono _ _ hd ih => exact ih.trans (pow_le_pow_right₀ one_le hd)

theorem abs_le_of_mem_smallPolyValues {K : Type*} [Field K] [NumberField K] (w : Place K)
    {S : Set K} {M : ℝ}
    (hM : 1 ≤ M) (hS : ∀ c ∈ S, w.abs c ≤ M) {a : K} (ha : a ∈ smallPolyValues g S) :
    w.abs a ≤ (2 ^ w.arch * M) ^ g := by
  cases w with
  | infinite v => simpa using absoluteValue_le_of_mem_smallPolyValues _ hM hS ha
  | finite v =>
    lift M to NNReal using zero_le_one.trans hM
    have le := valuation_le_of_mem_smallPolyValues
      (AbsoluteValue.toValuation _ (Place.isNonarchimedean_abs_finite v)) (γ := M) hM hS ha
    simpa [← NNReal.coe_le_coe] using le

theorem _root_.Real.log_two_le_one : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]

section Algebraic

variable {K ι κ : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] [Finite ι]
variable {c : ι → K} {a : K}

theorem affineLogHeight_le_of_mem_smallPolyValues [Finite κ] {u : κ → K}
    (hu : ∀ j, u j ∈ smallPolyValues g (range c)) :
    affineLogHeight u ≤ g * (affineLogHeight c + 1) := by
  obtain ⟨F, _, c, rfl⟩ := exists_numberField_tuple_eq_coe c
  have lifts (j : κ) : u j ∈ algebraMap F K '' smallPolyValues g (range c) := by
    rw [image_smallPolyValues, ← range_comp]
    exact hu j
  choose v mem eq using lifts
  have local_le (w : Place F) (M : ℝ) (hM : 1 ≤ M) (le : ∀ i, w.abs (c i) ≤ M) (j : κ) :
      w.abs (v j) ≤ (2 ^ g) ^ w.arch * M ^ g := by
    rw [pow_right_comm, ← mul_pow]
    exact abs_le_of_mem_smallPolyValues w hM (forall_mem_range.2 le) (mem j)
  rw [← funext eq, affineLogHeight_map, affineLogHeight_coe, mul_add]
  grw [affineLogHeight_le_of_forall_place (by positivity) g local_le, Real.posLog_pow,
    Real.posLog_eq_log (by norm_num), Real.log_two_le_one]

theorem absLogHeight₁_le_of_mem_smallRoots (ha : a ∈ smallRoots g (range c)) :
    absLogHeight₁ a ≤ 2 * g * (affineLogHeight c + 1) := by
  obtain ⟨P, ne, root, deg, coeff_mem⟩ := exists_polynomial_of_mem_smallRoots ha
  have height_le :
      absLogHeight (fun i : Fin (P.natDegree + 1) ↦ P.coeff i) ≤ g * (affineLogHeight c + 1) := by
    grw [absLogHeight_le_affineLogHeight,
      affineLogHeight_le_of_mem_smallPolyValues fun i : Fin _ ↦ coeff_mem i]
  have log_le : Real.log P.natDegree ≤ g * (affineLogHeight c + 1) := by
    grw [Real.log_le_self (by positivity), deg, ← affineLogHeight_nonneg c, zero_add, mul_one]
  linarith [Polynomial.absLogHeight₁_le_of_isRoot ne root]

theorem affineLogHeight_le_mul_of_mem_smallRoots {κ : Type*} [Finite κ] {y : κ → K}
    (hy : ∀ i, y i ∈ smallRoots g (range c)) :
    affineLogHeight y ≤ Nat.card κ * (2 * g) * (affineLogHeight c + 1) := by
  have := Fintype.ofFinite κ
  grw [affineLogHeight_le_sum, Nat.card_eq_fintype_card, mul_assoc, ← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun i _ ↦ absLogHeight₁_le_of_mem_smallRoots (hy i)

theorem absLogHeight₁_le_sum_of_mem_smallRoots {T : Finset K} (ha : a ∈ smallRoots g (T : Set K)) :
    absLogHeight₁ a ≤ 2 * g * (∑ c ∈ T, absLogHeight₁ c + 1) := by
  grw [absLogHeight₁_le_of_mem_smallRoots (c := ((↑) : T → K)) (g := g) (by simpa using ha),
    affineLogHeight_le_sum, T.sum_coe_sort]

theorem _root_.GrowthScale.affineLogHeight_add_one_le [Fintype κ] (σ : GrowthScale) {s : ℕ} {J : ℝ}
    (one_le : 1 ≤ J) {y : κ → K} (card : Fintype.card κ ≤ σ s)
    (height_le : ∀ l, absLogHeight₁ (y l) ≤ σ s * J) : affineLogHeight y + 1 ≤ σ (s + 2) * J :=
  calc _ ≤ σ s * (σ s * J) + J := by
        grw [affineLogHeight_le_sum, σ.sum_le_size_mul_of_card_le card (by positivity) height_le,
          one_le]
    _ = (σ s * σ s + 1) * J := by ring
    _ ≤ _ := by
        gcongr
        exact mod_cast σ.add_le (σ.mul_self_le s) (σ.one_le _)

end Algebraic

end Size
