import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.SymplecticBasic
import Gln.Functoriality.SmallRank.AutomorphicForms.CellEstimates.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.IntermediateStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.CellEstimates.Telescoping
section
open Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace AdelicSymplecticBasics
variable {K : Type} [Field K] {A : AbsoluteValue K ℝ} {n : ℕ}

def EntriesBoundedBy₂ (A : AbsoluteValue K ℝ) {m k : Type} (M : Matrix m k K) (x : ℝ) : Prop := ∀ i j, A (M i j) ≤ x

theorem nonarchimedean_sum_le (hA : IsNonarchimedean A) {ι : Type} (s : Finset ι) (f : ι → K) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i ∈ s, A (f i) ≤ C) : A (∑ i ∈ s, f i) ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hC
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hA _ _).trans (max_le (h a (by simp)) (ih fun i hi => h i (by simp [hi])))
theorem EntriesBoundedBy₂.mul (hA : IsNonarchimedean A) {m k l : Type} [Fintype k] {M : Matrix m k K}
    {N : Matrix k l K} {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hM : EntriesBoundedBy₂ A M x) (hN : EntriesBoundedBy₂ A N y) :
    EntriesBoundedBy₂ A (M * N) (x * y) := fun i j => by
  rw [mul_apply]
  refine nonarchimedean_sum_le hA _ _ (by positivity) fun t _ => ?_
  rw [map_mul]; exact mul_le_mul (hM _ _) (hN _ _) (A.nonneg _) hx
theorem EntriesBoundedBy₂.entries_le_one_mul (hA : IsNonarchimedean A) {m k l : Type} [Fintype k] {M : Matrix m k K}
    {N : Matrix k l K} (hM : EntriesBoundedBy₂ A M 1) (hN : EntriesBoundedBy₂ A N 1) : EntriesBoundedBy₂ A (M * N) 1 := by
  simpa using hM.mul hA zero_le_one zero_le_one hN
theorem EntriesBoundedBy₂.add (hA : IsNonarchimedean A) {m k : Type} {M N : Matrix m k K} {x : ℝ}
    (hM : EntriesBoundedBy₂ A M x) (hN : EntriesBoundedBy₂ A N x) : EntriesBoundedBy₂ A (M + N) x := fun i j =>
  (hA _ _).trans (max_le (hM i j) (hN i j))
theorem EntriesBoundedBy₂.neg {m k : Type} {M : Matrix m k K} {x : ℝ} (hM : EntriesBoundedBy₂ A M x) : EntriesBoundedBy₂ A (-M) x :=
  fun i j => by simpa using hM i j
theorem EntriesBoundedBy₂.tr {m k : Type} {M : Matrix m k K} {x : ℝ} (hM : EntriesBoundedBy₂ A M x) : EntriesBoundedBy₂ A Mᵀ x :=
  fun i j => hM j i
theorem EntriesBoundedBy₂.mono {m k : Type} {M : Matrix m k K} {x y : ℝ} (hM : EntriesBoundedBy₂ A M x) (h : x ≤ y) : EntriesBoundedBy₂ A M y :=
  fun i j => (hM i j).trans h
theorem EntriesBoundedBy₂.one {m : Type} [DecidableEq m] : EntriesBoundedBy₂ A (1 : Matrix m m K) 1 := fun i j => by
  rw [one_apply]; split_ifs <;> simp
theorem EntriesBoundedBy₂.det (hA : IsNonarchimedean A) {m : Type} [Fintype m] [DecidableEq m] {M : Matrix m m K}
    {x : ℝ} (hx : 0 ≤ x) (hM : EntriesBoundedBy₂ A M x) : A M.det ≤ x ^ Fintype.card m := by
  rw [det_apply']
  refine nonarchimedean_sum_le hA _ _ (by positivity) fun σ _ => ?_
  have : A (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : K) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [map_mul, this, one_mul, map_prod, ← Finset.card_univ, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => A.nonneg _) fun i _ => hM _ _

def IsIntegralUnitMatrix (A : AbsoluteValue K ℝ) (κ : Matrix (Fin n) (Fin n) K) : Prop :=
  EntriesBoundedBy₂ A κ 1 ∧ ∃ κ', EntriesBoundedBy₂ A κ' 1 ∧ κ * κ' = 1
theorem IsIntegralUnitMatrix.mul (hA : IsNonarchimedean A) {a b : Matrix (Fin n) (Fin n) K} (ha : IsIntegralUnitMatrix A a)
    (hb : IsIntegralUnitMatrix A b) : IsIntegralUnitMatrix A (a * b) := by
  obtain ⟨h1, a', h2, h3⟩ := ha
  obtain ⟨h4, b', h5, h6⟩ := hb
  exact ⟨h1.entries_le_one_mul hA h4, b' * a', h5.entries_le_one_mul hA h2, by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc b, h6, Matrix.one_mul, h3]⟩

theorem col_step (hA : IsNonarchimedean A) (M : Matrix (Fin n) (Fin n) K) (k : Fin n)
    (h : ∀ i j, k < i → j < i → M i j = 0) :
    ∃ E : Matrix (Fin n) (Fin n) K, IsIntegralUnitMatrix A E ∧ ∀ i j, k ≤ i → j < i → (M * E) i j = 0 := by
  obtain ⟨j0, hj0, hmax⟩ := (Finset.Iic k).exists_max_image (fun j => A (M k j)) ⟨k, by simp⟩
  simp only [Finset.mem_Iic] at hj0 hmax
  let σ := Equiv.swap j0 k
  have hσ : ∀ j, j ≤ k → σ j ≤ k := fun j hj => by
    simp only [σ, Equiv.swap_apply_def]; split_ifs <;> simp [*]
  have hσ' : ∀ j, k < j → σ j = j := fun j hj =>
    Equiv.swap_apply_of_ne_of_ne (hj0.trans_lt hj).ne' hj.ne'
  let P : Matrix (Fin n) (Fin n) K := (1 : Matrix _ _ K).submatrix id σ
  have hP : ∀ X : Matrix (Fin n) (Fin n) K, X * P = X.submatrix id σ := fun X => by
    ext i j; simp [P, mul_apply, one_apply]
  have hPU : IsIntegralUnitMatrix A P := ⟨fun i j => EntriesBoundedBy₂.one _ _, P, fun i j => EntriesBoundedBy₂.one _ _, by
    rw [hP]; ext i j
    exact congrArg ((1 : Matrix (Fin n) (Fin n) K) i) (Equiv.swap_apply_self j0 k j)⟩
  let N : Matrix (Fin n) (Fin n) K := of fun i j =>
    if i = k then (if j < k then M k (σ j) / M k j0 else 0) else 0
  have hN : ∀ (X : Matrix (Fin n) (Fin n) K) i j,
      (X * N) i j = X i k * (if j < k then M k (σ j) / M k j0 else 0) := fun X i j => by
    simp [N, mul_apply]
  have hNb : EntriesBoundedBy₂ A N 1 := fun i j => by
    simp only [N, of_apply]
    split_ifs with h1 h2
    · rw [map_div₀]; exact div_le_one_of_le₀ (hmax _ (hσ j h2.le)) (A.nonneg _)
    · simp
    · simp
  have hNN : N * N = 0 := by ext i j; rw [hN]; simp [N]
  have hU : IsIntegralUnitMatrix A (1 + -N) := ⟨EntriesBoundedBy₂.one.add hA hNb.neg, 1 + N, EntriesBoundedBy₂.one.add hA hNb, by
    simp [add_mul, mul_add, hNN]⟩
  refine ⟨P * (1 + -N), hPU.mul hA hU, fun i j hi hj => ?_⟩
  rw [← Matrix.mul_assoc, hP, Matrix.mul_add, Matrix.mul_one, Matrix.mul_neg, Matrix.add_apply,
    Matrix.neg_apply,    hN]
  have hk : σ k = j0 := Equiv.swap_apply_right _ _
  simp only [submatrix_apply, id, hk]
  rcases hi.eq_or_lt with rfl | hi
  · rw [if_pos hj]
    by_cases h0 : M k j0 = 0
    · have := hmax _ (hσ j hj.le)
      rw [h0, map_zero] at this
      rw [h0, A.eq_zero.1 (le_antisymm this (A.nonneg _))]; simp
    · field_simp; simp
  · rw [h i j0 hi (hj0.trans_lt hi), h i (σ j) hi ?_]
    · simp
    · rcases le_or_gt j k with h1 | h1
      · exact (hσ j h1).trans_lt hi
      · rwa [hσ' j h1]

theorem col_all (hA : IsNonarchimedean A) (a : Matrix (Fin n) (Fin n) K) (m : ℕ) :
    ∃ E : Matrix (Fin n) (Fin n) K, IsIntegralUnitMatrix A E ∧ ∀ i j : Fin n, n ≤ i.1 + m → j < i → (a * E) i j = 0 := by
  induction m with
  | zero => exact ⟨1, ⟨EntriesBoundedBy₂.one, 1, EntriesBoundedBy₂.one, by simp⟩, fun i j hi => absurd i.2 (by omega)⟩
  | succ m ih =>
    obtain ⟨E, hE, h⟩ := ih
    by_cases hm : m < n
    · obtain ⟨E', hE', h'⟩ := col_step hA (a * E) ⟨n - 1 - m, by omega⟩ fun i j hi hj =>
        h i j (by have : n - 1 - m < i.1 := hi; omega) hj
      refine ⟨E * E', hE.mul hA hE', fun i j hi hj => ?_⟩
      rw [← Matrix.mul_assoc]
      exact h' i j (show n - 1 - m ≤ i.1 by omega) hj
    · exact ⟨E, hE, fun i j _ hj => h i j (by omega) hj⟩

theorem exists_iwasawa_decomposition_gl (hA : IsNonarchimedean A) (a : Matrix (Fin n) (Fin n) K) (ha : a.det ≠ 0) :
    ∃ (ν : Matrix (Fin n) (Fin n) K) (t : Fin n → K) (κ : GL (Fin n) K), UpperUni ν ∧
      (∀ i, t i ≠ 0) ∧ EntriesBoundedBy₂ A κ.val 1 ∧ EntriesBoundedBy₂ A (κ⁻¹).val 1 ∧ a = ν * diagonal t * κ.val := by
  obtain ⟨E, ⟨h1, E', h2, h3⟩, h⟩ := col_all hA a n
  have h4 : E' * E = 1 := mul_eq_one_comm.1 h3
  have hu : (a * E).BlockTriangular id := fun i j hj => h i j (by omega) hj
  have hd : (a * E).det ≠ 0 := by
    rw [det_mul]
    refine mul_ne_zero ha fun h0 => ?_
    have := congrArg det h3
    simp [h0] at this
  rw [det_of_isUpperTriangular hu, Finset.prod_ne_zero_iff] at hd
  refine ⟨a * E * diagonal fun i => ((a * E) i i)⁻¹, fun i => (a * E) i i, ⟨E', E, h4, h3⟩,
    ⟨fun i => ?_, fun i j hj => ?_⟩, fun i => hd i (by simp), h2, h1, ?_⟩
  · rw [mul_diagonal, mul_inv_cancel₀ (hd i (by simp))]
  · rw [mul_diagonal, hu hj, zero_mul]
  · rw [Matrix.mul_assoc (a * E), diagonal_mul_diagonal]
    have : (fun i => ((a * E) i i)⁻¹ * (a * E) i i) = fun _ => 1 :=
      funext fun i => inv_mul_cancel₀ (hd i (by simp))
    rw [this, diagonal_one, Matrix.mul_one, Matrix.mul_assoc, h3, Matrix.mul_one]
end AdelicSymplecticBasics
end
end
section
open Matrix CellEstimates
set_option linter.unusedSectionVars false
noncomputable section
namespace AdelicSymplecticBasics
variable {K : Type} [Field K] {A : AbsoluteValue K ℝ} {n : ℕ}

def wd (A : AbsoluteValue K ℝ) (a : Matrix (Fin n) (Fin n) K) (k : ℕ) : ℝ :=
  ⨆ s : {i : Fin n // k ≤ i.1} → Fin n, A ((rowsFrom a k).submatrix id s).det
theorem le_wd (a : Matrix (Fin n) (Fin n) K) (k : ℕ) (s : {i : Fin n // k ≤ i.1} → Fin n) :
    A ((rowsFrom a k).submatrix id s).det ≤ wd A a k :=
  le_ciSup (f := fun s : {i : Fin n // k ≤ i.1} → Fin n => A ((rowsFrom a k).submatrix id s).det)
    (Set.finite_range _).bddAbove s
theorem wd_le {a : Matrix (Fin n) (Fin n) K} {k : ℕ} {r : ℝ}
    (h : ∀ s : {i : Fin n // k ≤ i.1} → Fin n, A ((rowsFrom a k).submatrix id s).det ≤ r) :
    wd A a k ≤ r := by
  have : Nonempty ({i : Fin n // k ≤ i.1} → Fin n) := ⟨Subtype.val⟩
  exact ciSup_le h
theorem wd_nonneg (a : Matrix (Fin n) (Fin n) K) (k : ℕ) : 0 ≤ wd A a k :=
  (A.nonneg _).trans (le_wd a k Subtype.val)
theorem card_le_n (k : ℕ) : Fintype.card {i : Fin n // k ≤ i.1} ≤ n := by
  simpa using Fintype.card_subtype_le fun i : Fin n => k ≤ i.1

theorem wd_mul_le (hA : IsNonarchimedean A) (a : Matrix (Fin n) (Fin n) K)
    {κ : Matrix (Fin n) (Fin n) K} {B : ℝ} (hB : 1 ≤ B) (h : EntriesBoundedBy₂ A κ B) (k : ℕ) :
    wd A (a * κ) k ≤ B ^ n * wd A a k := by
  have h0 := wd_nonneg (A := A) a k
  refine wd_le fun s => ?_
  rw [d_rows_mul, d_det_mul_sum]
  refine nonarchimedean_sum_le hA _ _ (by positivity) fun s' _ => ?_
  rw [map_mul, map_prod]
  refine mul_le_mul ?_ (le_wd a k s') (A.nonneg _) (by positivity)
  refine le_trans (Finset.prod_le_prod₀ (g := fun _ => B) (fun _ _ => A.nonneg _)
    fun i _ => h _ _) ?_
  rw [Finset.prod_const, Finset.card_univ]
  exact pow_le_pow_right₀ hB (card_le_n k)

theorem wd_one (hA : IsNonarchimedean A) (k : ℕ) : wd A (1 : Matrix (Fin n) (Fin n) K) k = 1 := by
  refine le_antisymm (wd_le fun s => ?_) (le_trans (le_of_eq ?_) (le_wd _ k Subtype.val))
  · simpa using EntriesBoundedBy₂.det hA zero_le_one
      (M := (rowsFrom (1 : Matrix (Fin n) (Fin n) K) k).submatrix id s) fun i j => EntriesBoundedBy₂.one _ _
  · have : (rowsFrom (1 : Matrix (Fin n) (Fin n) K) k).submatrix id
        (Subtype.val : {i : Fin n // k ≤ i.1} → Fin n) = 1 := by
      ext i j; simp [rowsFrom, one_apply, Subtype.ext_iff]
    rw [this]; simp

theorem rows_upper {u : Matrix (Fin n) (Fin n) K} (hu : ∀ i j, j < i → u i j = 0)
    (κ : Matrix (Fin n) (Fin n) K) (k : ℕ) :
    rowsFrom (u * κ) k = u.submatrix Subtype.val Subtype.val * rowsFrom κ k := by
  ext i j
  simp only [rowsFrom, submatrix_apply, mul_apply, id]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun l : Fin n => k ≤ l.1)]
  rw [Finset.sum_eq_zero (s := Finset.univ) (f := fun l : {l : Fin n // ¬ k ≤ l.1} =>
    u i.1 l.1 * κ l.1 j) fun l _ => by
      rw [hu _ _ (show l.1.1 < i.1.1 by have := l.2; have := i.2; omega), zero_mul], add_zero]
  rfl

def prT (A : AbsoluteValue K ℝ) (t : Fin n → K) (k : ℕ) : ℝ :=
  ∏ i : {i : Fin n // k ≤ i.1}, A (t i)
theorem tailAbsProd_pos {t : Fin n → K} (ht : ∀ i, t i ≠ 0) (k : ℕ) : 0 < prT A t k :=
  Finset.prod_pos fun i _ => A.pos (ht i)
theorem tailAbsProd_eq_prod_filter (t : Fin n → K) (k : ℕ) :
    prT A t k = ∏ i ∈ Finset.univ.filter fun i : Fin n => k ≤ i.1, A (t i) :=
  (Finset.prod_subtype _ (by simp) fun i => A (t i)).symm
theorem tailAbsProd_succ (t : Fin n → K) (i : Fin n) : prT A t i = A (t i) * prT A t (i + 1) := by
  rw [tailAbsProd_eq_prod_filter, tailAbsProd_eq_prod_filter, ← Finset.prod_insert (f := fun i => A (t i)) (by simp)]
  congr 1
  ext j; simp [Fin.ext_iff]; omega

theorem wd_borel {ν : Matrix (Fin n) (Fin n) K} (hν : UpperUni ν) (t : Fin n → K)
    (κ : Matrix (Fin n) (Fin n) K) (k : ℕ) :
    wd A (ν * diagonal t * κ) k = prT A t k * wd A κ k := by
  have hu : ∀ i j, j < i → (ν * diagonal t) i j = 0 := fun i j h => by
    rw [mul_diagonal, hν.2 i j h, zero_mul]
  have hd : A ((ν * diagonal t).submatrix (Subtype.val : {i : Fin n // k ≤ i.1} → Fin n)
      Subtype.val).det = prT A t k := by
    rw [det_of_isUpperTriangular (M := (ν * diagonal t).submatrix
      (Subtype.val : {i : Fin n // k ≤ i.1} → Fin n) Subtype.val) fun i j h => hu _ _ h, map_prod]
    simp [prT, mul_diagonal, hν.1]
  have h0 : 0 ≤ prT A t k := Finset.prod_nonneg fun _ _ => A.nonneg _
  rw [wd, wd, Real.mul_iSup_of_nonneg h0]
  refine iSup_congr fun s => ?_
  rw [rows_upper hu, ← hd, ← map_mul, ← det_mul]
  rfl

theorem wd_bounds (hA : IsNonarchimedean A) {ν κ κ' : Matrix (Fin n) (Fin n) K} (hν : UpperUni ν)
    (t : Fin n → K) {B : ℝ} (hB : 1 ≤ B) (h : EntriesBoundedBy₂ A κ B) (h' : EntriesBoundedBy₂ A κ' B) (e : κ * κ' = 1) (k : ℕ) :
    prT A t k ≤ B ^ n * wd A (ν * diagonal t * κ) k ∧
      wd A (ν * diagonal t * κ) k ≤ B ^ n * prT A t k := by
  have h0 : 0 ≤ prT A t k := Finset.prod_nonneg fun _ _ => A.nonneg _
  have h1 := wd_mul_le hA κ hB h' k
  have h2 := wd_mul_le hA 1 hB h k
  rw [e, wd_one hA] at h1
  rw [Matrix.one_mul, wd_one hA, mul_one] at h2
  rw [wd_borel hν]
  constructor
  · nlinarith
  · nlinarith

theorem tor_bounds (hA : IsNonarchimedean A) {ν κ κ' : Matrix (Fin n) (Fin n) K} (hν : UpperUni ν)
    {t : Fin n → K} (ht : ∀ i, t i ≠ 0) {B : ℝ} (hB : 1 ≤ B) (h : EntriesBoundedBy₂ A κ B) (h' : EntriesBoundedBy₂ A κ' B)
    (e : κ * κ' = 1) (i : Fin n) :
    A (t i) ≤ B ^ (2 * n) * (wd A (ν * diagonal t * κ) i / wd A (ν * diagonal t * κ) (i + 1)) ∧
      wd A (ν * diagonal t * κ) i / wd A (ν * diagonal t * κ) (i + 1) ≤ B ^ (2 * n) * A (t i) := by
  obtain ⟨a1, a2⟩ := wd_bounds hA hν t hB h h' e i
  obtain ⟨b1, b2⟩ := wd_bounds hA hν t hB h h' e (i + 1)
  have p := tailAbsProd_pos (A := A) ht (i + 1)
  have q := A.pos (ht i)
  rw [tailAbsProd_succ] at a1 a2
  have hβ : 0 < B ^ n := by positivity
  rw [two_mul, pow_add]
  generalize B ^ n = β at *
  generalize wd A (ν * diagonal t * κ) i = x at *
  generalize wd A (ν * diagonal t * κ) (i + 1) = y at *
  generalize prT A t (i + 1) = r at *
  generalize A (t i) = τ at *
  have hy : 0 < y := (mul_pos_iff_of_pos_left hβ).1 (p.trans_le b1)
  constructor
  · rw [← mul_div_assoc, le_div_iff₀ hy]
    calc τ * y ≤ τ * (β * r) := by gcongr
      _ = β * (τ * r) := by ring
      _ ≤ β * (β * x) := by gcongr
      _ = _ := by ring
  · rw [div_le_iff₀ hy]
    calc x ≤ β * (τ * r) := a2
      _ ≤ β * (τ * (β * y)) := by gcongr
      _ = _ := by ring
end AdelicSymplecticBasics
end
end
section
open Matrix CellEstimates
set_option linter.unusedSectionVars false
noncomputable section
namespace AdelicSymplecticBasics
variable {K : Type} [Field K] {A : AbsoluteValue K ℝ} {n : ℕ}

theorem EntriesBoundedBy₂.J : EntriesBoundedBy₂ A (J (Fin n) K) 1 := by
  rintro (i | i) (j | j) <;> simp [Matrix.J, one_apply] <;> split_ifs <;> simp

theorem rows_J {h : Mat n K} (hh : h ∈ Sp n K) :
    h.toRows₂ * J (Fin n) K * h.toRows₂ᵀ = 0 ∧ h.toRows₂ * J (Fin n) K * h.toRows₁ᵀ = 1 := by
  have e := SymplecticGroup.mem_iff.1 hh
  constructor
  · ext i j
    exact congrFun (congrFun e (Sum.inr i)) (Sum.inr j)
  · ext i j
    exact congrFun (congrFun e (Sum.inr i)) (Sum.inl j)

theorem complete_rows (hA : IsNonarchimedean A) (h2 : (2 : K) ≠ 0)
    {R : Matrix (Fin n) (Fin n ⊕ Fin n) K} {N : Matrix (Fin n ⊕ Fin n) (Fin n) K}
    (hR : EntriesBoundedBy₂ A R 1) (hN : EntriesBoundedBy₂ A N 1) (e : R * N = 1) (iso : R * J (Fin n) K * Rᵀ = 0) :
    ∃ k ∈ Sp n K, EntriesBoundedBy₂ A k 1 ∧ k.toRows₂ = R := by
  set U₀ : Matrix (Fin n) (Fin n ⊕ Fin n) K := Nᵀ * J (Fin n) K with hU₀
  have bU : EntriesBoundedBy₂ A U₀ 1 := hN.tr.entries_le_one_mul hA EntriesBoundedBy₂.J
  have e1 : R * J (Fin n) K * U₀ᵀ = 1 := by
    rw [hU₀, transpose_mul, J_transpose, transpose_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (J _ _), Matrix.mul_neg, J_squared, neg_neg, Matrix.one_mul, e]
  have tr : ∀ X Y : Matrix (Fin n) (Fin n ⊕ Fin n) K,
      (X * J (Fin n) K * Yᵀ)ᵀ = -(Y * J (Fin n) K * Xᵀ) := fun X Y => by
    simp [transpose_mul, J_transpose, Matrix.mul_assoc]
  have e2 : U₀ * J (Fin n) K * Rᵀ = -1 := by
    have := tr R U₀
    rw [e1, transpose_one] at this
    rw [this, neg_neg]
  have ha := tr U₀ U₀
  have bA : EntriesBoundedBy₂ A (U₀ * J (Fin n) K * U₀ᵀ) 1 := (bU.entries_le_one_mul hA EntriesBoundedBy₂.J).entries_le_one_mul hA bU.tr
  generalize hZ : U₀ * J (Fin n) K * U₀ᵀ = Z at ha bA
  let C : Matrix (Fin n) (Fin n) K := of fun i j => if i < j then -Z i j else 0
  have bC : EntriesBoundedBy₂ A C 1 := fun i j => by
    simp only [C, of_apply]; split_ifs
    · simpa using bA i j
    · simp
  have hC : Z - Cᵀ + C = 0 := by
    ext i j
    have h1 : Z j i = -Z i j := congrFun (congrFun ha i) j
    simp only [C, Matrix.add_apply, Matrix.sub_apply, transpose_apply, of_apply, Matrix.zero_apply]
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.not_gt]
    · have : 2 * Z i i = 0 := by linear_combination h1
      simpa [h2] using this
    · simp [h, h.not_gt, h1]
  have bV : EntriesBoundedBy₂ A (U₀ + C * R) 1 := bU.add hA (bC.entries_le_one_mul hA hR)
  refine ⟨fromRows (U₀ + C * R) R, ?_, ?_, by simp⟩
  · rw [SymplecticGroup.mem_iff, transpose_fromRows, fromRows_mul, fromRows_mul_fromCols]
    have x1 : ∀ X : Matrix (Fin n ⊕ Fin n) (Fin n) K,
        C * R * J (Fin n) K * X = C * (R * J (Fin n) K * X) := fun X => by
      simp only [Matrix.mul_assoc]
    have x2 : ∀ X : Matrix (Fin n) (Fin n ⊕ Fin n) K, X * (Rᵀ * Cᵀ) = X * Rᵀ * Cᵀ := fun X => by
      simp only [Matrix.mul_assoc]
    simp only [transpose_add, transpose_mul, Matrix.add_mul, Matrix.mul_add, x1, x2, e1, e2, iso, hZ]
    conv_rhs => rw [Matrix.J]
    congr 1
    · refine Eq.trans ?_ hC; simp; abel
    · simp
    · simp
  · rintro (i | i) j
    · exact bV i j
    · exact hR i j

theorem exists_iwasawa_decomposition_sp (hA : IsNonarchimedean A) (h2 : (2 : K) ≠ 0) {h : Mat n K} (hh : h ∈ Sp n K) :
    ∃ (x : Mat n K) (t : GL (Fin n) K) (k : Mat n K), MemMaximalUnipotent x ∧ IsDiag' t ∧ k ∈ Sp n K ∧ EntriesBoundedBy₂ A k 1 ∧
      h = x * siegelLeviBlockMatrix t * k := by
  obtain ⟨iso, e⟩ := rows_J hh
  generalize hR : h.toRows₂ = R at iso e
  have : Nonempty (Fin n → Fin n ⊕ Fin n) := ⟨Sum.inl⟩
  obtain ⟨s, hs⟩ := Finite.exists_max fun s : Fin n → Fin n ⊕ Fin n => A (R.submatrix id s).det
  have hd : (R.submatrix id s).det ≠ 0 := fun h0 => by
    have h1 := congrArg det e
    rw [Matrix.mul_assoc, d_det_mul_sum, det_one, Finset.sum_eq_zero fun s' _ => ?_] at h1
    · exact zero_ne_one h1
    · have := hs s'
      rw [h0, map_zero] at this
      rw [A.eq_zero.1 (le_antisymm this (A.nonneg _)), mul_zero]
  set Q := R.submatrix id s with hQ
  have hu : IsUnit Q.det := hd.isUnit
  have bR : EntriesBoundedBy₂ A (Q⁻¹ * R) 1 := fun i c => by
    have h1 : (Q⁻¹ * R) i c = (Q⁻¹ *ᵥ fun l => R l c) i := rfl
    have h3 := congrFun (det_smul_inv_mulVec_eq_cramer Q (fun l => R l c) hu) i
    rw [cramer_apply, Pi.smul_apply, smul_eq_mul, ← h1] at h3
    have h4 : Q.updateCol i (fun l => R l c) = R.submatrix id (Function.update s i c) := by
      ext l j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj, hQ]
    have h5 := hs (Function.update s i c)
    rw [← h4, ← h3, map_mul] at h5
    exact (mul_le_iff_le_one_right (A.pos hd)).1 h5
  obtain ⟨k, hk, bk, ek⟩ := complete_rows hA h2 bR
    (N := (1 : Mat n K).submatrix id s) (fun i j => EntriesBoundedBy₂.one _ _) (by
      have : R * (1 : Mat n K).submatrix id s = Q := by
        ext i j; simp [mul_apply, one_apply, hQ]
      rw [Matrix.mul_assoc, this, nonsing_inv_mul _ hu]) (by
      rw [transpose_mul, Matrix.mul_assoc Q⁻¹, Matrix.mul_assoc Q⁻¹, ← Matrix.mul_assoc _ Rᵀ, iso]
      simp)
  have hd' : (Qᵀ)⁻¹.det ≠ 0 := by simpa using hd
  obtain ⟨ν, t, κ, hν, ht, b1, b2, ea⟩ := exists_iwasawa_decomposition_gl hA _ hd'
  have dν : ν.det ≠ 0 := fun h0 => hd' (by rw [ea]; simp [h0])
  have dt : (diagonal t).det ≠ 0 := by simpa [Finset.prod_ne_zero_iff] using ht
  let ν' := Matrix.GeneralLinearGroup.mkOfDetNeZero ν dν
  let t' := Matrix.GeneralLinearGroup.mkOfDetNeZero _ dt
  have bm : EntriesBoundedBy₂ A (siegelLeviBlockMatrix κ) 1 := by
    rintro (i | i) (j | j)
    · exact b1 i j
    · simp [siegelLeviBlockMatrix]
    · simp [siegelLeviBlockMatrix]
    · exact b2 j i
  obtain ⟨x, hx, ex⟩ := borel_of_rows hh (mul_mem (mM_mem_symplectic κ) hk) ν' t' hν (by
    rw [lowerRows_siegelLeviMatrix_mul, ek, hR, ← Matrix.mul_assoc, ← transpose_mul, ← Units.val_mul,
      ← _root_.mul_inv_rev, coe_units_inv]
    have : (ν' * t' * κ).val = (Qᵀ)⁻¹ := ea.symm
    rw [this, nonsing_inv_nonsing_inv _ (by simpa using hu), transpose_transpose,
      mul_nonsing_inv_cancel_left _ _ hu])
  exact ⟨x, t', _, hx, fun i j hij => diagonal_apply_ne _ hij, mul_mem (mM_mem_symplectic κ) hk,
    bm.entries_le_one_mul hA bk, ex⟩
end AdelicSymplecticBasics
end
end
section
open NumberField IsDedekindDomain Matrix CellEstimates
set_option linter.unusedSectionVars false
noncomputable section
namespace AdelicSymplecticBasics
section
variable {K : Type} [Field K] {A : AbsoluteValue K ℝ} {n : ℕ}

theorem siegel_cmp {a c : GL (Fin n) K} {M : Mat n K} (hM : M ∈ Sp n K) {B : ℝ} (bM : EntriesBoundedBy₂ A M B)
    (e : (siegelLeviBlockMatrix a * M).toRows₂ = (siegelLeviBlockMatrix c).toRows₂) :
    ∃ κ κ' : Matrix (Fin n) (Fin n) K, EntriesBoundedBy₂ A κ B ∧ EntriesBoundedBy₂ A κ' B ∧ κ * κ' = 1 ∧ a.val = c.val * κ := by
  rw [lowerRows_siegelLeviMatrix_mul, ← Matrix.mul_one (siegelLeviBlockMatrix c), lowerRows_siegelLeviMatrix_mul] at e
  have e1 : M.toRows₂ = (c⁻¹ * a).valᵀ * (1 : Mat n K).toRows₂ := by
    rw [Units.val_mul, transpose_mul, Matrix.mul_assoc, ← e, ← Matrix.mul_assoc, ← transpose_mul]
    simp
  have e2 := (rows_J hM).2
  have e3 : ∀ i j, M (Sum.inr i) (Sum.inr j) = (c⁻¹ * a).val j i := fun i j => by
    simpa [toRows₂, mul_apply, one_apply, mul_comm] using congrFun (congrFun e1 i) (Sum.inr j)
  have e4 : (1 : Mat n K).toRows₂ * J (Fin n) K * M.toRows₁ᵀ = M.toBlocks₁₁ᵀ := by
    ext i j
    simp [toRows₂, toRows₁, toBlocks₁₁, mul_apply, one_apply, Matrix.J, Fintype.sum_sum_type]
  rw [e1, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc _ (J _ _), e4,
    ← transpose_mul] at e2
  refine ⟨(c⁻¹ * a).val, M.toBlocks₁₁, fun i j => e3 j i ▸ bM _ _, fun i j => bM _ _, ?_, ?_⟩
  · rw [mul_eq_one_comm]; simpa using congrArg transpose e2
  · rw [← Units.val_mul, mul_inv_cancel_left]

theorem tailAbsProd_le_pow {t : Fin n → K} {C : ℝ} (hC : 1 ≤ C) (h : ∀ i, A (t i) ≤ C) (k : ℕ) :
    prT A t k ≤ C ^ n := by
  refine le_trans (Finset.prod_le_prod₀ (g := fun _ => C) (fun _ _ => A.nonneg _)
    fun i _ => h _) ?_
  rw [Finset.prod_const, Finset.card_univ]
  exact pow_le_pow_right₀ hC (card_le_n k)
theorem tailAbsProd_inv (t : Fin n → K) (k : ℕ) : prT A (fun i => (t i)⁻¹) k = (prT A t k)⁻¹ := by
  simp [prT]
end

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {n : ℕ}
def AV (v : Pl F) : AbsoluteValue (Fv F v) ℝ := NormedField.toAbsoluteValue _
theorem AV_eq_norm (v : Pl F) (x : Fv F v) : AV v x = ‖x‖ := rfl
theorem isNonarchimedean_AV (v : Pl F) : IsNonarchimedean (AV v) := fun x y =>
  IsUltrametricDist.norm_add_le_max x y
theorem wd_map (v : Pl F) (a : Matrix (Fin n) (Fin n) F) (k : ℕ) :
    wd (AV v) (a.map (toV v)) k = wedgeF v a k := by
  refine iSup_congr fun s => ?_
  rw [← norm_toCompletion_eq_finitePlaceAbs, AV_eq_norm, RingHom.map_det]
  rfl

theorem stFinS : StFinS := by
  intro F _ _ _ S0 n 𝓕 v wv B ⟨_, C0, hC0⟩
  set C := max C0 1
  set B' := max B 1
  have hC : 1 ≤ C := le_max_right _ _
  have hB : 1 ≤ B' := le_max_right _ _
  have hCB : 1 ≤ B' ^ n * C ^ n := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hB) (one_le_pow₀ hC)
  refine ⟨C * (B' ^ n * C ^ n), one_le_mul_of_one_le_of_one_le hC hCB, fun L T g a hT hg => ?_⟩
  have hA := isNonarchimedean_AV v.1
  have hT1 : ‖(T : Fv F v.1)‖ = 1 := by
    have := CellEstimates.PrimeTo.absValue_eq_one_of_primeTo (S := S0) hT v.2
    rw [← norm_toCompletion_eq_finitePlaceAbs] at this
    simpa using this
  have hT0 : (T : Fv F v.1) ≠ 0 := fun h => by simp [h] at hT1
  have h2 : (2 : Fv F v.1) ≠ 0 := by
    have : toV v.1 2 ≠ 0 := (map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at this
  obtain ⟨b, k, hb, ⟨hk, bk⟩, eg⟩ := 𝓕.frame L v.1
  rw [𝓕.cls_S0 _ _ v.2, siegelLeviMatrix_one, Matrix.mul_one] at eg
  have hh : (siegelLeviBlockMatrix a * 𝓕.g L).map (toV v.1) * scalarLeviMatrix n _ T * g.val ∈ Sp n (Fv F v.1) :=
    mul_mem (mul_mem (SymplecticGroup.map_mem (mul_mem (mM_mem_symplectic a) (𝓕.mem L)) _) (mT_mem_symplectic hT0)) g.2
  obtain ⟨x, t, k', hx, ht, hk', bk', e⟩ := exists_iwasawa_decomposition_sp hA h2 hh
  obtain ⟨w1, w2⟩ := hC0 x t k' hx ht ⟨hk', bk'⟩
  rw [← e] at w1 w2
  refine ⟨w1.trans ((le_max_left _ _).trans (le_mul_of_one_le_right (by positivity) hCB)),
    fun hw j _ => ?_⟩
  have w3 := w2 hw
  obtain ⟨ν, b2, hν, -, rfl⟩ := hx
  have hu := SymplecticGroup.symplectic_det hk'
  have hi : k'⁻¹ ∈ Sp n (Fv F v.1) := by
    have := ((⟨k', hk'⟩ : Sp n (Fv F v.1))⁻¹).2
    rwa [SymplecticGroup.coe_inv'] at this
  have bi : EntriesBoundedBy₂ (AV v.1) k'⁻¹ 1 := by
    rw [SymplecticGroup.inv_eq_symplectic_inv _ hk']
    exact (EntriesBoundedBy₂.J.neg.entries_le_one_mul hA bk'.tr).entries_le_one_mul hA EntriesBoundedBy₂.J
  have bT : EntriesBoundedBy₂ (AV v.1) (scalarLeviMatrix n (Fv F v.1) T) 1 := by
    rintro (i | i) (j | j) <;> by_cases hij : i = j <;> simp [scalarLeviMatrix, one_apply, AV_eq_norm, hij, hT1]
  have bM : EntriesBoundedBy₂ (AV v.1) (k.map (toV v.1) * scalarLeviMatrix n _ T * g.val * k'⁻¹) B' := by
    have h1 : EntriesBoundedBy₂ (AV v.1) (k.map (toV v.1)) 1 := bk
    have h3 : EntriesBoundedBy₂ (AV v.1) g.val B' := fun i j => (hg i j).trans (le_max_left _ _)
    simpa using ((h1.entries_le_one_mul hA bT).mul hA zero_le_one (by positivity) h3).mul hA (by positivity)
      zero_le_one bi
  obtain ⟨κ, κ', b1, b3, e1, e2⟩ := siegel_cmp (a := GeneralLinearGroup.map (toV v.1) a)
    (c := ν * t) (mul_mem (mul_mem (mul_mem hk (mT_mem_symplectic hT0)) g.2) hi) bM (by
      have e5 := congrArg (fun X => (X * k'⁻¹).toRows₂) e
      simp only [eg, Matrix.map_mul, mM_map_ringHom, siegelUnipotentMatrix_map] at e5
      rw [mul_nonsing_inv_cancel_right _ _ hu] at e5
      simp only [Matrix.mul_assoc, lowerRows_siegelLeviMatrix_mul, lowerRows_siegelUnipotentMatrix_mul] at e5
      simp only [siegelLeviMatrix_mul, Matrix.mul_assoc, lowerRows_siegelLeviMatrix_mul]
      exact e5)
  have et : t.val = diagonal fun i => t.val i i := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · rw [ht i j hij, diagonal_apply_ne _ hij]
  have t0 : ∀ i, t.val i i ≠ 0 := by
    have := t.det_ne_zero
    rw [et] at this
    simpa [Finset.prod_ne_zero_iff] using this
  obtain ⟨c1, c2⟩ := wd_bounds hA hν (fun i => t.val i i) hB b1 b3 e1 j
  rw [← et, ← Units.val_mul, ← e2] at c1 c2
  have e6 : wd (AV v.1) (GeneralLinearGroup.map (toV v.1) a).val j = wedgeF v.1 a.val j :=
    wd_map v.1 a.val j
  rw [e6] at c1 c2
  have p1 := tailAbsProd_le_pow (A := AV v.1) (t := fun i => t.val i i) hC
    (fun i => (w3 i).1.trans (le_max_left _ _)) j
  have p2 := tailAbsProd_le_pow (A := AV v.1) (t := fun i => (t.val i i)⁻¹) hC
    (fun i => by rw [map_inv₀]; exact (w3 i).2.trans (le_max_left _ _)) j
  rw [tailAbsProd_inv] at p2
  have p0 := tailAbsProd_pos (A := AV v.1) t0 j
  have q : B' ^ n * C ^ n ≤ C * (B' ^ n * C ^ n) := le_mul_of_one_le_left (by positivity) hC
  constructor
  · rw [inv_le_iff_one_le_mul₀' (by positivity)]
    rw [inv_le_iff_one_le_mul₀' p0] at p2
    have hw0 : 0 ≤ wedgeF v.1 a.val j := e6 ▸ wd_nonneg _ _
    calc 1 ≤ _ := p2
      _ ≤ B' ^ n * wedgeF v.1 a.val j * C ^ n := by gcongr
      _ = B' ^ n * C ^ n * wedgeF v.1 a.val j := by ring
      _ ≤ _ := by gcongr
  · exact c2.trans (le_trans (by gcongr) q)
end AdelicSymplecticBasics
end
end
section
open NumberField IsDedekindDomain Matrix CellEstimates
set_option linter.unusedSectionVars false
noncomputable section
namespace AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}

abbrev AdicAbsoluteValue (v : Pl F) : AbsoluteValue F ℝ := NumberField.HeightOneSpectrum.adicAbv F v
theorem isNonarchimedean_AF (v : Pl F) : IsNonarchimedean (AdicAbsoluteValue v) := fun x y => CellEstimates.finitePlaceAbs₂_add_le v x y
theorem finiteTorusCoord_eq_div (v : Pl F) (a : Matrix (Fin n) (Fin n) F) (i : Fin n) :
    finiteTorusAbs v a i = wd (AdicAbsoluteValue v) a i / wd (AdicAbsoluteValue v) a (i + 1) := rfl

theorem finite_setOf_not_NB_one (a : Matrix (Fin n) (Fin n) F) : {v : Pl F | ¬ EntriesBoundedBy₂ (AdicAbsoluteValue v) a 1}.Finite := by
  have h : ∀ x : F, {v : Pl F | ¬ AdicAbsoluteValue v x ≤ 1}.Finite := fun x => by
    by_cases hx : x = 0
    · simp [hx]
    · exact (CellEstimates.absValue_hasFiniteMulSupport hx).subset fun v hv h1 => hv (le_of_eq h1)
  refine (Set.finite_iUnion fun p : Fin n × Fin n => h (a p.1 p.2)).subset fun v hv => ?_
  simp only [EntriesBoundedBy₂, Set.mem_ofPred_eq, not_forall] at hv
  obtain ⟨i, j, hv⟩ := hv
  exact Set.mem_iUnion.2 ⟨(i, j), hv⟩

theorem finite_tor (a : GL (Fin n) F) : {v : Pl F | ¬ ∀ i, finiteTorusAbs v a.val i = 1}.Finite := by
  refine ((finite_setOf_not_NB_one a.val).union (finite_setOf_not_NB_one (a⁻¹).val)).subset fun v hv => ?_
  by_contra hc
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hc
  refine hv fun i => ?_
  have := tor_bounds (isNonarchimedean_AF v) (ν := 1) (t := fun _ => 1)
    ⟨fun i => by simp, fun i j h => one_apply_ne h.ne'⟩ (fun _ => one_ne_zero) le_rfl hc.1 hc.2
    (by simp) i
  simp only [diagonal_one, map_one, one_pow, one_mul] at this
  exact le_antisymm this.2 this.1

theorem exists_entry_bound_frame_classes (𝓕 : Frames F S0 n) : ∃ B : Pl F → ℝ, (∀ v, 1 ≤ B v) ∧ {v | B v ≠ 1}.Finite ∧
    ∀ i v, EntriesBoundedBy₂ (AdicAbsoluteValue v) (𝓕.cls i v).val (B v) ∧ EntriesBoundedBy₂ (AdicAbsoluteValue v) ((𝓕.cls i v)⁻¹).val (B v) := by
  classical
  have := 𝓕.fin
  have h : ∀ v : Pl F, ∃ b : ℝ, ∀ p : 𝓕.ι × Fin n × Fin n,
      max (AdicAbsoluteValue v ((𝓕.cls p.1 v).val p.2.1 p.2.2)) (AdicAbsoluteValue v (((𝓕.cls p.1 v)⁻¹).val p.2.1 p.2.2)) ≤ b :=
    fun v => Finite.exists_le _
  choose b hb using h
  refine ⟨fun v => if ∀ i, 𝓕.cls i v = 1 then 1 else max 1 (b v), fun v => ?_, ?_, fun i v => ?_⟩
  · dsimp only; split_ifs <;> simp
  · refine (Set.finite_iUnion 𝓕.cls_fin).subset fun v hv => ?_
    by_contra hc
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_not] at hc
    exact hv (if_pos hc)
  · dsimp only; split_ifs with h
    · rw [h i]; exact ⟨EntriesBoundedBy₂.one, by rw [inv_one]; exact EntriesBoundedBy₂.one⟩
    · exact ⟨fun j k => ((le_max_left _ _).trans (hb v (i, j, k))).trans (le_max_right _ _),
        fun j k => ((le_max_right _ _).trans (hb v (i, j, k))).trans (le_max_right _ _)⟩

theorem max_inv_le {x y D : ℝ} (hx : 0 < x) (hy : 0 < y) (hD : 0 ≤ D) (h1 : x ≤ D * y)
    (h2 : y ≤ D * x) : max x x⁻¹ ≤ D * max y y⁻¹ := by
  refine max_le (h1.trans (by gcongr; exact le_max_left _ _)) (le_trans ?_
    (mul_le_mul_of_nonneg_left (le_max_right _ _) hD))
  rw [← div_eq_mul_inv, le_div_iff₀ hy, inv_mul_le_iff₀ hx]
  linarith

theorem finprod_rpow' {ι : Type} {g : ι → ℝ} (h0 : ∀ i, 0 ≤ g i)
    (hg : Function.HasFiniteMulSupport g) (b : ℝ) : ∏ᶠ i, g i ^ b = (∏ᶠ i, g i) ^ b := by
  rw [finprod_eq_prod_of_mulSupport_subset g (s := Set.Finite.toFinset hg)
      fun i hi => (Set.Finite.mem_toFinset hg).2 hi,
    finprod_eq_prod_of_mulSupport_subset (s := Set.Finite.toFinset hg) _ fun i hi => ?_,
    Real.finsetProd_rpow _ _ fun i _ => h0 i]
  exact (Set.Finite.mem_toFinset hg).2 fun hc => hi (by simp [hc])

theorem stW1 : StW1 := by
  intro F _ _ _ S0 n 𝓕 W b1 hb1 ⟨Cv, C, hCv, hW⟩
  obtain ⟨B, hB1, hBf, hB⟩ := exists_entry_bound_frame_classes 𝓕
  have key : ∀ L (a : GL (Fin n) F), ∃ t : Pl F → Fin n → F,
      (∀ v ∉ S0, ∃ (ν : Matrix (Fin n) (Fin n) F) (κ : GL (Fin n) F), UpperUni ν ∧
        (∀ i j, finitePlaceNormalisedAbs v (κ.val i j) ≤ 1 ∧ finitePlaceNormalisedAbs v ((κ⁻¹).val i j) ≤ 1) ∧
        (a * 𝓕.cls (𝓕.cl L) v).val = ν * diagonal (t v) * κ.val) ∧
      ∀ v i, 0 < finitePlaceNormalisedAbs v (t v i) ∧ finitePlaceNormalisedAbs v (t v i) ≤ B v ^ (2 * n) * finiteTorusAbs v a.val i ∧
        finiteTorusAbs v a.val i ≤ B v ^ (2 * n) * finitePlaceNormalisedAbs v (t v i) := fun L a => by
    choose ν t κ hν ht b1 b2 e using fun v =>
      exists_iwasawa_decomposition_gl (isNonarchimedean_AF v) (a * 𝓕.cls (𝓕.cl L) v).val (GeneralLinearGroup.det_ne_zero _)
    refine ⟨t, fun v _ => ⟨ν v, κ v, hν v, fun i j => ?_, e v⟩, fun v i => ?_⟩
    · rw [absv_eq_fun_absv, absv_eq_fun_absv]; exact ⟨b1 v i j, b2 v i j⟩
    · have h0 : 0 ≤ B v := zero_le_one.trans (hB1 v)
      have c1 := (b1 v).mul (isNonarchimedean_AF v) zero_le_one h0 (hB (𝓕.cl L) v).2
      have c2 := (hB (𝓕.cl L) v).1.mul (isNonarchimedean_AF v) h0 zero_le_one (b2 v)
      rw [one_mul] at c1
      rw [mul_one] at c2
      have e' : a.val = ν v * diagonal (t v) * ((κ v).val * ((𝓕.cls (𝓕.cl L) v)⁻¹).val) := by
        rw [← Matrix.mul_assoc, ← e v, ← Units.val_mul, mul_inv_cancel_right]
      have := tor_bounds (isNonarchimedean_AF v) (hν v) (ht v) (hB1 v) c1 c2 (by
        rw [← Units.val_mul, ← Units.val_mul, ← Units.val_mul]; simp) i
      rw [← e', ← finiteTorusCoord_eq_div] at this
      rw [absv_eq_fun_absv]
      exact ⟨CellEstimates.finitePlaceAbs₂_pos v (ht v i), this⟩
  have tp : ∀ (a : GL (Fin n) F) v i, 0 < finiteTorusAbs v a.val i := fun a v i =>
    finiteTorusAbs_pos v a.det_ne_zero i
  refine ⟨⟨fun v => B v ^ (2 * n) * B v ^ (2 * n) * Cv v, (hBf.union hCv).subset fun v hv => ?_,
    fun L τ a hw v hv i j hij => ?_⟩,
    |C| * ∏ᶠ v : {v : Pl F // v ∉ S0}, ((B v.1 ^ (2 * n)) ^ n) ^ b1, fun L τ a => ?_⟩
  · by_contra hc
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hc
    exact hv (by simp [hc.1, hc.2])
  · obtain ⟨t, h1, h2⟩ := key L a
    have h3 := (hW L τ a t h1).1 hw v hv i j hij
    rw [absv_eq_fun_absv, CellEstimates.finitePlaceAbs₂_div, ← absv_eq_fun_absv, ← absv_eq_fun_absv] at h3
    obtain ⟨p1, -, p2⟩ := h2 v i
    obtain ⟨q1, q2, -⟩ := h2 v j
    have hβ : 0 < B v ^ (2 * n) := pow_pos (one_pos.trans_le (hB1 v)) _
    have := tp a v j
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h3 (by positivity))
    rw [← mul_div_assoc, div_le_div_iff₀ this q1]
    calc _ ≤ B v ^ (2 * n) * finitePlaceNormalisedAbs v (t v i) * (B v ^ (2 * n) * finiteTorusAbs v a.val j) := by gcongr
      _ = _ := by ring
  · obtain ⟨t, h1, h2⟩ := key L a
    refine (hW L τ a t h1).2.trans ?_
    have hβ : ∀ v, 0 < B v ^ (2 * n) := fun v => pow_pos (one_pos.trans_le (hB1 v)) _
    have pre : ∀ {s : Set (Pl F)}, s.Finite →
        ((Subtype.val : {v : Pl F // v ∉ S0} → Pl F) ⁻¹' s).Finite := fun hs =>
      hs.preimage Subtype.val_injective.injOn
    have g0 : ∀ v, 0 ≤ ∏ i, max (finiteTorusAbs v a.val i) (finiteTorusAbs v a.val i)⁻¹ := fun v =>
      Finset.prod_nonneg fun i _ => (tp a v i).le.trans (le_max_left _ _)
    have f0 : ∀ v, 0 ≤ ∏ i, max (finitePlaceNormalisedAbs v (t v i)) (finitePlaceNormalisedAbs v (t v i))⁻¹ ^ b1 := fun v =>
      Finset.prod_nonneg fun i _ => Real.rpow_nonneg ((h2 v i).1.le.trans (le_max_left _ _)) _
    have sg : Function.HasFiniteMulSupport fun v : {v : Pl F // v ∉ S0} =>
        ∏ i, max (finiteTorusAbs v.1 a.val i) (finiteTorusAbs v.1 a.val i)⁻¹ :=
      (pre (finite_tor a)).subset fun v hv hc => hv (by simp [hc])
    have sg' : Function.HasFiniteMulSupport fun v : {v : Pl F // v ∉ S0} =>
        (∏ i, max (finiteTorusAbs v.1 a.val i) (finiteTorusAbs v.1 a.val i)⁻¹) ^ b1 :=
      (pre (finite_tor a)).subset fun v hv hc => hv (by simp [hc])
    have sD : Function.HasFiniteMulSupport fun v : {v : Pl F // v ∉ S0} =>
        ((B v.1 ^ (2 * n)) ^ n) ^ b1 :=
      (pre hBf).subset fun v hv hc => hv (by simp [hc])
    have sf : Function.HasFiniteMulSupport fun v : {v : Pl F // v ∉ S0} =>
        ∏ i, max (finitePlaceNormalisedAbs v.1 (t v.1 i)) (finitePlaceNormalisedAbs v.1 (t v.1 i))⁻¹ ^ b1 := by
      refine (pre (hBf.union (finite_tor a))).subset fun v hv => ?_
      by_contra hc
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hc
      refine hv (Finset.prod_eq_one fun i _ => ?_)
      have := (h2 v.1 i).2
      rw [hc.1, hc.2 i, one_pow, one_mul, one_mul] at this
      rw [le_antisymm this.1 this.2]; simp
    rw [← finprod_subtype_eq_finprod_cond
      (f := fun v => ∏ i, max (finiteTorusAbs v a.val i) (finiteTorusAbs v a.val i)⁻¹) (fun v => v ∉ S0),
      ← finprod_rpow' (fun v => g0 _) sg, mul_assoc, ← finprod_mul_distrib sD sg']
    refine mul_le_mul (le_abs_self C) (finprod_le_finprod₀ sf (fun v => f0 _) (sD.mul sg') fun v => ?_)
      (finprod_nonneg fun v => f0 _) (abs_nonneg C)
    dsimp only
    rw [Real.finsetProd_rpow _ _ fun i _ => (h2 v.1 i).1.le.trans (le_max_left _ _),
      ← Real.mul_rpow (pow_pos (hβ v.1) n).le (g0 _)]
    refine Real.rpow_le_rpow
      (Finset.prod_nonneg fun i _ => (h2 v.1 i).1.le.trans (le_max_left _ _)) ?_ hb1
    refine le_trans (Finset.prod_le_prod₀ (fun i _ => (h2 v.1 i).1.le.trans (le_max_left _ _))
      fun i _ => max_inv_le (h2 v.1 i).1 (tp a v.1 i) (hβ v.1).le (h2 v.1 i).2.1 (h2 v.1 i).2.2)
      (le_of_eq ?_)
    rw [Finset.prod_mul_distrib]; simp
end AdelicSymplecticBasics
end
end
