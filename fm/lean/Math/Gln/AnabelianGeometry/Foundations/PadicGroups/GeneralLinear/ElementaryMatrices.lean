import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldLanglands.LocalNorms
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.Lo
variable {K : Type} [Field K] {O : ValuationSubring K} {π : Kˣ} {Om : Type} [Field Om] {ψ : AddChar K Om} {k : ℕ}

theorem valuation_uniformizer_ne_zero₃ : O.valuation π ≠ 0 := by simp
theorem Dv_iff_valuation_le_zpow₂ (x : K) (n : ℤ) : IsDivisibleByUniformizerPow O π x n ↔ O.valuation x ≤ O.valuation π ^ n := by
  rw [IsDivisibleByUniformizerPow, ← O.valuation_le_one_iff, map_div₀, map_zpow₀, div_le_one₀ (zpow_pos (zero_lt_iff.2 valuation_uniformizer_ne_zero₃) _)]
theorem isDivisibleByUniformizerPow_zero_iff_mem {x : K} : IsDivisibleByUniformizerPow O π x 0 ↔ x ∈ O := by simp [IsDivisibleByUniformizerPow]
theorem isDivisibleByUniformizerPow_zero_left (n : ℤ) : IsDivisibleByUniformizerPow O π 0 n := by simp [IsDivisibleByUniformizerPow]
theorem isDivisibleByUniformizerPow_add {x y : K} {n : ℤ} (h : IsDivisibleByUniformizerPow O π x n) (h' : IsDivisibleByUniformizerPow O π y n) : IsDivisibleByUniformizerPow O π (x + y) n := by
  unfold IsDivisibleByUniformizerPow at *; rw [add_div]; exact add_mem h h'
theorem isDivisibleByUniformizerPow_neg {x : K} {n : ℤ} (h : IsDivisibleByUniformizerPow O π x n) : IsDivisibleByUniformizerPow O π (-x) n := by
  unfold IsDivisibleByUniformizerPow at *; rw [neg_div]; exact neg_mem h
theorem isDivisibleByUniformizerPow_mul {x y : K} {n m l : ℤ} (h : IsDivisibleByUniformizerPow O π x n) (h' : IsDivisibleByUniformizerPow O π y m) (e : l = n + m) : IsDivisibleByUniformizerPow O π (x * y) l := by
  unfold IsDivisibleByUniformizerPow at *; rw [e, zpow_add₀ π.ne_zero, mul_div_mul_comm]; exact mul_mem h h'
theorem isDivisibleByUniformizerPow_sum {ι : Type} (s : Finset ι) (f : ι → K) {n : ℤ} (h : ∀ i ∈ s, IsDivisibleByUniformizerPow O π (f i) n) : IsDivisibleByUniformizerPow O π (∑ i ∈ s, f i) n := by
  unfold IsDivisibleByUniformizerPow at *; rw [Finset.sum_div]; exact sum_mem h
theorem isDivisibleByUniformizerPow_zpow_self (n : ℤ) : IsDivisibleByUniformizerPow O π ((π : K) ^ n) n := by simp [IsDivisibleByUniformizerPow, zpow_ne_zero]
theorem valuation_uniformizer_zpow_le_zpow_iff₂ (F : Fr O π ψ) {n m : ℤ} : O.valuation π ^ n ≤ O.valuation π ^ m ↔ m ≤ n :=
  (zpow_right_strictAnti₀ (zero_lt_iff.2 valuation_uniformizer_ne_zero₃) F.2.1).le_iff_ge
theorem isDivisibleByUniformizerPow_mono (F : Fr O π ψ) {x : K} {n m : ℤ} (h : IsDivisibleByUniformizerPow O π x n) (e : m ≤ n) : IsDivisibleByUniformizerPow O π x m := by
  rw [Dv_iff_valuation_le_zpow₂] at *; exact h.trans ((valuation_uniformizer_zpow_le_zpow_iff₂ F).2 e)
theorem zpow_divisible_iff_le (F : Fr O π ψ) {n m : ℤ} : IsDivisibleByUniformizerPow O π ((π : K) ^ n) m ↔ m ≤ n := by
  rw [Dv_iff_valuation_le_zpow₂, map_zpow₀, valuation_uniformizer_zpow_le_zpow_iff₂ F]
theorem isDivisibleByUniformizerPow_inv_of_not (F : Fr O π ψ) {x : K} {n : ℤ} (h : ¬ IsDivisibleByUniformizerPow O π x n) : x ≠ 0 ∧ IsDivisibleByUniformizerPow O π x⁻¹ (1 - n) := by
  have h0 : x ≠ 0 := by rintro rfl; exact h (isDivisibleByUniformizerPow_zero_left _)
  obtain ⟨t, ht⟩ := F.2.2.1 x h0
  rw [Dv_iff_valuation_le_zpow₂, ht, valuation_uniformizer_zpow_le_zpow_iff₂ F] at h
  refine ⟨h0, ?_⟩
  rw [Dv_iff_valuation_le_zpow₂, map_inv₀, ht, ← _root_.zpow_neg, valuation_uniformizer_zpow_le_zpow_iff₂ F]; omega
theorem exists_isDivisibleByUniformizerPow (F : Fr O π ψ) (x : K) : ∃ n, IsDivisibleByUniformizerPow O π x n := by
  by_cases h : x = 0
  · exact ⟨0, h ▸ isDivisibleByUniformizerPow_zero_left _⟩
  · obtain ⟨t, ht⟩ := F.2.2.1 x h
    exact ⟨t, (Dv_iff_valuation_le_zpow₂ _ _).2 ht.le⟩
theorem isDivisibleByUniformizerPow_of_character_eq_one (F : Fr O π ψ) {x : K} {n : ℤ} (h : ∀ c, IsDivisibleByUniformizerPow O π c (-n) → ψ (x * c) = 1) : IsDivisibleByUniformizerPow O π x n := by
  by_contra hx
  obtain ⟨h0, h1⟩ := isDivisibleByUniformizerPow_inv_of_not F hx
  obtain ⟨y, hy, hy1⟩ := F.2.2.2.2.2
  have := h (x⁻¹ * (y * (π : K) ^ (-1 : ℤ))) (isDivisibleByUniformizerPow_mul h1 (isDivisibleByUniformizerPow_mul (isDivisibleByUniformizerPow_zero_iff_mem.2 hy) (isDivisibleByUniformizerPow_zpow_self _) rfl) (by omega))
  rw [mul_inv_cancel_left₀ h0, _root_.zpow_neg_one, ← div_eq_mul_inv] at this
  exact hy1 this
theorem inv_mem_of_isDivisibleByUniformizerPow_sub_one (F : Fr O π ψ) {x : K} (h : IsDivisibleByUniformizerPow O π (x - 1) 1) : x ≠ 0 ∧ x⁻¹ ∈ O := by
  have : ¬ IsDivisibleByUniformizerPow O π x 1 := fun h' => by
    have := isDivisibleByUniformizerPow_add h' (isDivisibleByUniformizerPow_neg h)
    rw [show x + -(x - 1) = (π : K) ^ (0 : ℤ) by simp, zpow_divisible_iff_le F] at this
    omega
  simpa [isDivisibleByUniformizerPow_zero_iff_mem] using isDivisibleByUniformizerPow_inv_of_not F this
theorem integral_matrix_mul {g h : GL (Fin k) K} (a : Int O g) (b : Int O h) : Int O (g * h) := fun i j => by
  rw [Units.val_mul, mul_apply]; exact sum_mem fun l _ => mul_mem (a _ _) (b _ _)
theorem det_mem_of_integral_matrix {g : GL (Fin k) K} (a : Int O g) : g.val.det ∈ O := by
  rw [det_apply']
  exact sum_mem fun σ _ => mul_mem (intCast_mem _ _) (prod_mem fun i _ => a _ _)
theorem int_of_mem_Kg {g : GL (Fin k) K} (a : g ∈ IntegralGeneralLinearSubgroup O k) : Int O g := by
  obtain ⟨h, rfl⟩ := a
  intro i j; exact (h.val i j).2
theorem mem_Kg_of_int_of_valuation_det {g : GL (Fin k) K} (a : Int O g) (d : O.valuation g.val.det = 1) : g ∈ IntegralGeneralLinearSubgroup O k := by
  let M : Matrix (Fin k) (Fin k) O := of fun i j => ⟨g.val i j, a i j⟩
  have e : O.subtype.mapMatrix M = g.val := by ext i j; rfl
  have : IsUnit M.det := by
    rw [O.valuation_eq_one_iff, ← d, ← e, ← RingHom.map_det]; rfl
  obtain ⟨u, hu⟩ := (isUnit_iff_isUnit_det M).2 this
  exact ⟨u, Units.ext (by rw [← e, ← hu]; rfl)⟩
theorem valuation_det_eq_one_of_integral_inv {g : GL (Fin k) K} (a : Int O g) (b : Int O g⁻¹) : O.valuation g.val.det = 1 := by
  have h1 := (O.valuation_le_one_iff _).2 (det_mem_of_integral_matrix a)
  have h2 := (O.valuation_le_one_iff _).2 (det_mem_of_integral_matrix b)
  have : O.valuation g.val.det * O.valuation (g⁻¹).val.det = 1 := by
    rw [← map_mul, ← det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, det_one, map_one]
  exact le_antisymm h1 (this ▸ mul_le_of_le_one_right' h2)
theorem mem_integralGeneralLinearSubgroup_of_integral_inv {g : GL (Fin k) K} (a : Int O g) (b : Int O g⁻¹) : g ∈ IntegralGeneralLinearSubgroup O k := mem_Kg_of_int_of_valuation_det a (valuation_det_eq_one_of_integral_inv a b)
theorem valuation_det_eq_one_of_mem_maximalCompact {g : GL (Fin k) K} (a : g ∈ IntegralGeneralLinearSubgroup O k) : O.valuation g.val.det = 1 :=
  valuation_det_eq_one_of_integral_inv (int_of_mem_Kg a) (int_of_mem_Kg (inv_mem a))
theorem blockTriangular_mul_apply_diag₂ {M N : Matrix (Fin k) (Fin k) K} (h : M.BlockTriangular id) (h' : N.BlockTriangular id) (a : Fin k) :
    (M * N) a a = M a a * N a a := by
  rw [mul_apply, Finset.sum_eq_single a _ (by simp)]
  intro b _ hb
  rcases lt_or_gt_of_ne hb with l | l
  · rw [h (show id b < id a from l), zero_mul]
  · rw [h' (show id a < id b from l), mul_zero]
theorem upperUnitriangular_iff_blockTriangular {n : GL (Fin k) K} : Up n ↔ n.val.BlockTriangular id ∧ ∀ a, n.val a a = 1 := by
  constructor
  · intro h
    exact ⟨fun a b l => by rw [h a b (le_of_lt l), if_neg (show a ≠ b from ne_of_gt l)], fun a => by rw [h a a le_rfl, if_pos rfl]⟩
  · rintro ⟨h, h'⟩ a b l
    split_ifs with e
    · rw [e, h']
    · exact h (lt_of_le_of_ne l (Ne.symm e))
theorem blockTriangular_inv_of_blockTriangular₂ {n : GL (Fin k) K} (h : n.val.BlockTriangular id) : (n⁻¹).val.BlockTriangular id := by
  have := n.invertible
  rw [coe_units_inv]; exact blockTriangular_inv_of_blockTriangular h
theorem unipotentUpper_mul {n n' : GL (Fin k) K} (h : Up n) (h' : Up n') : Up (n * n') := by
  rw [upperUnitriangular_iff_blockTriangular] at *
  exact ⟨h.1.mul h'.1, fun a => by rw [Units.val_mul, blockTriangular_mul_apply_diag₂ h.1 h'.1, h.2, h'.2, one_mul]⟩
theorem unipotentUpper_one : Up (1 : GL (Fin k) K) := fun a b _ => by simp [one_apply]
theorem upperTriangular_inv₄ {n : GL (Fin k) K} (h : Up n) : Up n⁻¹ := by
  rw [upperUnitriangular_iff_blockTriangular] at *
  refine ⟨blockTriangular_inv_of_blockTriangular₂ h.1, fun a => ?_⟩
  have := blockTriangular_mul_apply_diag₂ h.1 (blockTriangular_inv_of_blockTriangular₂ h.1) a
  rw [← Units.val_mul, mul_inv_cancel, h.2, one_mul, Units.val_one, one_apply_eq] at this
  exact this.symm
theorem det_eq_one_of_unipotentUpper {n : GL (Fin k) K} (h : Up n) : n.val.det = 1 := by
  rw [upperUnitriangular_iff_blockTriangular] at h
  rw [det_of_upperTriangular h.1]; simp [h.2]
theorem mem_maximalCompact_of_unipotentUpper_of_integral {n : GL (Fin k) K} (h : Up n) (i : Int O n) : n ∈ IntegralGeneralLinearSubgroup O k := mem_Kg_of_int_of_valuation_det i (by rw [det_eq_one_of_unipotentUpper h, map_one])
def oneAddSqZeroUnit (X : Matrix (Fin k) (Fin k) K) (h : X * X = 0) : GL (Fin k) K :=
  ⟨1 + X, 1 - X, by simp [add_mul, mul_sub, h], by simp [sub_mul, mul_add, h]⟩
theorem oneAddSqZeroUnit_val (X : Matrix (Fin k) (Fin k) K) (h : X * X = 0) : (oneAddSqZeroUnit X h).val = 1 + X := rfl
theorem oneAddSqZeroUnit_inv_val (X : Matrix (Fin k) (Fin k) K) (h : X * X = 0) : (oneAddSqZeroUnit X h)⁻¹.val = 1 - X := rfl
theorem one_apply_mem_valuationSubring (a b : Fin k) : (1 : Matrix (Fin k) (Fin k) K) a b ∈ O := by
  rw [one_apply]; split_ifs; exacts [one_mem _, zero_mem _]
theorem oneAddSqZeroUnit_mem_maximalCompact (X : Matrix (Fin k) (Fin k) K) (h : X * X = 0) (i : ∀ a b, X a b ∈ O) : oneAddSqZeroUnit X h ∈ IntegralGeneralLinearSubgroup O k :=
  mem_integralGeneralLinearSubgroup_of_integral_inv (fun a b => add_mem (one_apply_mem_valuationSubring a b) (i a b)) fun a b => sub_mem (one_apply_mem_valuationSubring a b) (i a b)
theorem unipotentUpper_oneAddSqZeroUnit (X : Matrix (Fin k) (Fin k) K) (h : X * X = 0) (i : ∀ a b, b ≤ a → X a b = 0) : Up (oneAddSqZeroUnit X h) :=
  fun a b l => by rw [oneAddSqZeroUnit_val, Matrix.add_apply, i a b l, add_zero, one_apply]
theorem vecMulVec_mul_self_eq_zero {x y : Fin k → K} (h : y ⬝ᵥ x = 0) : vecMulVec x y * vecMulVec x y = 0 := by
  rw [vecMulVec_mul_vecMulVec, h]; simp
theorem diagonalZpow_val (a : Fin k → ℤ) : (pw π a).val = diagonal fun i => (π : K) ^ a i := rfl
theorem diagonalZpow_add (a b : Fin k → ℤ) : pw π (a + b) = pw π a * pw π b :=
  Units.ext (by simp [diagonalZpow_val, zpow_add₀])
theorem diagonalZpow_inv (a : Fin k → ℤ) : (pw π a)⁻¹ = pw π (-a) := Units.ext rfl
theorem det_diagonalZpow (a : Fin k → ℤ) : (pw π a).val.det = (π : K) ^ ∑ i, a i := by
  rw [diagonalZpow_val, det_diagonal]
  induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
  | empty => simp
  | insert i s h ih => rw [Finset.prod_insert h, Finset.sum_insert h, ih, zpow_add₀ π.ne_zero]
end PadicSections.G.FunctionFieldLanglands.Lo
