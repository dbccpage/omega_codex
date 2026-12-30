import Gln.Functoriality.SmallRank.Heights.SymplecticFrames.Defs
section
open NumberField IsDedekindDomain Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace AdelicSymplecticBasics
namespace Fr
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {n : ℕ}

def IsIntegralMatrixAt {m k : Type} (v : Pl F) (A : Matrix m k F) : Prop := ∀ i j, CellEstimates.finitePlaceAbs₂ v (A i j) ≤ 1
section
variable {m k l : Type} {v : Pl F}
theorem IsIntegralMatrixAt.mul [Fintype k] {A : Matrix m k F} {B : Matrix k l F} (hA : IsIntegralMatrixAt v A) (hB : IsIntegralMatrixAt v B) :
    IsIntegralMatrixAt v (A * B) := fun i j => by
  rw [mul_apply]
  refine CellEstimates.finitePlaceAbs₂_sum_le v _ _ zero_le_one fun t _ => ?_
  rw [CellEstimates.finitePlaceAbs₂_mul]; exact mul_le_one₀ (hA _ _) (CellEstimates.finitePlaceAbs₂_nonneg _ _) (hB _ _)
theorem IsIntegralMatrixAt.transpose {A : Matrix m k F} (hA : IsIntegralMatrixAt v A) : IsIntegralMatrixAt v Aᵀ := fun i j => hA j i
theorem IsIntegralMatrixAt.add {A B : Matrix m k F} (hA : IsIntegralMatrixAt v A) (hB : IsIntegralMatrixAt v B) : IsIntegralMatrixAt v (A + B) :=
  fun i j => (CellEstimates.finitePlaceAbs₂_add_le v _ _).trans (max_le (hA i j) (hB i j))
theorem IsIntegralMatrixAt.one [DecidableEq m] : IsIntegralMatrixAt v (1 : Matrix m m F) := fun i j => by
  rw [one_apply]; split_ifs <;> simp [CellEstimates.finitePlaceAbs₂_one, CellEstimates.finitePlaceAbs₂_zero]
theorem LocInt.vecMul [Fintype m] {y : m → F} {A : Matrix m k F} (hy : LocInt v y) (hA : IsIntegralMatrixAt v A) :
    LocInt v (y ᵥ* A) := fun j => by
  refine CellEstimates.finitePlaceAbs₂_sum_le v _ _ zero_le_one fun t _ => ?_
  rw [CellEstimates.finitePlaceAbs₂_mul]; exact mul_le_one₀ (hy _) (CellEstimates.finitePlaceAbs₂_nonneg _ _) (hA _ _)
theorem IsInt.locInt {y : m → F} (h : IsInt y) (v : Pl F) : LocInt v y := fun j => by
  obtain ⟨a, ha⟩ := h j; rw [← ha]; exact CellEstimates.finitePlaceAbs₂_int_le_one v a
theorem IsInt.add {x y : m → F} (hx : IsInt x) (hy : IsInt y) : IsInt (x + y) := fun j => by
  obtain ⟨a, ha⟩ := hx j; obtain ⟨b, hb⟩ := hy j
  exact ⟨a + b, by simp [ha, hb]⟩
theorem IsInt.vecMul [Fintype m] {y : m → F} {A : Matrix m k F} (hy : IsInt y)
    (hA : ∀ i, IsInt (A i)) : IsInt (y ᵥ* A) := fun j =>
  CellEstimates.exists_integer_of_absValue_le_one fun v => (hy.locInt v).vecMul (fun i => (hA i).locInt v) j
theorem LocInt.of_smul {y : m → F} {D : F} (hD : CellEstimates.finitePlaceAbs₂ v D = 1) (h : LocInt v (D • y)) :
    LocInt v y := fun j => by
  have := h j
  rwa [Pi.smul_apply, smul_eq_mul, CellEstimates.finitePlaceAbs₂_mul, hD, one_mul] at this
theorem LocInt.exists_den [Fintype m] {x : m → F} (h : LocInt v x) :
    ∃ D : F, CellEstimates.finitePlaceAbs₂ v D = 1 ∧ IsInt (D • x) := by
  classical
  choose D hD hD' using fun j => CellEstimates.exists_primeTo_den {v} (x j)
  have h1 : ∀ j, CellEstimates.finitePlaceAbs₂ v (D j : F) = 1 := fun j => (hD j).absValue_eq_one_of_primeTo (Finset.mem_singleton_self v)
  have h2 : ∀ j, ∃ a : 𝓞 F, (a : F) = D j * x j := fun j =>
    CellEstimates.exists_ringOfIntegers_eq_of_mem_sIntegerRing (hD' j) fun w hw => by
      rw [Finset.mem_singleton.1 hw, CellEstimates.finitePlaceAbs₂_mul, h1, one_mul]; exact h j
  refine ⟨((∏ j, D j : 𝓞 F) : F), ?_, fun j => ?_⟩
  · rw [CellEstimates.finitePlaceAbs₂_int_eq_one_iff]
    intro hm
    obtain ⟨j, -, hj⟩ := (v.isPrime.prod_mem_iff).1 hm
    exact (hD j).2 v (Finset.mem_singleton_self v) hj
  · obtain ⟨a, ha⟩ := h2 j
    refine ⟨(∏ i ∈ Finset.univ.erase j, D i) * a, ?_⟩
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
    simp only [map_mul, RingOfIntegers.coe_eq_algebraMap] at ha ⊢
    rw [ha, Pi.smul_apply, smul_eq_mul, mul_assoc]
end

theorem exists_minor_ne {K κ : Type} [Field K] [Fintype κ] (R : Matrix (Fin n) κ K)
    (h : ∀ y, y ᵥ* R = 0 → y = 0) : ∃ σ : Fin n → κ, (R.submatrix id σ).det ≠ 0 := by
  classical
  have hli : LinearIndependent K R.row := by
    rw [← Matrix.vecMul_injective_iff]
    exact (injective_iff_map_eq_zero (R.vecMulLinear)).2 h
  have hr : Module.finrank K (Submodule.span K (Set.range R.col)) = n := by
    rw [← rank_eq_finrank_span_cols, hli.rank_matrix, Fintype.card_fin]
  obtain ⟨f, hf, -, hi⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range R.col)
  choose σ hσ using hf
  refine ⟨fun i => σ (Fin.cast hr.symm i), ?_⟩
  have : LinearIndependent K (R.submatrix id fun i => σ (Fin.cast hr.symm i)).col := by
    have := hi.comp (Fin.cast hr.symm) (Fin.cast_injective _)
    have e : (R.submatrix id fun i => σ (Fin.cast hr.symm i)).col = f ∘ Fin.cast hr.symm := by
      ext i j; simp [← hσ]
    rw [e]; exact this
  exact ((isUnit_iff_isUnit_det _).1 (linearIndependent_cols_iff_isUnit.1 this)).ne_zero

theorem cramer_minor {K κ : Type} [Field K] (R : Matrix (Fin n) κ K) (σ : Fin n → κ)
    (h : (R.submatrix id σ).det ≠ 0) (i : Fin n) (j : κ) :
    (R.submatrix id σ).det * ((R.submatrix id σ)⁻¹ * R) i j =
      (R.submatrix id (Function.update σ i j)).det := by
  have := congrFun (det_smul_inv_mulVec_eq_cramer (R.submatrix id σ) (R.col j) (Ne.isUnit h)) i
  rw [cramer_apply] at this
  refine Eq.trans ?_ (this.trans ?_)
  · rfl
  · congr 1; ext a b
    by_cases hb : b = i
    · subst hb; simp
    · simp [updateCol_ne hb, Function.update_of_ne hb]

theorem exists_max_minor (v : Pl F) (R : Rows F n) (h : ∀ y, y ᵥ* R = 0 → y = 0) :
    ∃ σ : Fin n → Fin n ⊕ Fin n, (R.submatrix id σ).det ≠ 0 ∧
      IsIntegralMatrixAt v ((R.submatrix id σ)⁻¹ * R) := by
  obtain ⟨σ0, h0⟩ := exists_minor_ne R h
  have : Nonempty (Fin n → Fin n ⊕ Fin n) := ⟨σ0⟩
  obtain ⟨σ, hσ⟩ := Finite.exists_max fun σ : Fin n → Fin n ⊕ Fin n =>
    CellEstimates.finitePlaceAbs₂ v (R.submatrix id σ).det
  have hp : 0 < CellEstimates.finitePlaceAbs₂ v (R.submatrix id σ).det := (CellEstimates.finitePlaceAbs₂_pos v h0).trans_le (hσ σ0)
  have hne : (R.submatrix id σ).det ≠ 0 := fun e => by rw [e, CellEstimates.finitePlaceAbs₂_zero] at hp; exact hp.false
  refine ⟨σ, hne, fun i j => ?_⟩
  have := hσ (Function.update σ i j)
  rw [← cramer_minor R σ hne, CellEstimates.finitePlaceAbs₂_mul] at this
  exact (mul_le_iff_le_one_right hp).1 this

theorem exists_prim (v : Pl F) (R : Rows F n) (h : ∀ y, y ᵥ* R = 0 → y = 0) :
    ∃ c : Matrix (Fin n) (Fin n) F, c.det ≠ 0 ∧ Prim v (c * R) := by
  obtain ⟨σ, hσ, hI⟩ := exists_max_minor v R h
  refine ⟨(R.submatrix id σ)⁻¹, (isUnit_nonsing_inv_det _ (Ne.isUnit hσ)).ne_zero,
    fun y => ⟨fun hy j => ?_, fun hy => hy.vecMul hI⟩⟩
  have e : (y ᵥ* ((R.submatrix id σ)⁻¹ * R)) (σ j) =
      (y ᵥ* ((R.submatrix id σ)⁻¹ * R.submatrix id σ)) j := rfl
  have := hy (σ j)
  rwa [e, nonsing_inv_mul _ (Ne.isUnit hσ), vecMul_one] at this

theorem Prim.mInt {v : Pl F} {R : Rows F n} (h : Prim v R) : IsIntegralMatrixAt v R := fun i j => by
  have := (h (Pi.single i 1)).2 (fun t => by
    rw [Pi.single_apply]; split_ifs <;> simp [CellEstimates.finitePlaceAbs₂_one, CellEstimates.finitePlaceAbs₂_zero]) j
  rwa [single_one_vecMul] at this

theorem Prim.mul {v : Pl F} {R : Rows F n} (h : Prim v R) {a : Matrix (Fin n) (Fin n) F}
    (ha : ∀ y, LocInt v (y ᵥ* a) ↔ LocInt v y) : Prim v (a * R) := fun y => by
  rw [← vecMul_vecMul, h, ha]

theorem locInt_gl {v : Pl F} (a : GL (Fin n) F) (h1 : IsIntegralMatrixAt v a.val) (h2 : IsIntegralMatrixAt v (a⁻¹).val)
    (y : Fin n → F) : LocInt v (y ᵥ* a.val) ↔ LocInt v y :=
  ⟨fun h => by simpa using h.vecMul h2, fun h => h.vecMul h1⟩

theorem absv_vecMul_apply_le_mul {v : Pl F} {E : Matrix (Fin n) (Fin n) F} {y : Fin n → F} {r t : ℝ}
    (hr : 0 ≤ r) (ht : 0 ≤ t) (hy : ∀ s, CellEstimates.finitePlaceAbs₂ v (y s) ≤ r) (hE : ∀ i j, CellEstimates.finitePlaceAbs₂ v (E i j) ≤ t)
    (i : Fin n) : CellEstimates.finitePlaceAbs₂ v ((y ᵥ* E) i) ≤ r * t := by
  have e : (y ᵥ* E) i = ∑ s, y s * E s i := rfl
  rw [e]
  refine CellEstimates.finitePlaceAbs₂_sum_le v Finset.univ (fun s => y s * E s i) (mul_nonneg hr ht) fun s _ => ?_
  rw [CellEstimates.finitePlaceAbs₂_mul]; exact mul_le_mul (hy s) (hE s i) (CellEstimates.finitePlaceAbs₂_nonneg _ _) hr

theorem aux_max {p q r t : ℝ} (ht : 0 ≤ t) (h1 : q ≤ r * (1 / 2)) (h2 : r ≤ max p q) (h4 : p ≤ t) :
    r ≤ t := by
  rcases le_max_iff.1 h2 with h3 | h3 <;> linarith

theorem le_of_one_add {v : Pl F} {E : Matrix (Fin n) (Fin n) F}
    (hE : ∀ i j, CellEstimates.finitePlaceAbs₂ v (E i j) ≤ 1 / 2) {y : Fin n → F} {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ j, CellEstimates.finitePlaceAbs₂ v ((y ᵥ* (1 + E)) j) ≤ t) (j : Fin n) : CellEstimates.finitePlaceAbs₂ v (y j) ≤ t := by
  have : Nonempty (Fin n) := ⟨j⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => CellEstimates.finitePlaceAbs₂ v (y i)
  refine (hi j).trans ?_
  have e : (y ᵥ* (1 + E)) i - (y ᵥ* E) i = y i := by
    rw [vecMul_add, vecMul_one, Pi.add_apply, add_sub_cancel_right]
  have h1 := absv_vecMul_apply_le_mul (CellEstimates.finitePlaceAbs₂_nonneg v (y i)) (by norm_num) hi hE i
  have h2 := CellEstimates.finitePlaceAbs₂_sub_le v ((y ᵥ* (1 + E)) i) ((y ᵥ* E) i)
  rw [e] at h2
  exact aux_max ht h1 h2 (h i)

theorem locInt_one_add {v : Pl F} {E : Matrix (Fin n) (Fin n) F}
    (hE : ∀ i j, CellEstimates.finitePlaceAbs₂ v (E i j) ≤ 1 / 2) (y : Fin n → F) :
    LocInt v (y ᵥ* (1 + E)) ↔ LocInt v y :=
  ⟨fun h => le_of_one_add hE zero_le_one h,
    fun h => h.vecMul (IsIntegralMatrixAt.one.add fun i j => (hE i j).trans (by norm_num))⟩

theorem det_one_add_ne {v : Pl F} {E : Matrix (Fin n) (Fin n) F}
    (hE : ∀ i j, CellEstimates.finitePlaceAbs₂ v (E i j) ≤ 1 / 2) : (1 + E).det ≠ 0 := fun h => by
  obtain ⟨y, hy, e⟩ := exists_vecMul_eq_zero_iff.2 h
  refine hy (funext fun j => by_contra fun hj => ?_)
  have := le_of_one_add hE le_rfl (y := y) (fun j => by rw [e]; exact (CellEstimates.finitePlaceAbs₂_zero v).le) j
  exact (CellEstimates.finitePlaceAbs₂_pos v hj).not_ge this
end Fr
end AdelicSymplecticBasics
end
end
section
open NumberField IsDedekindDomain Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace AdelicSymplecticBasics
namespace Fr
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {n : ℕ}

theorem exists_small (T : Finset (Pl F)) (y : 𝓞 F) (hy : ∀ v ∈ T, y ∈ v.asIdeal)
    (E : Matrix (Fin n) (Fin n) F) : ∃ k : ℕ, 1 ≤ k ∧ ∀ v ∈ T, ∀ z : 𝓞 F, y ^ k ∣ z → ∀ i j,
      CellEstimates.finitePlaceAbs₂ v (((z : F) • E) i j) ≤ 1 / 2 := by
  obtain ⟨k, hk⟩ := CellEstimates.exists_absValue_pow_mul_le_one T (y : F)
    (fun v hv => (CellEstimates.absValue_lt_one_iff_mem_asIdeal v y).2 (hy v hv))
    fun v => 2 * ∑ p : Fin n × Fin n, CellEstimates.finitePlaceAbs₂ v (E p.1 p.2)
  refine ⟨k + 1, by omega, fun v hv z hz i j => ?_⟩
  obtain ⟨c, rfl⟩ := (pow_dvd_pow y (Nat.le_succ k)).trans hz |>.trans (dvd_refl z)
  have h1 := hk v hv
  have h2 : CellEstimates.finitePlaceAbs₂ v (E i j) ≤ ∑ p : Fin n × Fin n, CellEstimates.finitePlaceAbs₂ v (E p.1 p.2) :=
    Finset.single_le_sum (f := fun p : Fin n × Fin n => CellEstimates.finitePlaceAbs₂ v (E p.1 p.2))
      (fun p _ => CellEstimates.finitePlaceAbs₂_nonneg _ _) (Finset.mem_univ (i, j))
  have e : (((y ^ k * c : 𝓞 F) : F) • E) i j = (y : F) ^ k * (c : F) * E i j := by simp
  rw [e, CellEstimates.finitePlaceAbs₂_mul, CellEstimates.finitePlaceAbs₂_mul, CellEstimates.finitePlaceAbs₂_pow]
  have h3 := CellEstimates.finitePlaceAbs₂_int_le_one v c
  have h4 := pow_nonneg (CellEstimates.finitePlaceAbs₂_nonneg v (y : F)) k
  have h5 := CellEstimates.finitePlaceAbs₂_nonneg v (E i j)
  have h6 := CellEstimates.finitePlaceAbs₂_nonneg v (c : F)
  generalize ∑ p : Fin n × Fin n, CellEstimates.finitePlaceAbs₂ v (E p.1 p.2) = s at h1 h2
  generalize CellEstimates.finitePlaceAbs₂ v (y : F) ^ k = p at h1 h4
  generalize CellEstimates.finitePlaceAbs₂ v (c : F) = q at h3 h6
  generalize CellEstimates.finitePlaceAbs₂ v (E i j) = r at h2 h5
  have : q * r ≤ s := (mul_le_of_le_one_left h5 h3).trans h2
  have := mul_le_mul_of_nonneg_left this h4
  nlinarith

theorem inj_mul {R : Rows F n} (h : ∀ y, y ᵥ* R = 0 → y = 0) {c : Matrix (Fin n) (Fin n) F}
    (hc : c.det ≠ 0) (y : Fin n → F) (hy : y ᵥ* (c * R) = 0) : y = 0 := by
  rw [← vecMul_vecMul] at hy
  by_contra h'
  exact hc (exists_vecMul_eq_zero_iff.1 ⟨y, h', h _ hy⟩)

theorem exists_prim_finset (S : Finset (Pl F)) (R : Rows F n) (h : ∀ y, y ᵥ* R = 0 → y = 0) :
    ∃ δ : Matrix (Fin n) (Fin n) F, δ.det ≠ 0 ∧ ∀ v ∈ S, Prim v (δ * R) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, by simp, by simp⟩
  | insert v S hv ih =>
    obtain ⟨δ, hδ, hP⟩ := ih
    obtain ⟨c, hc, hPc⟩ := exists_prim v (δ * R) (inj_mul h hδ)
    obtain ⟨x, hx⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := insert v S)
      (fun v : Pl F => v.asIdeal) (fun _ => 1) (fun v _ => v.prime)
      (fun v _ w _ h h' => h (HeightOneSpectrum.ext h')) (fun w => if w.1 ∈ S then 1 else 0)
    have hxv : x ∈ v.asIdeal := by simpa [hv] using hx v (Finset.mem_insert_self _ _)
    obtain ⟨N, -, hN⟩ := exists_small {v} x (by simpa using hxv) (c⁻¹ - 1)
    obtain ⟨M, -, hM⟩ := exists_small S (1 - x ^ N) (fun w hw => by
      have h1 : x - 1 ∈ w.asIdeal := by simpa [hw] using hx w (Finset.mem_insert_of_mem hw)
      have h2 : x - 1 ∣ x ^ N - 1 := by simpa using sub_dvd_pow_sub_pow x 1 N
      rw [← neg_sub]; exact neg_mem (Ideal.mem_of_dvd _ h2 h1)) (c - 1)
    have ha := hN v (Finset.mem_singleton_self v) (1 - (1 - x ^ N) ^ M)
      (by simpa using sub_dvd_pow_sub_pow 1 (1 - x ^ N) M)
    have hb := fun w hw => hM w hw _ dvd_rfl
    generalize (1 - x ^ N) ^ M = b at ha hb
    have e : 1 + (b : F) • (c - 1) = (1 + ((1 - b : 𝓞 F) : F) • (c⁻¹ - 1)) * c := by
      rw [Matrix.add_mul, Matrix.smul_mul, Matrix.sub_mul, nonsing_inv_mul _ (Ne.isUnit hc),
        Matrix.one_mul]
      have : ((1 - b : 𝓞 F) : F) = 1 - (b : F) := by simp
      rw [this]; module
    refine ⟨(1 + (b : F) • (c - 1)) * δ, ?_, fun w hw => ?_⟩
    · rw [e, det_mul, det_mul]; exact mul_ne_zero (mul_ne_zero (det_one_add_ne ha) hc) hδ
    · rcases Finset.mem_insert.1 hw with rfl | hw
      · rw [e, Matrix.mul_assoc, Matrix.mul_assoc]; exact hPc.mul (locInt_one_add ha)
      · rw [Matrix.mul_assoc]; exact (hP w hw).mul (locInt_one_add (hb w hw))

theorem finite_setOf_absv_ne_one (x : F) (hx : x ≠ 0) : {v : Pl F | CellEstimates.finitePlaceAbs₂ v x ≠ 1}.Finite :=
  CellEstimates.absValue_hasFiniteMulSupport hx
theorem finite_not_mInt (A : Matrix (Fin n) (Fin n) F) : {v : Pl F | ¬ IsIntegralMatrixAt v A}.Finite := by
  refine (Set.finite_iUnion fun p : Fin n × Fin n =>
    (show {v : Pl F | ¬ CellEstimates.finitePlaceAbs₂ v (A p.1 p.2) ≤ 1}.Finite from ?_)).subset fun v hv => ?_
  · rcases eq_or_ne (A p.1 p.2) 0 with h | h
    · simp [h, CellEstimates.finitePlaceAbs₂_zero]
    · exact (finite_setOf_absv_ne_one _ h).subset fun v hv e => hv (le_of_eq e)
  · simp only [IsIntegralMatrixAt, Set.mem_ofPred_eq, not_forall] at hv
    obtain ⟨i, j, h⟩ := hv
    exact Set.mem_iUnion.2 ⟨(i, j), h⟩

theorem HasBoundedIndex.inj {e : ℕ} (he : 1 ≤ e) {R : Rows F n} (h : HasBoundedIndex e R) (y : Fin n → F)
    (hy : y ᵥ* R = 0) : y = 0 := by
  ext j
  by_contra hj
  have he' : (e : F) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  obtain ⟨a, ha⟩ := h.2 ((2 * e * y j)⁻¹ • y) (by
    rw [smul_vecMul, hy, smul_zero]; exact fun _ => ⟨0, by simp⟩) j
  have h2 : ((2 : ℕ) : 𝓞 F) * a = 1 := by
    apply RingOfIntegers.coe_injective
    simp only [map_mul, map_natCast, map_one]
    rw [← RingOfIntegers.coe_eq_algebraMap, ha]
    simp only [Pi.smul_apply, smul_eq_mul]
    have : y j ≠ 0 := hj
    field_simp
    norm_num
  have h3 := congrArg CellEstimates.nrm h2
  rw [CellEstimates.nrm_mul, CellEstimates.nrm_natCast, CellEstimates.nrm_one] at h3
  have h4 := CellEstimates.one_le_nrm (a := a) (by rintro rfl; simp at h2)
  have h5 : (1 : ℝ) < ((2 : ℕ) : ℝ) ^ Module.finrank ℚ F :=
    one_lt_pow₀ (by norm_num) (Nat.pos_iff_ne_zero.1 CellEstimates.finrank_pos')
  nlinarith

theorem HasBoundedIndex.prim {e : ℕ} {R : Rows F n} (h : HasBoundedIndex e R) {v : Pl F} (hv : CellEstimates.finitePlaceAbs₂ v (e : F) = 1) :
    Prim v R := fun y => by
  refine ⟨fun hy => ?_, fun hy => hy.vecMul fun i => (h.1 i).locInt v⟩
  obtain ⟨D, hD, hI⟩ := hy.exists_den
  rw [← smul_vecMul] at hI
  exact (((h.2 _ hI).locInt v).of_smul hv).of_smul hD

theorem HasBoundedIndex.exists_cls (S0 : Finset (Pl F)) {e : ℕ} (he : 1 ≤ e) {R : Rows F n} (h : HasBoundedIndex e R) :
    ∃ (δ : GL (Fin n) F) (cls : Pl F → GL (Fin n) F), {v | cls v ≠ 1}.Finite ∧
      (∀ v ∈ S0, cls v = 1) ∧ ∀ v, Prim v ((cls v).valᵀ * (δ.val * R)) := by
  classical
  obtain ⟨δ, hδ, hP⟩ := exists_prim_finset S0 R (h.inj he)
  choose c hc hPc using fun v => exists_prim v (δ * R) (inj_mul (h.inj he) hδ)
  let δ' : GL (Fin n) F := GeneralLinearGroup.mkOfDetNeZero δ hδ
  refine ⟨δ', fun v => if Prim v (δ * R) then 1 else
    GeneralLinearGroup.mkOfDetNeZero (c v)ᵀ (by rw [det_transpose]; exact hc v), ?_,
    fun v hv => if_pos (hP v hv), fun v => ?_⟩
  · refine ((finite_setOf_absv_ne_one (e : F) (Nat.cast_ne_zero.2 (by omega))).union
      ((finite_not_mInt δ'.val).union (finite_not_mInt (δ'⁻¹).val))).subset fun v hv => ?_
    by_contra hn
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hn
    exact hv (if_pos ((h.prim hn.1).mul (locInt_gl δ' hn.2.1 hn.2.2)))
  · change Prim v (_ * (δ * R))
    beta_reduce
    split_ifs with hv
    · simpa using hv
    · exact hPc v

def tag (e : ℕ) (R : Rows F n) : Set (Fin n → 𝓞 F ⧸ Ideal.span {(e : 𝓞 F)}) :=
  {q | ∃ z : Fin n → 𝓞 F, (∀ i, Ideal.Quotient.mk _ (z i) = q i) ∧
    IsInt ((fun i => (z i : F) / e) ᵥ* R)}

theorem isInt_of_tag {e : ℕ} (he : 1 ≤ e) {R R' : Rows F n} (h : HasBoundedIndex e R) (h' : HasBoundedIndex e R')
    (ht : tag e R = tag e R') {y : Fin n → F} (hy : IsInt (y ᵥ* R)) : IsInt (y ᵥ* R') := by
  have he' : (e : F) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  choose z hz using h.2 y hy
  have hyz : y = fun i => (z i : F) / e := by
    ext i; rw [hz i]; simp [he']
  have : (fun i => Ideal.Quotient.mk _ (z i)) ∈ tag e R' := ht ▸ ⟨z, fun _ => rfl, hyz ▸ hy⟩
  obtain ⟨z', hz', hI⟩ := this
  have hd : ∀ i, ∃ a : 𝓞 F, a * e = z i - z' i := fun i =>
    Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 (hz' i).symm)
  choose a ha using hd
  have : y = (fun i => (z' i : F) / e) + fun i => (a i : F) := by
    ext i
    have := congrArg (fun t : 𝓞 F => (t : F)) (ha i)
    simp only [map_mul, map_sub, map_natCast] at this
    simp only [hyz, Pi.add_apply, RingOfIntegers.coe_eq_algebraMap]
    field_simp
    linear_combination -this
  rw [this, add_vecMul]
  exact hI.add (IsInt.vecMul (fun i => ⟨a i, rfl⟩) h'.1)

theorem locInt_of_tag {e : ℕ} (he : 1 ≤ e) {R R' : Rows F n} (h : HasBoundedIndex e R) (h' : HasBoundedIndex e R')
    (ht : tag e R = tag e R') {v : Pl F} {y : Fin n → F} (hy : LocInt v (y ᵥ* R)) :
    LocInt v (y ᵥ* R') := by
  obtain ⟨D, hD, hI⟩ := hy.exists_den
  rw [← smul_vecMul] at hI
  have := (isInt_of_tag he h h' ht hI).locInt v
  rw [smul_vecMul] at this
  exact this.of_smul hD

theorem classes (S0 : Finset (Pl F)) : StClasses F S0 n := by
  intro e he
  have hfin : Finite (𝓞 F ⧸ Ideal.span {(e : 𝓞 F)}) :=
    Ideal.finiteQuotientOfFreeOfNeBot _ (by simp; omega)
  have key : ∀ i : Set (Fin n → 𝓞 F ⧸ Ideal.span {(e : 𝓞 F)}),
      ∃ (δ : GL (Fin n) F) (cls : Pl F → GL (Fin n) F), {v | cls v ≠ 1}.Finite ∧
      (∀ v ∈ S0, cls v = 1) ∧ ∀ R, HasBoundedIndex e R → tag e R = i →
        ∀ v, Prim v ((cls v).valᵀ * (δ.val * R)) := by
    intro i
    by_cases hi : ∃ R, HasBoundedIndex e R ∧ tag e R = i
    · obtain ⟨R0, h0, rfl⟩ := hi
      obtain ⟨δ, cls, h1, h2, h3⟩ := h0.exists_cls S0 he
      refine ⟨δ, cls, h1, h2, fun R hR ht v y => ?_⟩
      rw [← h3 v y, ← vecMul_vecMul, ← vecMul_vecMul, ← vecMul_vecMul, ← vecMul_vecMul]
      exact ⟨locInt_of_tag he hR h0 ht, locInt_of_tag he h0 hR ht.symm⟩
    · exact ⟨1, fun _ => 1, by simp, fun _ _ => rfl, fun R hR ht => (hi ⟨R, hR, ht⟩).elim⟩
  choose δ cls h1 h2 h3 using key
  exact ⟨_, inferInstance, δ, cls, h1, h2, fun R hR => ⟨tag e R, h3 _ R hR rfl⟩⟩
end Fr
end AdelicSymplecticBasics
end
end
