import Gln.ForMathlib.NumberField.House.Bounds
import Gln.ForMathlib.Polynomial.ProjectiveLine.JetMatrix
later_mathlib

open Function Polynomial NumberField Finset Module Matrix

namespace ParabolicBundle

variable {F : Type} [Field F] [NumberField F] {θ : 𝓞 F} {m e : ℕ}
  (injective : Injective fun σ : F →+* ℂ => σ θ)
include injective

local notation "g" => minpolyDiv ℤ θ
local notation "ι" σ:max => RingHom.comp σ (algebraMap (𝓞 F) F)

open Classical in
theorem map_minpolyDiv (σ : F →+* ℂ) : (g).map (ι σ) = ∏ τ ∈ univ.erase σ, (X - C (τ θ)) := by
  have root (τ) (ne : τ ∈ univ.erase σ) : X - C (τ θ) ∣ (g).map (ι σ) := by
    simpa [dvd_iff_isRoot, eval_map, injective.ne (ne_of_mem_erase ne).symm] using!
      eval₂_minpolyDiv_self θ (ι σ).toIntAlgHom (ι τ).toIntAlgHom
  refine eq_of_monic_of_dvd_of_natDegree_le (monic_prod_X_sub_C ..)
    ((minpolyDiv_monic θ.isIntegral).map _)
    (prod_dvd_of_coprime ((pairwise_coprime_X_sub_C injective).set_pairwise _) root) ?_
  grw [natDegree_map_le, natDegree_minpolyDiv, minpoly.natDegree_le, RingOfIntegers.rank]
  simp [natDegree_prod_of_monic, monic_X_sub_C, Embeddings.card]

theorem jetMatrix_mulVec_trace_coeff {q : (𝓞 F)[X]} (dvd : g ^ m ∣ q) (lt : q.natDegree < e)
    (k : Fin m) :
    (jetMatrix (.some θ) e m *ᵥ fun i => Algebra.trace ℤ _ (q.coeff i)) k =
      (taylor θ q).coeff k := by
  obtain ⟨τ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have trace_eq (i) : (Algebra.trace ℤ _ (q.coeff i) : ℂ) = (∑ σ, q.map (ι σ)).coeff i := by
    simpa [← Algebra.coe_trace_int] using ratCast_trace_eq_sum (q.coeff i : F)
  have degree_lt : (∑ σ : F →+* ℂ, q.map (ι σ)).natDegree < e :=
    (natDegree_sum_le_of_forall_le _ _ fun _ _ => natDegree_map_le).trans_lt lt
  have vanishes (σ) (ne : σ ≠ τ) : (taylor (τ θ) (q.map (ι σ))).coeff k = 0 := by
    have order := calc (X - C (τ θ)) ^ m
      _ ∣ (g).map (ι σ) ^ m := by
          grw [map_minpolyDiv injective, ← dvd_prod_of_mem _ (a := τ) (by simp [ne.symm])]
      _ ∣ q.map (ι σ) := by simpa using Polynomial.map_dvd (ι σ) dvd
    exact X_pow_dvd_iff.1 (X_sub_C_pow_dvd_iff.1 order) k k.2
  refine RingOfIntegers.ext (τ.injective ?_)
  calc _ = (jetMatrix (.some (τ θ)) e m *ᵥ ((∑ σ, q.map (ι σ)).coeff ·)) k := by
        simp [trace_eq, mulVec, dotProduct, jetMatrix_coe_apply]
    _ = (taylor (τ θ) (∑ σ, q.map (ι σ))).coeff k := jetMatrix_coe_mulVec _ degree_lt k
    _ = ((taylor θ q).map (ι τ)).coeff k := by simp [Fintype.sum_eq_single τ vanishes]
    _ = _ := coeff_map ..

local notation "N" => finrank ℚ F * m

omit injective in
theorem natDegree_pow_mul_minpolyDiv_pow_lt {l : ℕ} (lt : l < m) :
    ((X - C θ) ^ l * g ^ m).natDegree < N := by
  have degree : (g).natDegree + 1 ≤ finrank ℚ F := by
    grw [natDegree_minpolyDiv_succ θ.isIntegral, minpoly.natDegree_le, RingOfIntegers.rank]
  calc _ ≤ l + m * (g).natDegree := by
        grw [natDegree_mul_le, natDegree_pow_le, natDegree_pow_le, natDegree_X_sub_C, mul_one]
    _ < ((g).natDegree + 1) * m := by lia
    _ ≤ N := by gcongr

theorem house_coeff_pow_mul_minpolyDiv_pow_le {H : ℝ} (one_le : 1 ≤ H) (θ_le : house (θ : F) ≤ H)
    {l : ℕ} (lt : l < m) (i : ℕ) :
    house (((X - C θ) ^ l * g ^ m).coeff i : F) ≤ (2 * H) ^ N := by
  classical
  set p := (X - C θ) ^ l * g ^ m
  refine house_le_iff_forall_embedding.2 fun σ => ?_
  have monic : p.Monic := ((monic_X_sub_C θ).pow l).mul ((minpolyDiv_monic θ.isIntegral).pow m)
  have factors : p.map (ι σ) =
      (X - C (σ θ)) ^ l * (∏ τ ∈ univ.erase σ, (X - C (τ θ))) ^ m := by
    simp [p, map_minpolyDiv injective]
  have roots (z) (hz : z ∈ (p.map (ι σ)).roots) : ‖z‖ ≤ H := by
    obtain ⟨τ, rfl⟩ : ∃ τ : F →+* ℂ, z = τ θ := by
      by_contra! ne
      simpa [factors, eval_prod, prod_eq_zero_iff, sub_eq_zero, ne] using isRoot_of_mem_roots hz
    exact (norm_embedding_le_house ..).trans θ_le
  have degree_le : p.natDegree ≤ N := (natDegree_pow_mul_minpolyDiv_pow_lt lt).le
  calc _ = ‖(p.map (ι σ)).coeff i‖ := congrArg _ (coeff_map (ι σ) i).symm
    _ ≤ max H 1 ^ N * (N).choose (N / 2) :=
        coeff_bdd_of_roots_le _ monic (IsAlgClosed.splits _) degree_le roots i
    _ ≤ H ^ N * (2 ^ N : ℕ) := by grw [max_eq_left one_le, Nat.choose_le_two_pow]
    _ = (2 * H) ^ N := by simp [mul_pow, mul_comm]

theorem exists_bounded_hermite_interpolation {H : ℝ} (one_le : 1 ≤ H) (θ_le : house (θ : F) ≤ H) :
    ∃ T : Matrix (Fin m) (Fin m) (𝓞 F), T.det ≠ 0 ∧ (∀ k l, T k l ≠ 0 → l ≤ k) ∧
      ∀ B ≥ 0, ∀ V : Fin m → 𝓞 F, (∀ l, house (V l : F) ≤ B) → ∃ Z : ℕ → ℤ,
        (∀ i, |(Z i : ℝ)| ≤ (4 * H) ^ N * B) ∧
        ∀ e ≥ N, jetMatrix (.some θ) e m *ᵥ (Z ·.1) = T *ᵥ V := by
  classical
  let p (l : Fin m) := (X - C θ) ^ l.1 * g ^ m
  let T : Matrix (Fin m) (Fin m) (𝓞 F) := .of fun k l => (taylor θ (p l)).coeff k
  have entry (k l) : T k l = if l ≤ k then (taylor θ g ^ m).coeff (k - l) else 0 := by
    simp [T, p, coeff_X_pow_mul']
  have triangular (k l) (ne : T k l ≠ 0) : l ≤ k := by grind
  have diagonal (k) : T k k = (g).eval θ ^ m := by
    simp [entry, coeff_zero_eq_eval_zero, taylor_eval]
  have value_ne : (g).eval θ ≠ 0 := by
    obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
    refine ne_zero_of_map (f := ι σ) ?_
    calc (ι σ) ((g).eval θ)
      _ = ∏ τ ∈ univ.erase σ, (σ θ - τ θ) := by
          rw [← eval_map_apply, map_minpolyDiv injective]
          simp [eval_prod]
      _ ≠ 0 := prod_ne_zero_iff.2 fun τ hτ => sub_ne_zero.2 (injective.ne (ne_of_mem_erase hτ).symm)
  have det_ne : T.det ≠ 0 := by
    rw [T.det_of_isLowerTriangular fun k l lt => (entry k l).trans (if_neg lt.not_ge)]
    simp [diagonal, value_ne]
  refine ⟨T, det_ne, triangular, fun B nonneg V small => ?_⟩
  let q := ∑ l, C (V l) * p l
  refine ⟨fun i => Algebra.trace ℤ _ (q.coeff i), fun i => ?size,
    fun e le => funext fun k => ?jets⟩
  case size =>
    have term_le (l) : house (V l * (p l).coeff i : F) ≤ B * (2 * H) ^ N := by
      grw [house_mul_le]
      exact mul_le_mul (small l) (house_coeff_pow_mul_minpolyDiv_pow_le injective one_le θ_le l.2 i)
        (house_nonneg _) nonneg
    calc _ ≤ finrank ℚ F * house (∑ l, V l * (p l).coeff i : F) := by
          grw [← abs_trace_le_finrank_mul_house, ← Rat.cast_intCast, Algebra.coe_trace_int]
          simp [q]
      _ ≤ (N : ℕ) * (2 * H) ^ N * B := by
          grw [house_sum_le_sum_house, term_le, Fin.sum_const]
          exact le_of_eq (by push_cast; ring)
      _ ≤ (2 ^ N : ℕ) * (2 * H) ^ N * B := by gcongr; exact Nat.lt_two_pow_self.le
      _ = (4 * H) ^ N * B := by
          push_cast [← mul_pow]
          ring
  case jets =>
    have multiple : g ^ m ∣ q := dvd_sum fun l _ => (dvd_mul_left ..).mul_left _
    have degree_lt (l) : (p l).natDegree < N := natDegree_pow_mul_minpolyDiv_pow_lt l.2
    have degree_le : q.natDegree ≤ N - 1 := natDegree_sum_le_of_forall_le _ _ fun l _ =>
      (natDegree_C_mul_le ..).trans (Nat.le_sub_one_of_lt (degree_lt l))
    calc _ = (taylor θ q).coeff k :=
          jetMatrix_mulVec_trace_coeff injective multiple (by grind [degree_lt k]) k
      _ = ∑ l, V l * (taylor θ (p l)).coeff k := by simp [q]
      _ = (T *ᵥ V) k := sum_congr rfl fun l _ => mul_comm ..

end ParabolicBundle
