import Mathlib

namespace PadicSections.G.RankOneMatrixTrace

open Matrix

variable {L : Type} [Field L]

theorem fact2 (N : Matrix (Fin 2) (Fin 2) L) (hN : N.det = 0) : ∃ u v : Fin 2 → L, N = vecMulVec u v ∧
    ∀ τ : L →+* L, (∀ i j, τ (N i j) = N i j) → (∀ i, τ (u i) = u i) ∧ ∀ i, τ (v i) = v i := by
  rw [Matrix.det_fin_two] at hN
  by_cases h0 : N 0 0 ≠ 0
  · refine ⟨![1, N 1 0 / N 0 0], ![N 0 0, N 0 1], ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [vecMulVec]
      · field_simp
      · field_simp; linear_combination hN
    · intro τ hτ; constructor <;> intro i <;> fin_cases i <;> simp [map_div₀, hτ]
  by_cases h1 : N 0 1 ≠ 0
  · push Not at h0
    have h10 : N 1 0 = 0 := by
      rw [h0, zero_mul, zero_sub, neg_eq_zero] at hN
      exact (mul_eq_zero.mp hN).resolve_left h1
    refine ⟨![1, N 1 1 / N 0 1], ![N 0 0, N 0 1], ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [vecMulVec, h0, h10]
      field_simp
    · intro τ hτ; constructor <;> intro i <;> fin_cases i <;> simp [map_div₀, hτ]
  push Not at h0 h1
  refine ⟨![0, 1], ![N 1 0, N 1 1], ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [vecMulVec, h0, h1]
  · intro τ hτ; constructor <;> intro i <;> fin_cases i <;> simp [hτ]

theorem vecMulVec_map_ringHom (u v : Fin 2 → L) (τ : L →+* L) : (vecMulVec u v).map τ = vecMulVec (fun i => τ (u i)) (fun i => τ (v i)) := by
  ext i j; simp [vecMulVec, map_mul]

theorem dot_map (u v : Fin 2 → L) (τ : L →+* L) : (fun i => τ (u i)) ⬝ᵥ (fun i => τ (v i)) = τ (u ⬝ᵥ v) := by
  simp [dotProduct, Fin.sum_univ_two, map_add, map_mul]

theorem prod_form (u v : Fin 2 → L) (σ : L →+* L) (m : ℕ) :
    ((List.range (m + 1)).map fun i => (vecMulVec u v).map (⇑(σ ^ i : L →+* L))).prod =
      (∏ i ∈ Finset.range m, (σ ^ i) (v ⬝ᵥ fun j => σ (u j))) • vecMulVec u (fun j => (σ ^ m) (v j)) := by
  induction m with
  | zero => ext i j; simp [vecMulVec]
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.prod_append, ih]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [vecMulVec_map_ringHom, Matrix.smul_mul, vecMulVec_mul_vecMulVec, Finset.prod_range_succ]
    have hd : (fun j => (σ ^ m) (v j)) ⬝ᵥ (fun i => (σ ^ (m + 1)) (u i)) = (σ ^ m) (v ⬝ᵥ fun j => σ (u j)) := by
      rw [← dot_map]; congr 1
    rw [hd]
    ext i j
    simp [vecMulVec, smul_eq_mul, pow_succ, RingHom.mul_def]
    ring

theorem trace_lem (N : Matrix (Fin 2) (Fin 2) L) (hN : N.det = 0) (σ : L →+* L) (n : ℕ) (hn : 1 ≤ n)
    (hfix : ∀ i j, (σ ^ n) (N i j) = N i j) :
    (∃ i j, (N * N.map σ) i j ≠ 0) ↔ ((List.range n).map fun i => N.map (⇑(σ ^ i : L →+* L))).prod.trace ≠ 0 := by
  obtain ⟨u, v, rfl, hfx⟩ := fact2 N hN
  obtain ⟨hu, -⟩ := hfx (σ ^ n) hfix
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [prod_form]
  set lam := v ⬝ᵥ fun j => σ (u j) with hlam
  have htr : ((∏ i ∈ Finset.range m, (σ ^ i) lam) • vecMulVec u (fun j => (σ ^ m) (v j))).trace =
      ∏ i ∈ Finset.range (m + 1), (σ ^ i) lam := by
    rw [Finset.prod_range_succ, Matrix.trace_smul, smul_eq_mul]
    congr 1
    have : (σ ^ m) lam = (fun j => (σ ^ m) (v j)) ⬝ᵥ (fun j => (σ ^ m) (σ (u j))) := (dot_map _ _ _).symm
    rw [this]
    have hu' : ∀ j, (σ ^ m) (σ (u j)) = u j := fun j => by have := hu j; rwa [pow_succ, RingHom.mul_def, RingHom.comp_apply] at this
    simp only [hu']
    simp [Matrix.trace, vecMulVec, dotProduct, Fin.sum_univ_two, mul_comm]
  rw [htr, Finset.prod_ne_zero_iff]
  have hmul : vecMulVec u v * (vecMulVec u v).map σ = vecMulVec u (lam • fun j => σ (v j)) := by
    rw [vecMulVec_map_ringHom, vecMulVec_mul_vecMulVec]
  rw [hmul]
  constructor
  · rintro ⟨i, j, h⟩ k _
    rw [map_ne_zero]
    intro h0; apply h; simp [vecMulVec, h0]
  · intro h
    have hl : lam ≠ 0 := by simpa using h 0 (by simp)
    have hu0 : ∃ i, u i ≠ 0 := by
      by_contra hc; push Not at hc; apply hl; simp [hlam, dotProduct, hc]
    have hv0 : ∃ j, v j ≠ 0 := by
      by_contra hc; push Not at hc; apply hl; simp [hlam, dotProduct, hc]
    obtain ⟨i, hi⟩ := hu0; obtain ⟨j, hj⟩ := hv0
    refine ⟨i, j, ?_⟩
    simp [vecMulVec, hi, hl, hj]

end PadicSections.G.RankOneMatrixTrace
