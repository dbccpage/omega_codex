import Mathlib
open Polynomial
noncomputable section
namespace UniformisedCohomology
namespace UnitCoefficientRootIntegral
variable {A L : Type} [CommRing A] [Field L] [Algebra A L] (B : Subalgebra A L)
def sp (a : L) (N : ℕ) : Submodule B L := Submodule.span B ((fun i : ℕ => a ^ i) '' (Finset.range N : Set ℕ))
variable {B}
theorem pow_mem_sp_of_lt {a : L} {N i : ℕ} (h : i < N) : a ^ i ∈ sp B a N :=
  Submodule.subset_span ⟨i, by simpa using h, rfl⟩
theorem aeval_mem_sp_of_natDegree_lt {a : L} {N : ℕ} {p : B[X]} (h : p.natDegree < N) : aeval a p ∈ sp B a N := by
  rw [aeval_eq_sum_range' h]
  exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (pow_mem_sp_of_lt (by simpa using hi))
theorem fg_sp₂ (a : L) (N : ℕ) : (sp B a N).FG :=
  Submodule.fg_span ((Finset.range N).finite_toSet.image _)
theorem coeff_iter (f : B[X]) (j m : ℕ) : (divX^[j] f).coeff m = f.coeff (m + j) := by
  induction j generalizing m with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', coeff_divX, ih]
    congr 1; omega
theorem deg_iter (f : B[X]) (j : ℕ) : (divX^[j] f).natDegree = f.natDegree - j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', natDegree_divX_eq_natDegree_tsub_one, ih]; omega
theorem rec_iter (f : B[X]) (a : L) (j : ℕ) :
    aeval a (divX^[j] f) = aeval a (divX^[j + 1] f) * a + algebraMap B L (f.coeff j) := by
  conv_lhs => rw [← divX_mul_X_add (divX^[j] f)]
  rw [Function.iterate_succ_apply', coeff_iter]
  simp
theorem low {f : B[X]} {a : L} (h0 : aeval a f = 0) {N : ℕ} (j : ℕ) :
    ∀ i, j ≤ i → i < N → aeval a (divX^[j] f) * a ^ i ∈ sp B a N := by
  induction j with
  | zero => intro i _ _; simp [h0]
  | succ j ih =>
    intro i hj hN
    obtain ⟨i, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
    have e : aeval a (divX^[j + 1] f) * a ^ (i + 1) =
        aeval a (divX^[j] f) * a ^ i - f.coeff j • a ^ i := by
      rw [rec_iter f a j, Algebra.smul_def]; ring
    rw [e]
    exact Submodule.sub_mem _ (ih i (by omega) (by omega))
      (Submodule.smul_mem _ _ (pow_mem_sp_of_lt (by omega)))
theorem high {f : B[X]} {a : L} {N : ℕ} (hf : f.natDegree < N) {i j : ℕ} (hi : i ≤ j) (hN : i < N) :
    aeval a (divX^[j] f) * a ^ i ∈ sp B a N := by
  have e : aeval a (divX^[j] f) * a ^ i = aeval a (divX^[j] f * X ^ i) := by simp
  rw [e]
  refine aeval_mem_sp_of_natDegree_lt (lt_of_le_of_lt natDegree_mul_le ?_)
  have := natDegree_X_pow_le (R := B) i
  rw [deg_iter]
  omega
theorem iter_int {f : B[X]} {a : L} (h0 : aeval a f = 0) (j : ℕ) : IsIntegral B (aeval a (divX^[j] f)) := by
  have hf : f.natDegree < f.natDegree + 1 := Nat.lt_succ_self _
  refine isIntegral_of_smul_mem_submodule (sp B a (f.natDegree + 1)) ?_ (fg_sp₂ _ _) _ fun n hn => ?_
  · intro h
    have h1 : a ^ 0 ∈ sp B a (f.natDegree + 1) := pow_mem_sp_of_lt (by omega)
    rw [h, Submodule.mem_bot] at h1
    simp at h1
  · induction hn using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, hi, rfl⟩ := hx
      have hi : i < f.natDegree + 1 := by simpa using hi
      rcases le_total j i with h | h
      · exact low h0 j i h hi
      · exact high hf h hi
    | zero => simp
    | add x y _ _ hx hy => rw [smul_add]; exact Submodule.add_mem _ hx hy
    | smul b x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ _ hx
theorem core {K : Type} [CommRing K] (hcl : ∀ x : L, IsIntegral B x → x ∈ B) (φ : B →+* K) (f : B[X]) {a : L}
    (ha : a ≠ 0) (h0 : aeval a f = 0) (k : ℕ) (hk : φ (f.coeff k) ≠ 0) :
    (∃ b s : B, φ s ≠ 0 ∧ a * s = b) ∨ (∃ b s : B, φ s ≠ 0 ∧ a⁻¹ * s = b) := by
  let D : ℕ → B := fun j => ⟨_, hcl _ (iter_int h0 j)⟩
  have hD : ∀ j, (D j : L) = (D (j + 1) : L) * a + (f.coeff j : B) := fun j => rec_iter f a j
  have hD0 : D 0 = 0 := Subtype.ext h0
  by_cases h : φ (D k) = 0
  · right
    refine ⟨D (k + 1), D k - f.coeff k, ?_, ?_⟩
    · rw [map_sub, h, zero_sub]; exact neg_ne_zero.2 hk
    · have := hD k
      push_cast
      rw [this]
      field_simp
      ring
  · left
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := by
      rcases k with _ | m
      · exact absurd (by rw [hD0, map_zero]) h
      · exact ⟨m, rfl⟩
    refine ⟨D m - f.coeff m, D (m + 1), h, ?_⟩
    have := hD m
    push_cast
    rw [this]
    ring
end UnitCoefficientRootIntegral
end UniformisedCohomology
