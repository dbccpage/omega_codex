import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.TruncatedSeries.Ring
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

namespace AbsoluteGrothendieck.UniformWeights.TruncatedSeries
open Polynomial
noncomputable section
variable {K M : Type} [Field K] [AddCommGroup M] [Module K M]

def isSpannedByEigenvectors (D : Module.End K M) : Prop :=
  ∃ (m : ℕ) (e : Fin m → M) (k : Fin m → K), (∀ l, D (e l) = k l • e l) ∧
    ∀ v, ∃ t : Fin m → K, v = ∑ l, t l • e l

theorem aeval_apply_of_eigenvector₂ {D : Module.End K M} {μ : K} {x : M} (hx : D x = μ • x) (q : K[X]) :
    aeval D q x = q.eval μ • x := by
  by_cases h0 : x = 0
  · rw [h0, map_zero, smul_zero]
  · exact Module.End.aeval_apply_of_hasEigenvector
      (Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr hx, h0⟩)

def polynomialWithRoots (S : Finset K) : K[X] := ∏ s ∈ S, (X - C s)

theorem truncatedSeries_q_eval_ne {S : Finset K} {μ : K} (h : μ ∉ S) : (polynomialWithRoots S).eval μ ≠ 0 := by
  rw [polynomialWithRoots, eval_prod, Finset.prod_ne_zero_iff]
  intro s hs
  simp only [eval_sub, eval_X, eval_C, sub_ne_zero]
  rintro rfl; exact h hs

theorem exists_aeval_polynomialWithRoots_eq_zero {D : Module.End K M} (hd : isSpannedByEigenvectors D) :
    ∃ S : Finset K, ∀ T : Finset K, S ⊆ T → ∀ v, aeval D (polynomialWithRoots T) v = 0 := by
  obtain ⟨m, e, k, he, hs⟩ := hd
  classical
  refine ⟨Finset.univ.image k, fun T hT v => ?_⟩
  obtain ⟨t, rfl⟩ := hs v
  rw [map_sum]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [map_smul, aeval_apply_of_eigenvector₂ (he l), polynomialWithRoots, eval_prod,
    Finset.prod_eq_zero (hT (Finset.mem_image_of_mem k (Finset.mem_univ l))) (by simp), zero_smul, smul_zero]

theorem aeval_X_sub_C_apply₂ (D : Module.End K M) (μ : K) (x : M) : aeval D (X - C μ) x = D x - μ • x := by
  simp [Module.algebraMap_end_apply]

theorem sub_smul_eq_zero_of_sq_of_isSpannedByEigenvectors {D : Module.End K M} (hd : isSpannedByEigenvectors D) (μ : K) (g : M)
    (h : D (D g - μ • g) - μ • (D g - μ • g) = 0) : D g - μ • g = 0 := by
  classical
  obtain ⟨S, hS⟩ := exists_aeval_polynomialWithRoots_eq_zero hd
  have hq := hS (insert μ S) (Finset.subset_insert _ _) g
  rw [polynomialWithRoots, ← Finset.mul_prod_erase _ _ (Finset.mem_insert_self μ S), mul_comm, map_mul,
    Module.End.mul_apply, aeval_X_sub_C_apply₂, ← polynomialWithRoots, aeval_apply_of_eigenvector₂ (sub_eq_zero.mp h)] at hq
  exact (smul_eq_zero.mp hq).resolve_left (truncatedSeries_q_eval_ne (Finset.notMem_erase μ _))

def endSubScalar (D : Module.End K M) (μ : K) : Module.End K M := D - μ • 1
theorem endSubScalar_apply (D : Module.End K M) (μ : K) (x : M) : endSubScalar D μ x = D x - μ • x := rfl

theorem endSubScalar_eq_zero_of_pow_eq_zero {D : Module.End K M} (hd : isSpannedByEigenvectors D) (μ : K) :
    ∀ (j : ℕ) (g : M), (endSubScalar D μ ^ (j + 1)) g = 0 → endSubScalar D μ g = 0 := by
  intro j
  induction j with
  | zero => intro g h; simpa using h
  | succ j ih =>
    intro g h
    apply ih
    have h2 : endSubScalar D μ (endSubScalar D μ ((endSubScalar D μ ^ j) g)) = 0 := by
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply] at h; exact h
    rw [pow_succ', Module.End.mul_apply]
    simp only [endSubScalar_apply] at h2 ⊢
    exact sub_smul_eq_zero_of_sq_of_isSpannedByEigenvectors hd μ _ h2

theorem jordan_eigenvector_add_nilpotent_of_commute {D N : Module.End K M} (hd : isSpannedByEigenvectors D) (hc : Commute D N) {j : ℕ} (hN : N ^ j = 0)
    {μ : K} {f : M} (hf : D f + N f = μ • f) : N f = 0 ∧ D f = μ • f := by
  have hA : endSubScalar D μ f = (-N) f := by
    rw [endSubScalar_apply, LinearMap.neg_apply, ← hf]; abel
  have hcomm : Commute (endSubScalar D μ) (-N) :=
    (hc.sub_left ((Commute.one_left N).smul_left μ)).neg_right
  have key : ∀ i : ℕ, (endSubScalar D μ ^ i) f = ((-N) ^ i) f := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [pow_succ', Module.End.mul_apply, ih, ← Module.End.mul_apply, (hcomm.pow_right i).eq,
        Module.End.mul_apply, hA, ← Module.End.mul_apply, ← pow_succ]
  have h0 : (endSubScalar D μ ^ (j + 1)) f = 0 := by
    rw [key, neg_pow, pow_succ N, hN, zero_mul, mul_zero, LinearMap.zero_apply]
  have h1 := endSubScalar_eq_zero_of_pow_eq_zero hd μ j f h0
  rw [endSubScalar_apply, sub_eq_zero] at h1
  refine ⟨?_, h1⟩
  have := hf; rw [h1] at this
  simpa using this

theorem nilpotent_eq_zero_of_isSpannedByEigenvectors_add {D N : Module.End K M} (hd : isSpannedByEigenvectors D) (hc : Commute D N) {j : ℕ} (hN : N ^ j = 0)
    (hdn : isSpannedByEigenvectors (D + N)) (v : M) : N v = 0 := by
  obtain ⟨m, e, k, he, hs⟩ := hdn
  obtain ⟨t, rfl⟩ := hs v
  rw [map_sum]
  exact Finset.sum_eq_zero fun l _ => by
    rw [map_smul, (jordan_eigenvector_add_nilpotent_of_commute hd hc hN (he l)).1, smul_zero]

theorem aeval_apply_mem_of_invariant₂ (D : Module.End K M) (W : Submodule K M) (hW : ∀ x ∈ W, D x ∈ W) (q : K[X]) :
    ∀ x ∈ W, aeval D q x ∈ W := by
  induction q using Polynomial.induction_on with
  | C a => intro x hx; rw [aeval_C, Module.algebraMap_end_apply]; exact W.smul_mem a hx
  | add q r hq hr => intro x hx; rw [map_add, LinearMap.add_apply]; exact W.add_mem (hq x hx) (hr x hx)
  | monomial j a ih =>
    intro x hx
    rw [pow_succ, ← mul_assoc, map_mul, Module.End.mul_apply, aeval_X]
    exact ih _ (hW x hx)

theorem apply_aeval_comm (D : Module.End K M) (q : K[X]) (x : M) : D (aeval D q x) = aeval D q (D x) := by
  have h : aeval D (X * q) = aeval D (q * X) := by rw [mul_comm]
  rw [map_mul, map_mul, aeval_X] at h
  exact congrArg (fun F : Module.End K M => F x) h

theorem exists_polynomial_projection_ker {D : Module.End K M} (hd : isSpannedByEigenvectors D) :
    ∃ P Q : K[X], (∀ x, D (aeval D P x) = 0) ∧ ∀ x, x - aeval D P x = D (aeval D Q x) := by
  classical
  obtain ⟨S, hS⟩ := exists_aeval_polynomialWithRoots_eq_zero hd
  set T := insert (0 : K) S
  set r := polynomialWithRoots (T.erase 0)
  have hc : r.eval 0 ≠ 0 := truncatedSeries_q_eval_ne (Finset.notMem_erase 0 _)
  have hT : polynomialWithRoots T = X * r := by
    rw [polynomialWithRoots, ← Finset.mul_prod_erase _ _ (Finset.mem_insert_self 0 S), C_0, sub_zero]; rfl
  refine ⟨C (r.eval 0)⁻¹ * r, ?_⟩
  have hX : X ∣ (1 - C (r.eval 0)⁻¹ * r) := by
    rw [X_dvd_iff, coeff_sub, coeff_one_zero, coeff_C_mul, coeff_zero_eq_eval_zero, inv_mul_cancel₀ hc, sub_self]
  obtain ⟨Q, hQ⟩ := hX
  refine ⟨Q, fun x => ?_, fun x => ?_⟩
  · have h1 : X * (C (r.eval 0)⁻¹ * r) = C (r.eval 0)⁻¹ * polynomialWithRoots T := by rw [hT]; ring
    have h2 := congrArg (fun F : Module.End K M => F x) (congrArg (aeval D) h1)
    simp only [map_mul, Module.End.mul_apply, aeval_X] at h2 ⊢
    rw [h2, hS T (Finset.subset_insert _ _), map_zero]
  · have h1 := congrArg (fun F : Module.End K M => F x) (congrArg (aeval D) hQ)
    simp only [map_sub, map_one, map_mul, LinearMap.sub_apply, Module.End.one_apply, Module.End.mul_apply,
      aeval_X] at h1
    simpa only [map_mul, Module.End.mul_apply] using h1

end
end AbsoluteGrothendieck.UniformWeights.TruncatedSeries
