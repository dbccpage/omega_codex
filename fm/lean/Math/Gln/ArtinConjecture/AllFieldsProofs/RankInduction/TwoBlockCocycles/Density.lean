import Mathlib
import Gln.ForMathlib.Compatibility.Lemmas
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.UpperLowerBlockAlgebra
open MvPolynomial Finset Matrix

variable {k ι : Type} [Field k] [Fintype ι] [DecidableEq ι]

theorem coeff_zero_of_eval_pow (χ : ι → k)
    (hχ : ∀ α : ι →₀ ℕ, ∏ i, χ i ^ α i = 1 → α = 0)
    (F : MvPolynomial ι k) (m0 : ℕ) (hF : ∀ m, m0 ≤ m → eval (fun i => χ i ^ m) F = 0) :
    coeff 0 F = 0 := by
  classical
  let μ : (ι →₀ ℕ) → k := fun α => ∏ i, χ i ^ α i
  let hom : (ι →₀ ℕ) → (Multiplicative ℕ →* k) := fun α => powersHom k (μ α)
  have hev : ∀ m, eval (fun i => χ i ^ m) F = ∑ α ∈ F.support, coeff α F * μ α ^ m := by
    intro m
    rw [CompatibilityTheory.MvPolynomial.eval_eq']
    refine sum_congr rfl fun α _ => ?_
    simp only [μ, ← prod_pow, ← pow_mul]
    congr 1
    exact prod_congr rfl fun i _ => by rw [mul_comm]
  let g : (Multiplicative ℕ →* k) → k := fun f => ∑ α ∈ F.support with hom α = f, coeff α F * μ α ^ m0
  have hsum : ∑ f ∈ F.support.image hom, g f • (f : Multiplicative ℕ → k) = 0 := by
    funext m
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, g, Finset.sum_mul]
    have e1 : ∀ f ∈ F.support.image hom, ∑ α ∈ F.support with hom α = f, coeff α F * μ α ^ m0 * f m
        = ∑ α ∈ F.support with hom α = f, coeff α F * μ α ^ m0 * hom α m :=
      fun f _ => Finset.sum_congr rfl fun α hα => by rw [(mem_filter.1 hα).2]
    rw [Finset.sum_congr rfl e1, Finset.sum_fiberwise_of_maps_to (fun α hα => mem_image_of_mem hom hα)]
    have := hF (m0 + Multiplicative.toAdd m) (by omega)
    rw [hev] at this
    rw [← this]
    refine sum_congr rfl fun α _ => ?_
    simp only [hom, powersHom_apply, pow_add]
    try ring
  have h1 := (linearIndependent_iff'.1 (linearIndependent_monoidHom (Multiplicative ℕ) k)) _ g hsum
  by_cases h0 : (0 : ι →₀ ℕ) ∈ F.support
  · have hg := h1 (hom 0) (mem_image_of_mem hom h0)
    have exists_place_above₆ : (F.support.filter fun α => hom α = hom 0) = {0} := by
      ext α
      simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨-, h⟩
        apply hχ
        have := congrArg (fun f : Multiplicative ℕ →* k => f (Multiplicative.ofAdd 1)) h
        simpa [hom, μ] using this
      · rintro rfl; exact ⟨h0, rfl⟩
    simp only [g, exists_place_above₆, sum_singleton] at hg
    simpa [μ] using hg
  · simpa using h0

theorem density (χ : ι → k) (hχ : ∀ α : ι →₀ ℕ, ∏ i, χ i ^ α i = 1 → α = 0)
    (A B : Matrix ι ι k) (hA : IsUnit A.det) (r t Yp Yq : ι → k) (y0 : k) (m0 : ℕ)
    (h : ∀ m, m0 ≤ m → ∃ p q : ι → k,
      (A - diagonal (fun i => χ i ^ m)) *ᵥ p = r ∧
      (1 - diagonal (fun i => χ i ^ m) * B) *ᵥ q = diagonal (fun i => χ i ^ m) *ᵥ t ∧
      y0 + Yp ⬝ᵥ p + Yq ⬝ᵥ q = 0) :
    y0 + Yp ⬝ᵥ (A⁻¹ *ᵥ r) = 0 := by
  classical
  let Sv : Matrix ι ι (MvPolynomial ι k) := diagonal X
  let Mp := A.map C - Sv
  let Mq := 1 - Sv * B.map C
  let F : MvPolynomial ι k := Mp.det * Mq.det * C y0
    + Mq.det * ((fun i => C (Yp i)) ⬝ᵥ (Mp.adjugate *ᵥ fun i => C (r i)))
    + Mp.det * ((fun i => C (Yq i)) ⬝ᵥ (Mq.adjugate *ᵥ (Sv *ᵥ fun i => C (t i))))
  have hcomp : ∀ (s : ι → k) (M : Matrix ι ι (MvPolynomial ι k)) (v : ι → MvPolynomial ι k),
      (eval s) ∘ (M *ᵥ v) = M.map (eval s) *ᵥ ((eval s) ∘ v) := fun s M v => funext fun i => RingHom.map_mulVec _ _ _ _
  have hev : ∀ s : ι → k, eval s F = (A - diagonal s).det * (1 - diagonal s * B).det * y0
      + (1 - diagonal s * B).det * (Yp ⬝ᵥ ((A - diagonal s).adjugate *ᵥ r))
      + (A - diagonal s).det * (Yq ⬝ᵥ ((1 - diagonal s * B).adjugate *ᵥ (diagonal s *ᵥ t))) := by
    intro s
    have hp : (eval s).mapMatrix Mp = A - diagonal s := by
      ext i j; by_cases hij : i = j <;> simp [Mp, Sv, hij]
    have hS : (eval s).mapMatrix Sv = diagonal s := by
      ext i j; by_cases hij : i = j <;> simp [Sv, hij]
    have hq : (eval s).mapMatrix Mq = 1 - diagonal s * B := by
      simp only [Mq, map_sub, map_one, map_mul, hS]
      congr 2
      ext i j; simp
    have hdp : eval s Mp.det = (A - diagonal s).det := by rw [RingHom.map_det, hp]
    have hdq : eval s Mq.det = (1 - diagonal s * B).det := by rw [RingHom.map_det, hq]
    have hC : ∀ w : ι → k, (eval s) ∘ (fun i => C (w i)) = w := fun w => funext fun i => by simp
    have h1 : eval s ((fun i => C (Yp i)) ⬝ᵥ (Mp.adjugate *ᵥ fun i => C (r i)))
        = Yp ⬝ᵥ ((A - diagonal s).adjugate *ᵥ r) := by
      rw [RingHom.map_dotProduct, hC, hcomp, hC, ← RingHom.mapMatrix_apply, RingHom.map_adjugate, hp]
    have h2 : eval s ((fun i => C (Yq i)) ⬝ᵥ (Mq.adjugate *ᵥ (Sv *ᵥ fun i => C (t i))))
        = Yq ⬝ᵥ ((1 - diagonal s * B).adjugate *ᵥ (diagonal s *ᵥ t)) := by
      rw [RingHom.map_dotProduct, hC, hcomp, hcomp, hC, ← RingHom.mapMatrix_apply, RingHom.map_adjugate, hq,
        ← RingHom.mapMatrix_apply, hS]
    simp only [F, map_add, map_mul, hdp, hdq, eval_C, h1, h2]
  have hz : coeff 0 F = 0 := by
    refine coeff_zero_of_eval_pow χ hχ F m0 fun m hm => ?_
    obtain ⟨p, q, hp, hq, h0⟩ := h m hm
    rw [hev, ← hp, ← hq, mulVec_mulVec, mulVec_mulVec, adjugate_mul, adjugate_mul,
      smul_mulVec, smul_mulVec, one_mulVec, one_mulVec, dotProduct_smul, dotProduct_smul, smul_eq_mul,
      smul_eq_mul]
    linear_combination (A - diagonal fun i => χ i ^ m).det * (1 - diagonal (fun i => χ i ^ m) * B).det * h0
  rw [← CompatibilityTheory.MvPolynomial.constantCoeff_eq, ← eval_zero, hev] at hz
  have h00 : diagonal (0 : ι → k) = 0 := by ext i j; simp [diagonal_apply]
  simp only [h00, sub_zero, zero_mul, det_one, one_mul, adjugate_one, zero_mulVec, mulVec_zero,
    dotProduct_zero, mul_zero, add_zero] at hz
  have hadj : A.adjugate *ᵥ r = A.det • (A⁻¹ *ᵥ r) := by
    rw [Matrix.inv_def, smul_mulVec, smul_smul, Ring.mul_inverse_cancel _ hA, one_smul]
  rw [hadj, dotProduct_smul, smul_eq_mul] at hz
  have : A.det * (y0 + Yp ⬝ᵥ (A⁻¹ *ᵥ r)) = 0 := by linear_combination hz
  exact (mul_eq_zero.1 this).resolve_left hA.ne_zero

end ArtinAllFieldsProofs.UpperLowerBlockAlgebra
