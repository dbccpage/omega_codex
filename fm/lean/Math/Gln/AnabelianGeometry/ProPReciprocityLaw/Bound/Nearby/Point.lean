import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Nearby.Conjugates
import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Approximate.Liouville
import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Weight.Basic

set_option autoImplicit false

open Filter MvPolynomial

namespace MainClauses.AnabelianReciprocity.ProP.Bound.Nearby

open Approximate

variable {p n : ℕ} [Fact p.Prime] {x : Fin n → ℂ_[p]} (A : Approximation x)

abbrev freePart : A.free → ℂ_[p] := fun i => x i

theorem exists_sizeLE {σ : Type} (P : MvPolynomial σ ℤ) : ∃ s, SizeLE s P := by
  refine ⟨P.totalDegree + P.support.sup fun μ => (P.coeff μ).natAbs, by omega, fun μ => ?_⟩
  by_cases h : μ ∈ P.support
  · rw [Int.abs_eq_natAbs]
    exact_mod_cast ((Finset.le_sup (f := fun μ => (P.coeff μ).natAbs) h).trans
      (Nat.le_add_left _ _)).trans Nat.lt_two_pow_self.le
  · simp [notMem_support_iff.1 h]

theorem algebraicIndependent_freePart : AlgebraicIndependent ℚ (freePart A) := by
  have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  refine AlgebraicIndependent.extendScalars (R := ℤ) ℚ (algebraicIndependent_iff.2 fun P hP => ?_)
  by_contra h0
  obtain ⟨s, hs⟩ := exists_sizeLE P
  obtain ⟨j, hfree, hj⟩ := (A.isFree.and (A.tendsto_scale.eventually_ge_atTop s)).exists
  have := hfree P h0 (sizeLE_mono hs hj)
  rw [hP, norm_zero] at this
  exact this.not_gt inv_prime_pow_pos

theorem mul_pow_size_le (C k : ℕ) : ∀ᶠ j in A.filter, C * (A.size j + 1) ^ k ≤ A.scale j := by
  filter_upwards [A.size_pow_le (1 + 2 * k), A.tendsto_scale.eventually_ge_atTop (C * (C + 2) ^ k)]
    with j h₁ h₂
  rcases le_or_gt (A.size j + 1) (C + 2) with h | h
  · exact le_trans (by gcongr C * ?_ ^ k) h₂
  rw [pow_add, pow_one, pow_mul] at h₁
  exact le_trans (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by nlinarith) k)) h₁

theorem specialize_equation_ne_zero :
    ∀ᶠ j in A.filter, ∀ i, specialize (freePart A) (A.equation j i) ≠ 0 := by
  filter_upwards [A.le_norm_pderiv] with j h i e
  have : evalAt (freePart A) (A.point j i) (pderiv none (A.equation j i)) = 0 := by
    rw [← eval_specialize, specialize_pderiv, e, map_zero, Polynomial.eval_zero]
  exact (inv_prime_pow_pos.trans_le (h i)).ne' (norm_eq_zero.2 this)

theorem encard_conjugates_freePart_le {K : Type} [Field K] (io : K →+* ℂ_[p]) :
    ∀ᶠ j in A.filter, ∀ (X : Type) (ψ : X → ℂ_[p]) (q : MvPolynomial A.free ℤ) (D : ℕ),
      (conjugates io (A.point j) ψ).encard ≤ D →
      (conjugates io (freePart A) fun a => aeval (freePart A) q * ψ a).encard ≤
        (D * (A.size j + 1) ^ n : ℕ) := by
  filter_upwards [specialize_equation_ne_zero A, A.sizeLE_equation, A.aeval_equation]
    with j h0 hs he X ψ q D hD
  have := encard_conjugates_le_prod (io := io) (ψ := A.point j) (d := fun _ => A.size j + 1) _ h0
    (fun i => (natDegree_specialize_le (hs i)).trans (Nat.le_succ _))
    fun i => eval_specialize.trans (he i)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
  rw [mul_comm D, Nat.cast_mul]
  exact (encard_conjugates_aeval_mul_le q ψ).trans
    ((encard_conjugates_le_mul (A.point j) ψ).trans (mul_le_mul' this hD))

theorem hasWeight_leadingCoeff_mul {σ : Type} [Fintype σ] {t : σ → ℂ_[p]} {w : ℕ} {α : ℂ_[p]}
    {P : Polynomial ℂ_[p]} (h0 : P ≠ 0) (hα : P.eval α = 0) (hP : ∀ k, HasWeight t w (P.coeff k)) :
    HasWeight t (w + 1) (P.leadingCoeff * α) := by
  refine hasWeight_of_monic (Polynomial.monic_integralNormalization h0)
    (Polynomial.integralNormalization_eval₂_eq_zero (RingHom.id _) hα fun _ h => h) fun k hk => ?_
  rw [Polynomial.natDegree_integralNormalization] at hk ⊢
  rw [Polynomial.integralNormalization_coeff_ne_natDegree hk.ne]
  refine ((hP k).mul ((hP _).pow _)).mono ?_
  rw [← one_add_mul]
  exact Nat.mul_le_mul_right _ (by omega)

theorem exists_denominator : ∃ C : ℕ, ∀ᶠ j in A.filter, ∀ M : ℕ, ∃ q : MvPolynomial A.free ℤ,
    ((p : ℝ) ^ (A.scale j ^ A.exponent * (n * M)))⁻¹ ≤ ‖aeval (freePart A) q‖ ∧
    ∀ α, HasWeight (A.point j) M α →
      HasWeight (freePart A) (M * (C * (A.size j + 1))) (aeval (freePart A) q * α) := by
  refine ⟨(n + 1) * (Fintype.card A.free + 2) + 3, ?_⟩
  filter_upwards [specialize_equation_ne_zero A, A.sizeLE_equation, A.aeval_equation, A.isFree,
    A.size_pow_le 1] with j h0 hs he hfree hle M
  let P i := specialize (freePart A) (A.equation j i)
  let w := (Fintype.card A.free + 2) * A.size j
  have hP i k : HasWeight (freePart A) w ((P i).coeff k) := by
    rw [coeff_specialize, aeval_def, RingHom.eq_intCast' (algebraMap ℤ ℂ_[p])]
    exact (sizeLE_coeff (hs i) k).hasWeight (freePart A)
  have hprod (s : Finset (Fin n)) : HasWeight (freePart A) (n * w) (∏ i ∈ s, (P i).leadingCoeff) :=
    (hasWeight_prod fun i _ => hP i _).mono
      (by simpa using Nat.mul_le_mul_right w s.card_le_univ)
  obtain ⟨q, hq⟩ : ∃ q : MvPolynomial A.free ℤ, aeval (freePart A) q = ∏ i, (P i).leadingCoeff :=
    ⟨_, (map_prod (aeval (R := ℤ) (freePart A)) _ _).trans
      (Finset.prod_congr rfl fun i _ => (coeff_specialize _).symm)⟩
  use q ^ M
  rw [map_pow, hq]
  refine ⟨?_, fun α hα => (hα.subst (h := n * w + (w + 1)) ((hprod _).mono (by omega))
    fun i => ?_).mono (Nat.mul_le_mul_left _ (by simp only [w]; nlinarith))⟩
  · rw [pow_mul, pow_mul, ← inv_pow, ← inv_pow, norm_pow, norm_prod, ← Fin.prod_const n]
    gcongr with i
    exact le_norm_coeff_specialize hfree (sizeLE_mono (hs i) (by simpa using hle))
      (Polynomial.leadingCoeff_ne_zero.2 (h0 i))
  · rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_assoc]
    exact (hprod _).mul (hasWeight_leadingCoeff_mul (h0 i) (eval_specialize.trans (he i)) (hP i))

theorem eventually_eq_zero (hx : ∀ i, ‖x i‖ ≤ 1) {S : Type} [CommRing S] {y : Fin n → S} {g : S}
    (hg : (eval₂Hom (Int.castRingHom S) y).IsIntegralElem g) :
    ∀ᶠ j in A.filter, ∀ φ : S →+* ℂ_[p], φ ∘ y = A.point j →
      ‖φ g‖ ≤ ((p : ℝ) ^ A.scale j ^ (A.exponent + 1))⁻¹ → φ g = 0 := by
  obtain ⟨M, hM⟩ := exists_hasWeight hg
  obtain ⟨D, hD⟩ := exists_encard_conjugates_le (algebraMap ℚ ℂ_[p]) fun _ : Unit => hg
  obtain ⟨C, hC⟩ := exists_denominator A
  filter_upwards [hC, encard_conjugates_freePart_le A (algebraMap ℚ ℂ_[p]), A.isFree,
    mul_pow_size_le A (2 * D * M * C) (n + 1), A.tendsto_scale.eventually_gt_atTop 1]
    with j hC hconj hfree hle hs φ hφ hsmall
  obtain ⟨q, hq, hw⟩ := hC M
  by_contra h0
  have := (hw _ (hφ ▸ hM.map φ)).liouville (io := algebraMap ℚ ℂ_[p])
    (mul_ne_zero (norm_pos_iff.1 (inv_prime_pow_pos.trans_le hq)) h0)
    (algebraicIndependent_freePart A) (fun i => hx i) hfree
    (le_trans (by rw [conjugates, Set.image_image]; rfl)
      ((Set.encard_image_le (· ()) _).trans (hconj _ _ q D (hφ ▸ hD φ))))
    (le_trans (le_of_eq (by rw [Module.finrank_self]; ring)) hle)
  rw [mul_comm] at this
  exact (this.trans (norm_mul_le_of_le_one hsmall (norm_aeval_le_one (fun i => hx _) q))).not_gt
    (inv_prime_pow_lt (Nat.pow_lt_pow_succ hs))

end MainClauses.AnabelianReciprocity.ProP.Bound.Nearby
