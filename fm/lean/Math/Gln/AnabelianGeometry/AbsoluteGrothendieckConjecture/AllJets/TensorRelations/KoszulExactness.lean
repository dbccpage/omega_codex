import Mathlib

namespace AbsoluteGrothendieck.DepthThreeToAllJets.TensorRelations
open MvPolynomial
noncomputable section
variable {K ι : Type} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]

structure dualDerivationFrame (x : ι → MvPolynomial ι K) (D : ι → Derivation K (MvPolynomial ι K) (MvPolynomial ι K)) : Prop where
  dx : ∀ t r : ι, D t (x r) = if r = t then 1 else 0
  eu : ∀ (f : MvPolynomial ι K) (n : ℕ), f.IsHomogeneous n → ∑ t, x t * D t f = (n : MvPolynomial ι K) * f
  hom : ∀ (t : ι) (f : MvPolynomial ι K) (n : ℕ), f.IsHomogeneous n → (D t f).IsHomogeneous (n - 1)

theorem exists_eq_C_of_isHomogeneous_zero (f : MvPolynomial ι K) (h : f.IsHomogeneous 0) : ∃ a : K, f = C a :=
  ⟨_, (totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_zero_iff_isHomogeneous ι).2 h))⟩

theorem derivation_eq_zero_of_isHomogeneous_zero (E : Derivation K (MvPolynomial ι K) (MvPolynomial ι K)) (f : MvPolynomial ι K)
    (h : f.IsHomogeneous 0) : E f = 0 := by
  obtain ⟨a, rfl⟩ := exists_eq_C_of_isHomogeneous_zero f h
  exact E.map_algebraMap a

theorem exists_C_mul_natCast_eq_one (a : ℕ) (ha : a ≠ 0) : ∃ c : K, (C c : MvPolynomial ι K) * (a : MvPolynomial ι K) = 1 :=
  ⟨(a : K)⁻¹, by rw [← map_natCast (C : K →+* MvPolynomial ι K), ← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 ha), map_one]⟩

variable {x : ι → MvPolynomial ι K} {D : ι → Derivation K (MvPolynomial ι K) (MvPolynomial ι K)}

theorem dualDerivationFrame_divergence_mul (F : dualDerivationFrame x D) (r : ι) (f : ι → MvPolynomial ι K) :
    ∑ t, D t (x r * f t) = f r + x r * ∑ t, D t (f t) := by
  simp only [Derivation.leibniz, smul_eq_mul, F.dx, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, ← Finset.mul_sum]
  ring

theorem dualDerivationFrame_euler_divergence (F : dualDerivationFrame x D) (f : MvPolynomial ι K) (n : ℕ) (h : f.IsHomogeneous n) :
    ∑ t, D t (x t * f) = ((Fintype.card ι + n : ℕ) : MvPolynomial ι K) * f := by
  simp only [Derivation.leibniz, smul_eq_mul, F.dx, Finset.sum_add_distrib, if_true, mul_one, F.eu f n h,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  push_cast
  ring

theorem isHomogeneous_C_mul_divergence (F : dualDerivationFrame x D) (c : K) (f : ι → MvPolynomial ι K) (n : ℕ) (h : ∀ t, (f t).IsHomogeneous n) :
    (C c * ∑ t, D t (f t)).IsHomogeneous (n - 1) ∧ (n = 0 → C c * ∑ t, D t (f t) = 0) := by
  refine ⟨(IsHomogeneous.sum _ _ _ fun t _ => F.hom t _ n (h t)).C_mul c, ?_⟩
  rintro rfl
  rw [Finset.sum_eq_zero fun t _ => derivation_eq_zero_of_isHomogeneous_zero _ _ (h t), mul_zero]

theorem koszul_exact_degree_one_isHomogeneous (F : dualDerivationFrame x D) (hc : 4 ≤ Fintype.card ι) (n : ℕ) (a : ι → MvPolynomial ι K)
    (h : ∀ r, (a r).IsHomogeneous n) (hr : ∀ r s, x s * a r = x r * a s) :
    ∃ γ : MvPolynomial ι K, γ.IsHomogeneous (n - 1) ∧ ∀ r, a r = x r * γ := by
  obtain ⟨b, hb⟩ : ∃ b, Fintype.card ι + n = b + 1 := ⟨Fintype.card ι + n - 1, by omega⟩
  obtain ⟨c, hcb⟩ := exists_C_mul_natCast_eq_one (K := K) (ι := ι) b (by omega)
  refine ⟨C c * ∑ t, D t (a t), (isHomogeneous_C_mul_divergence F c a n h).1, fun r => ?_⟩
  have h1 := dualDerivationFrame_euler_divergence F (a r) n (h r)
  simp only [hr r] at h1
  rw [dualDerivationFrame_divergence_mul F, hb] at h1
  push_cast at h1
  linear_combination (-C c) * h1 - a r * hcb

theorem koszul_exact_degree_two_isHomogeneous {A : Type} (F : dualDerivationFrame x D) (hc : 4 ≤ Fintype.card ι) (n : ℕ) (μ : A → ι → ι → MvPolynomial ι K)
    (h : ∀ a r s, (μ a r s).IsHomogeneous n) (ha : ∀ a r s, μ a s r = - μ a r s)
    (hr : ∀ a r s t, x t * μ a r s + x r * μ a s t + x s * μ a t r = 0) :
    ∃ v : A → ι → MvPolynomial ι K, (∀ a r, (v a r).IsHomogeneous (n - 1) ∧ (n = 0 → v a r = 0)) ∧
      (∀ a b, (∀ r s, μ b r s = - μ a r s) → ∀ r, v b r = - v a r) ∧
      ∀ a r s, μ a r s = x s * v a r - x r * v a s := by
  obtain ⟨b, hb⟩ : ∃ b, Fintype.card ι + n = b + 2 := ⟨Fintype.card ι + n - 2, by omega⟩
  obtain ⟨c, hcb⟩ := exists_C_mul_natCast_eq_one (K := K) (ι := ι) b (by omega)
  refine ⟨fun a r => C c * ∑ t, D t (μ a r t), fun a r => isHomogeneous_C_mul_divergence F c _ n (h a r), fun a a2 h2 r => ?_,
    fun a r s => ?_⟩
  · simp only [h2, map_neg, Finset.sum_neg_distrib, mul_neg]
  · have h1 : ∑ t, D t (x t * μ a r s + x r * μ a s t - x s * μ a r t) = 0 :=
      Finset.sum_eq_zero fun t _ => by
        rw [show x t * μ a r s + x r * μ a s t - x s * μ a r t = 0 by
          rw [← hr a r s t, ha a r t]; ring, map_zero]
    simp only [map_add, map_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at h1
    rw [dualDerivationFrame_euler_divergence F _ n (h a r s), dualDerivationFrame_divergence_mul F, dualDerivationFrame_divergence_mul F, hb, ha a r s] at h1
    push_cast at h1
    linear_combination (C c) * h1 - μ a r s * hcb

theorem koszul_exact_degree_three_isHomogeneous (F : dualDerivationFrame x D) (hc : 4 ≤ Fintype.card ι) (n : ℕ) (γ : ι → ι → ι → MvPolynomial ι K)
    (h : ∀ i j k, (γ i j k).IsHomogeneous n) (h12 : ∀ i j k, γ j i k = - γ i j k)
    (h23 : ∀ i j k, γ i k j = - γ i j k)
    (hr : ∀ l i j k, x l * γ i j k - x i * γ l j k + x j * γ l i k - x k * γ l i j = 0) :
    ∃ η : ι → ι → MvPolynomial ι K, (∀ i j, (η i j).IsHomogeneous (n - 1) ∧ (n = 0 → η i j = 0)) ∧
      (∀ i j, η j i = - η i j) ∧ ∀ i j k, γ i j k = x i * η j k - x j * η i k + x k * η i j := by
  obtain ⟨b, hb⟩ : ∃ b, Fintype.card ι + n = b + 3 := ⟨Fintype.card ι + n - 3, by omega⟩
  obtain ⟨c, hcb⟩ := exists_C_mul_natCast_eq_one (K := K) (ι := ι) b (by omega)
  refine ⟨fun j k => C c * ∑ t, D t (γ t j k), fun j k => isHomogeneous_C_mul_divergence F c _ n (fun t => h t j k), fun i j => ?_,
    fun i j k => ?_⟩
  · simp only [fun t => h23 t i j, map_neg, Finset.sum_neg_distrib, mul_neg]
  · have h1 : ∑ t, D t (x t * γ i j k - x i * γ t j k + x j * γ t i k - x k * γ t i j) = 0 :=
      Finset.sum_eq_zero fun t _ => by rw [hr, map_zero]
    simp only [map_add, map_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at h1
    rw [dualDerivationFrame_euler_divergence F _ n (h i j k), dualDerivationFrame_divergence_mul F, dualDerivationFrame_divergence_mul F, dualDerivationFrame_divergence_mul F, hb, h12 i j k, h12 i k j, h23 i j k] at h1
    push_cast at h1
    linear_combination (C c) * h1 - γ i j k * hcb

theorem dualDerivationFrame_X_pderiv : dualDerivationFrame (X : ι → MvPolynomial ι K) (fun t => pderiv t) :=
  ⟨fun t r => by rw [pderiv_X, Pi.single_apply], fun f n h => by rw [h.sum_X_mul_pderiv, nsmul_eq_mul],
    fun t f n h => h.pderiv⟩

theorem dualDerivationFrame_perm_rescale (π : Equiv.Perm ι) (ε : ι → K) (ρ : ι → MvPolynomial ι K) (h : ∀ r, ε r ≠ 0)
    (hρ : ∀ r, ρ r = C (ε r) * X (π r)) : dualDerivationFrame ρ (fun t => (ε t)⁻¹ • pderiv (π t)) := by
  refine ⟨fun t r => ?_, fun f n hf => ?_, fun t f n hf => ?_⟩
  · rw [hρ, Derivation.smul_apply, pderiv_C_mul, pderiv_X, Pi.single_apply, smul_eq_C_mul]
    by_cases e : r = t
    · subst e
      rw [if_pos rfl, if_pos rfl, mul_one, ← map_mul, inv_mul_cancel₀ (h r), map_one]
    · rw [if_neg e, if_neg (fun e2 => e (π.injective e2)), mul_zero, mul_zero]
  · rw [← nsmul_eq_mul, ← hf.sum_X_mul_pderiv, ← Equiv.sum_comp π fun t => X t * pderiv t f]
    refine Finset.sum_congr rfl fun t _ => ?_
    have e : (C (ε t) : MvPolynomial ι K) * C (ε t)⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ (h t), map_one]
    rw [hρ, Derivation.smul_apply, smul_eq_C_mul]
    linear_combination (X (π t) * pderiv (π t) f) * e
  · rw [Derivation.smul_apply, smul_eq_C_mul]
    exact hf.pderiv.C_mul _
end
end AbsoluteGrothendieck.DepthThreeToAllJets.TensorRelations
