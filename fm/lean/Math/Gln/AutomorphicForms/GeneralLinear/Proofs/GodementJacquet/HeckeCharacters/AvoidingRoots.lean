import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.InducedSystems

open scoped BigOperators
open Polynomial

noncomputable section
namespace GeneralLinearForms.GodementJacquet.MixedEmbeddingComponents

theorem avoid {J : Type} [Fintype J] (p : J → ℝ[X]) (hp : ∀ j, p j ≠ 0) : ∃ N : ℕ, ∀ j, (p j).eval (N : ℝ) ≠ 0 := by
  have h0 : ∏ j, p j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hp j
  by_contra hc
  push Not at hc
  refine h0 (Polynomial.eq_zero_of_infinite_isRoot _ ?_)
  refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℝ))).mono ?_
  rintro _ ⟨N, rfl⟩
  obtain ⟨j, hj⟩ := hc N
  show (∏ j, p j).eval (N : ℝ) = 0
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ j) hj

def pl {r : ℕ} (a0 : ℝ) (a : Fin r → ℝ) : ℝ[X] := C a0 + ∑ i : Fin r, C (a i) * X ^ (i.val + 1)

theorem eval_pl_eq_add_sum {r : ℕ} (a0 : ℝ) (a : Fin r → ℝ) (x : ℝ) : (pl a0 a).eval x = a0 + ∑ i : Fin r, a i * x ^ (i.val + 1) := by
  simp [pl, Polynomial.eval_finsetSum]

theorem polynomial_ne_zero_of_coeff_ne_zero {r : ℕ} (a0 : ℝ) (a : Fin r → ℝ) (i : Fin r) (hi : a i ≠ 0) : pl a0 a ≠ 0 := by
  intro h
  have h1 : (pl a0 a).coeff (i.val + 1) = a i := by
    simp only [pl, coeff_add, coeff_C_succ, zero_add, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb
      rw [if_neg (fun e => hb (Fin.ext (Nat.succ_injective e).symm)), mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [h, coeff_zero] at h1
  exact hi h1.symm

theorem pick {ι : Type} [Fintype ι] {r : ℕ} (B : Module.Basis (Fin r) ℝ (ι → ℝ)) (θ : Fin r → ℝ) {J : Type} [Fintype J]
    (l : J → (ι → ℝ) →ₗ[ℝ] ℝ) (hl : ∀ j, l j ≠ 0) :
    ∃ s : ι → ℝ, (∀ j, l j s ≠ 0) ∧ ∀ i, ∃ n : ℤ, ∑ w, s w * B i w = θ i + 2 * Real.pi * n := by
  classical
  let Φ : (ι → ℝ) →ₗ[ℝ] (Fin r → ℝ) :=
    { toFun := fun s j => ∑ i, s i * B j i
      map_add' := fun s t => by ext j; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c s => by ext j; simp [mul_assoc, Finset.mul_sum] }
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro s hs
    have h0 : ∀ j, ∑ i, s i * B j i = 0 := fun j => congrFun hs j
    have key : ∑ i, s i * s i = ∑ j, B.repr s j * ∑ i, s i * B j i := by
      conv_lhs => enter [2, i, 2]; rw [← B.sum_repr s]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    have hss : ∑ i, s i * s i = 0 := by rw [key]; simp [h0]
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg (s i))).1 hss
    funext i; exact mul_self_eq_zero.1 (h3 i (Finset.mem_univ i))
  have hsurj : Function.Surjective Φ := by
    have hd : Module.finrank ℝ (ι → ℝ) = Module.finrank ℝ (Fin r → ℝ) := by
      rw [Module.finrank_eq_card_basis B, Module.finrank_fin_fun, Fintype.card_fin]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).1 hinj
  obtain ⟨s0, hs0⟩ := hsurj θ
  choose lam hlam using fun i : Fin r => hsurj (Pi.single i (2 * Real.pi))
  have hpi : (2 * Real.pi) ≠ 0 := by have := Real.pi_pos; positivity
  have hspan : ∀ s, s = ∑ i, (Φ s i / (2 * Real.pi)) • lam i := by
    intro s
    apply hinj
    rw [map_sum]
    funext i'
    simp only [map_smul, hlam, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    rw [Finset.sum_eq_single i']
    · rw [if_pos rfl]; field_simp
    · intro b _ hb; rw [if_neg (Ne.symm hb), mul_zero]
    · intro h; exact absurd (Finset.mem_univ i') h
  have hex : ∀ j, ∃ i, l j (lam i) ≠ 0 := by
    intro j
    by_contra hc
    push Not at hc
    refine hl j (LinearMap.ext fun s => ?_)
    rw [hspan s, map_sum]
    simp [hc]
  obtain ⟨N, hN⟩ := avoid (fun j => pl (l j s0) fun i => l j (lam i)) fun j => by
    obtain ⟨i, hi⟩ := hex j
    exact polynomial_ne_zero_of_coeff_ne_zero _ _ i hi
  refine ⟨s0 + ∑ i, ((N : ℝ) ^ (i.val + 1)) • lam i, fun j => ?_, fun i => ⟨(N : ℤ) ^ (i.val + 1), ?_⟩⟩
  · have := hN j
    rw [eval_pl_eq_add_sum] at this
    rw [map_add, map_sum]
    simp only [map_smul, smul_eq_mul]
    simpa only [mul_comm] using this
  · have e : Φ (s0 + ∑ i, ((N : ℝ) ^ (i.val + 1)) • lam i) i = θ i + 2 * Real.pi * ((N : ℤ) ^ (i.val + 1) : ℤ) := by
      rw [map_add, map_sum, hs0]
      simp only [map_smul, hlam, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      rw [Finset.sum_eq_single i]
      · rw [if_pos rfl]; push_cast; ring
      · intro b _ hb; rw [if_neg (Ne.symm hb), mul_zero]
      · intro h; exact absurd (Finset.mem_univ i) h
    exact e

end GeneralLinearForms.GodementJacquet.MixedEmbeddingComponents
