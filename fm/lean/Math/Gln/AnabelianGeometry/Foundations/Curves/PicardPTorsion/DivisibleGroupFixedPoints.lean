import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace DivisibleGroupFixedPoints

variable {M : Type*} [AddCommGroup M]

theorem ring_id {R : Type*} [Ring R] (σ : R) (n : ℕ) :
    σ ^ n - 1 = (σ - 1) * ((n : R) + (σ - 1) *
      ∑ i ∈ Finset.range n, ∑ k ∈ Finset.range i, σ ^ k) := by
  have h1 : ∀ i, σ ^ i = 1 + (σ - 1) * ∑ k ∈ Finset.range i, σ ^ k := fun i => by
    rw [mul_geom_sum]; abel
  have h2 : ∑ i ∈ Finset.range n, σ ^ i =
      (n : R) + (σ - 1) * ∑ i ∈ Finset.range n, ∑ k ∈ Finset.range i, σ ^ k := by
    rw [Finset.mul_sum, Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_add_distrib]
    simp
  rw [← h2, mul_geom_sum]

theorem ring_comm {R : Type*} [Ring R] (σ : R) (n : ℕ) :
    Commute (σ - 1) (∑ i ∈ Finset.range n, ∑ k ∈ Finset.range i, σ ^ k) :=
  Commute.sum_right _ _ _ fun _ _ => Commute.sum_right _ _ _ fun k _ =>
    ((Commute.refl σ).sub_left (Commute.one_left σ)).pow_right k

theorem exists_B (p : ℕ) (τ : AddMonoid.End M) (hdiv : ∀ x : M, ∃ y : M, p • y = x)
    (hτ : ∀ x : M, (p ^ 2) • x = 0 → τ x = 0) :
    ∃ B : AddMonoid.End M, ∀ x, τ x = (p ^ 2) • B x := by
  have hd2 : ∀ x : M, ∃ y : M, (p ^ 2) • y = x := by
    intro x
    obtain ⟨y, rfl⟩ := hdiv x
    obtain ⟨z, rfl⟩ := hdiv y
    exact ⟨z, by rw [pow_two, mul_smul]⟩
  choose f hf using hd2
  refine ⟨{ toFun := fun x => τ (f x), map_zero' := hτ _ (hf 0), map_add' := ?_ }, ?_⟩
  · intro x y
    have h : τ (f (x + y) - f x - f y) = 0 :=
      hτ _ (by rw [smul_sub, smul_sub, hf, hf, hf]; abel)
    rw [map_sub, map_sub, sub_sub, sub_eq_zero] at h
    exact h
  · intro x
    show τ x = (p ^ 2) • τ (f x)
    rw [← map_nsmul, hf]

theorem one_add_inj (p : ℕ) (F : AddMonoid.End M) (hprim : ∀ x : M, ∃ n : ℕ, p ^ n • x = 0)
    (z : M) (hz : z + p • F z = 0) : z = 0 := by
  obtain ⟨n, hn⟩ := hprim z
  induction n generalizing z with
  | zero => simpa using hn
  | succ n ih =>
    have h1 : p • z = 0 := ih (p • z) (by rw [map_nsmul, ← smul_add, hz, smul_zero])
      (by rw [← mul_smul, ← pow_succ]; exact hn)
    have h2 : z = -(p • F z) := eq_neg_of_add_eq_zero_left hz
    rw [h2, ← map_nsmul, h1, map_zero, neg_zero]

theorem fix_pow_iff (p : ℕ) (σ : AddMonoid.End M) (hdiv : ∀ x : M, ∃ y : M, p • y = x)
    (hprim : ∀ x : M, ∃ n : ℕ, p ^ n • x = 0) (htriv : ∀ x : M, (p ^ 2) • x = 0 → σ x = x)
    (x : M) : (σ ^ p) x = x ↔ p • (σ x - x) = 0 := by
  have hτ : ∀ y, (σ - 1 : AddMonoid.End M) y = σ y - y := fun y => rfl
  obtain ⟨B, hB⟩ := exists_B p (σ - 1 : AddMonoid.End M) hdiv
    (fun y hy => by rw [hτ, htriv y hy, sub_self])
  set T : AddMonoid.End M := ∑ i ∈ Finset.range p, ∑ k ∈ Finset.range i, σ ^ k with hT
  have key : σ ^ p - 1 = (σ - 1) * ((p : AddMonoid.End M) + (σ - 1) * T) := ring_id σ p
  have hc : (σ - 1) * T = T * (σ - 1) := (ring_comm σ p).eq
  have e0 : (σ ^ p) x - x = p • (σ x - x) + p • (B * T) (p • (σ x - x)) := by
    have h := congrArg (fun f : AddMonoid.End M => f x) key
    have h3 := congrArg (fun f : AddMonoid.End M => f x) hc
    change (σ ^ p) x - x = (σ - 1) (p • x + (σ - 1) (T x)) at h
    change (σ - 1) (T x) = T ((σ - 1) x) at h3
    rw [h, map_add, map_nsmul, h3, hB (T ((σ - 1) x)), hτ x]
    change _ = _ + p • B (T (p • (σ x - x)))
    rw [map_nsmul, map_nsmul, ← mul_smul, ← pow_two]
  constructor
  · intro h
    rw [h, sub_self] at e0
    exact one_add_inj p (B * T) hprim _ e0.symm
  · intro h
    rw [h, map_zero, smul_zero, add_zero, sub_eq_zero] at e0
    exact e0

end DivisibleGroupFixedPoints
end G
end PadicSections
