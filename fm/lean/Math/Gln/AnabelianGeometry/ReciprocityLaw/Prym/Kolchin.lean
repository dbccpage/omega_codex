import Mathlib

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym
open Polynomial

variable {G C V : Type} [Group G] [Field C] [CharZero C] [AddCommGroup V] [Module C V]
  [FiniteDimensional C V]

theorem Kolchin.mem_jacobson {A : Subalgebra C (Module.End C V)} {x : A}
    (h : ∀ y : A, LinearMap.trace C V (y * x).1 = 0) : x ∈ (⊥ : Ideal A).jacobson := by
  refine Ideal.mem_jacobson_iff.2 fun y => ?_
  suffices IsNilpotent (y * x) from this.isUnit_add_one.exists_left_inv.imp fun z hz => by
    rwa [Ideal.mem_bot, sub_eq_zero, mul_assoc, ← mul_add_one]
  obtain ⟨q, hq, hX⟩ := (minpoly C (y * x)).exists_eq_pow_rootMultiplicity_mul_and_not_dvd
    (minpoly.ne_zero_of_finite _ _) 0
  rw [C_0, sub_zero] at hq hX
  generalize (minpoly C (y * x)).rootMultiplicity 0 = d at hq
  obtain ⟨a, b, hab⟩ : IsCoprime (X ^ (d + 1)) q :=
    (irreducible_X.coprime_iff_not_dvd.2 hX).pow_left
  have hfix : aeval (y * x) (X ^ d : C[X]) * aeval (y * x) (a * X ^ d * X) =
      aeval (y * x) (X ^ d : C[X]) := by
    rw [← map_mul, show X ^ d * (a * X ^ d * X) = X ^ d - b * minpoly C (y * x) by
      linear_combination X ^ d * hab + b * hq]
    simp
  have hidem : IsIdempotentElem (aeval (y * x) (a * X ^ d * X)) := by
    unfold IsIdempotentElem
    nth_rw 1 3 [mul_right_comm a]
    rw [map_mul, mul_assoc, hfix]
  have hzero : aeval (y * x) (a * X ^ d * X) = 0 :=
    Subtype.ext <| LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero (hidem.map A.val) <| by
      rw [map_mul (aeval _), aeval_X, ← mul_assoc]
      exact h _
  rw [hzero] at hfix
  exact ⟨d, by simpa using hfix.symm⟩

theorem trace_mul_of_unipotent (ρ : G →* Module.End C V) {N : Subgroup G} (hN : N.Normal)
    (h : ∀ k ∈ N, IsNilpotent (ρ k - 1)) {k : G} (hk : k ∈ N) (e : G) :
    LinearMap.trace C V (ρ (k * e)) = LinearMap.trace C V (ρ e) := by
  let A := Algebra.adjoin C (N.toSubmonoid.map ρ : Set (Module.End C V))
  have hA {k} (hk : k ∈ N) : ρ k - 1 ∈ A := sub_mem (Algebra.subset_adjoin ⟨k, hk, rfl⟩) (one_mem _)
  have htrace {k} (hk : k ∈ N) : LinearMap.trace C V (ρ k) = LinearMap.trace C V 1 := by
    rw [← sub_eq_zero, ← map_sub, (LinearMap.isNilpotent_trace_of_isNilpotent (h k hk)).eq_zero]
  have hradical {k} (hk : k ∈ N) : ⟨_, hA hk⟩ ∈ (⊥ : Ideal A).jacobson := by
    suffices Subalgebra.toSubmodule A ≤ (LinearMap.trace C V ∘ₗ .mulRight C (ρ k - 1)).ker from
      Kolchin.mem_jacobson fun y => this y.2
    rw [Algebra.adjoin_eq_span, Submonoid.closure_eq, Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    change LinearMap.trace C V (ρ y * (ρ k - 1)) = 0
    rw [mul_sub_one, ← map_mul, map_sub, htrace hy, htrace (N.mul_mem hy hk), sub_self]
  have hpow (n : ℕ) :
      ∃ x ∈ (⊥ : Ideal A).jacobson ^ n, (ρ (k * e) - ρ e) ^ n = x.1 * ρ (e ^ n) := by
    induction n with
    | zero => exact ⟨1, by simp [Submodule.pow_zero], by simp⟩
    | succ n ih =>
      obtain ⟨x, hx, ih⟩ := ih
      rw [Submodule.pow_succ]
      refine ⟨_, Ideal.mul_mem_mul hx (hradical (hN.conj_mem k hk (e ^ n))), ?_⟩
      simp only [pow_succ, ih, Subalgebra.coe_mul, mul_sub, sub_mul, mul_one, mul_assoc, ← map_mul,
        inv_mul_cancel_left]
  have : IsArtinianRing A := .of_finite C A
  obtain ⟨n, hn⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := A)
  obtain ⟨x, hx, hpow⟩ := hpow n
  obtain rfl : x = 0 := hn.le hx
  rw [← sub_eq_zero, ← map_sub]
  exact (LinearMap.isNilpotent_trace_of_isNilpotent ⟨n, hpow.trans (zero_mul _)⟩).eq_zero

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym
