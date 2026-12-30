import Gln.AnabelianGeometry.Foundations.Valuations.ValuationFromCharacter.IndependentTriples

namespace PadicSections.G.P3L

open Polynomial

variable {A : Type} [Field A] (k : Subfield A)

theorem gen_lt (f : A) (trans : ∀ p : k[X], p ≠ 0 → aeval f p ≠ 0) {w : A} {n m : ℕ} (hnm : n < m)
    (hn : ∃ α β : k, f ^ (n + 1) = α + β * w) (hm : ∃ α β : k, f ^ (m + 1) = α + β * w) : False := by
  obtain ⟨α, β, hn⟩ := hn
  obtain ⟨α', β', hm⟩ := hm
  by_cases hβ : β = 0
  · subst hβ
    apply trans (X ^ (n + 1) - C α) (X_pow_sub_C_ne_zero (Nat.succ_pos n) α)
    simp only [map_sub, aeval_X_pow, aeval_C, hn]
    change (α : A) + ((0 : k) : A) * w - (α : A) = 0
    simp
  · apply trans (C β * X ^ (m + 1) - C β' * X ^ (n + 1) - C (β * α' - β' * α))
    · intro hp
      have := congrArg (fun p => coeff p (m + 1)) hp
      have h2 : m ≠ n := by omega
      simp [coeff_X_pow, h2] at this
      exact hβ this
    · simp only [map_sub, map_mul, aeval_X_pow, aeval_C, hn, hm]
      change (β : A) * (α' + β' * w) - β' * (α + β * w) - ((β * α' - β' * α : k) : A) = 0
      push_cast
      ring

theorem subsingleton_setOf_pow_eq_affine (f : A) (trans : ∀ p : k[X], p ≠ 0 → aeval f p ≠ 0) (w : A) :
    Set.Subsingleton {n : ℕ | ∃ α β : k, f ^ (n + 1) = α + β * w} := by
  intro n hn m hm
  rcases lt_trichotomy n m with h | h | h
  · exact (gen_lt k f trans h hn hm).elim
  · exact h
  · exact (gen_lt k f trans h hm hn).elim

theorem subsingleton_setOf_shift_eq_affine (f : A) {K0 : Type} [Field K0] (j : K0 →+* k) (w v : A) (c : k) (hc : c ≠ 0) (n : ℕ)
    (hn : ¬ ∃ α β : k, f ^ (n + 1) = α + β * w) :
    Set.Subsingleton {lam : K0 | ∃ α β : k, v + (c : A) * (j lam : A) * f ^ (n + 1) = α + β * w} := by
  intro l1 h1 l2 h2
  by_contra hne
  obtain ⟨α, β, h1⟩ := h1
  obtain ⟨α', β', h2⟩ := h2
  apply hn
  have hk : c * (j l1 - j l2) ≠ 0 := by
    refine mul_ne_zero hc (sub_ne_zero.mpr ?_)
    exact fun e => hne (j.injective e)
  have hk' : ((c * (j l1 - j l2) : k) : A) ≠ 0 := by exact_mod_cast hk
  refine ⟨(α - α') / (c * (j l1 - j l2)), (β - β') / (c * (j l1 - j l2)), ?_⟩
  have key : ((c : A) * ((j l1 : A) - j l2)) * f ^ (n + 1) = (α - α') + (β - β') * w := by
    linear_combination h1 - h2
  push_cast at hk' ⊢
  rw [div_mul_eq_mul_div, ← add_div, eq_div_iff hk']
  linear_combination key

theorem gen (f : A) (trans : ∀ p : k[X], p ≠ 0 → aeval f p ≠ 0) {K0 : Type} [Field K0] [Infinite K0]
    (j : K0 →+* k) (L : List (A × A × k)) (hL : ∀ x ∈ L, x.2.2 ≠ 0) :
    ∃ (lam : K0) (n : ℕ), ∀ x ∈ L,
      ¬ ∃ α β : k, x.2.1 + (x.2.2 : A) * (j lam : A) * f ^ (n + 1) = α + β * x.1 := by
  have hS : (⋃ x ∈ {x | x ∈ L}, {n : ℕ | ∃ α β : k, f ^ (n + 1) = α + β * x.1}).Finite :=
    Set.Finite.biUnion L.finite_toSet (fun x _ => (subsingleton_setOf_pow_eq_affine k f trans x.1).finite)
  obtain ⟨n, hn⟩ := hS.exists_notMem
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop, not_exists, not_and] at hn
  have hT : (⋃ x ∈ {x | x ∈ L}, {lam : K0 | ∃ α β : k,
      x.2.1 + (x.2.2 : A) * (j lam : A) * f ^ (n + 1) = α + β * x.1}).Finite :=
    Set.Finite.biUnion L.finite_toSet (fun x hx => (subsingleton_setOf_shift_eq_affine k f j x.1 x.2.1 x.2.2 (hL x hx) n
      (fun ⟨α, β, e⟩ => hn x hx α β e)).finite)
  obtain ⟨lam, hlam⟩ := hT.exists_notMem
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop, not_exists, not_and] at hlam
  exact ⟨lam, n, fun x hx ⟨α, β, e⟩ => hlam x hx α β e⟩

end PadicSections.G.P3L
