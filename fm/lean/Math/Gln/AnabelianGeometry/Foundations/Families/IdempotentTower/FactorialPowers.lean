import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.FiniteMonoidFamilies

noncomputable section

namespace PadicSections
namespace G
namespace RestrictPowFactorial

open TruncatedWittModel

theorem fin_pow_fact {M : Type} [Monoid M] [Finite M] (s : M) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      s ^ (Nat.factorial N) * s ^ (Nat.factorial N) = s ^ (Nat.factorial N) := by
  obtain ⟨a, b, hab, he⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => s ^ n)
  have key : ∀ a b : ℕ, a < b → s ^ a = s ^ b →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        s ^ (Nat.factorial N) * s ^ (Nat.factorial N) = s ^ (Nat.factorial N) := by
    intro a b hlt he
    set n := b - a with hn
    have hstep : ∀ j : ℕ, s ^ (a + j + n) = s ^ (a + j) := by
      intro j
      have : a + j + n = j + b := by omega
      rw [this, pow_add, ← he, ← pow_add, Nat.add_comm]
    have hk : ∀ j k : ℕ, s ^ (a + j + k * n) = s ^ (a + j) := by
      intro j k
      induction k with
      | zero => simp
      | succ k ih =>
        have : a + j + (k + 1) * n = a + (j + k * n) + n := by ring
        rw [this, hstep, ← Nat.add_assoc, ih]
    refine ⟨a + n, fun N hN => ?_⟩
    have hpos : 0 < n := by omega
    have hdvd : n ∣ Nat.factorial N := Nat.dvd_factorial hpos (by omega)
    obtain ⟨k, hkN⟩ := hdvd
    have hge : a ≤ Nat.factorial N := le_trans (by omega) (Nat.self_le_factorial N)
    have h1 : Nat.factorial N + Nat.factorial N = a + (Nat.factorial N - a) + k * n := by
      rw [Nat.mul_comm k n, ← hkN]; omega
    rw [← pow_add, h1, hk]
    congr 1
    omega
  rcases lt_or_gt_of_ne hab with h | h
  · exact key a b h he
  · exact key b a h he.symm

theorem restrict_pow_coe {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (f : Module.End R M) (L : Submodule R M) (h : ∀ x ∈ L, f x ∈ L) (m : ℕ) (z : L) :
    (((f.restrict h) ^ m) z : M) = (f ^ m) (z : M) := by
  induction m generalizing z with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih]
    rfl

end RestrictPowFactorial
end G
end PadicSections

namespace PadicSections
namespace G
namespace RestrictPowFactorial

open TruncatedWittModel

theorem idempotent_factorial_powers : PadicSections.G.IdempotentCornerMaps.S0s := by
  intro W _ p Sg Md hAx hfin u _hu κ hst
  have : Finite (PowerQuotientRing W p κ) := by
    rcases Nat.eq_zero_or_pos κ with h0 | hpos
    · subst h0
      have : Subsingleton (PowerQuotientRing W p 0) := by
        rw [Ideal.Quotient.subsingleton_iff, pow_zero, Ideal.span_singleton_one]
      exact Finite.of_subsingleton
    · exact hfin κ hpos
  have : Module.Finite (PowerQuotientRing W p κ) (Md.L κ) := (hAx.1 κ).2.1
  have : Finite (Md.L κ) := Module.finite_of_finite (PowerQuotientRing W p κ)
  have : Finite (Module.End (PowerQuotientRing W p κ) (Md.L κ)) :=
    Finite.of_injective (fun f : Module.End (PowerQuotientRing W p κ) (Md.L κ) => (f : Md.L κ → Md.L κ))
      DFunLike.coe_injective
  set S := (Md.ModelWordOperator κ u).restrict hst with hS
  obtain ⟨N₀, hN⟩ := fin_pow_fact S
  refine ⟨N₀, fun N hN' => ⟨hN N hN', ?_⟩⟩
  have hid : IsIdempotentElem (S ^ Nat.factorial N) := hN N hN'
  apply le_antisymm
  · intro x hx
    obtain ⟨y, ⟨z, rfl⟩, rfl⟩ := Submodule.mem_map.mp hx
    unfold StabOn
    rw [Submodule.mem_iInf]
    intro m
    have hfp : 1 ≤ Nat.factorial N := Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero N)
    have e1 : S ^ Nat.factorial N = S ^ (m + (Nat.factorial N * (m + 1) - m)) := by
      rw [← hid.pow_succ_eq m, ← pow_mul]
      congr 1
      have : m ≤ Nat.factorial N * (m + 1) := by nlinarith
      omega
    refine Submodule.mem_map.mpr ⟨((S ^ (Nat.factorial N * (m + 1) - m)) z : Md.L κ),
      ((S ^ (Nat.factorial N * (m + 1) - m)) z).2, ?_⟩
    rw [Submodule.subtype_apply, e1, pow_add, Module.End.mul_apply, hS]
    simp only [restrict_pow_coe]
  · intro x hx
    unfold StabOn at hx
    have := (Submodule.mem_iInf _).mp hx (Nat.factorial N)
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp this
    refine Submodule.mem_map.mpr ⟨(S ^ Nat.factorial N) ⟨y, hy⟩,
      LinearMap.mem_range_self _ _, ?_⟩
    rw [Submodule.subtype_apply, hS, restrict_pow_coe]

end RestrictPowFactorial
end G
end PadicSections
