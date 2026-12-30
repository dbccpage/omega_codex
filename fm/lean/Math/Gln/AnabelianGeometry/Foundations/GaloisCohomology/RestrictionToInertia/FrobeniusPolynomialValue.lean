import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.RestrictionToInertia.FiniteLevelConjugation

noncomputable section

namespace PadicSections
namespace G
namespace LFunctionModPrime

open Polynomial KummerReductionSourceData HE

section PfA

variable {p : ℕ} [Fact p.Prime] {kk K Om : Type} [Field kk] [Field K] [Field Om] [Algebra K Om]

theorem pow_apply_eq_pow_pow_of_mem_kO {Q : ℕ} {ga : Om ≃ₐ[K] Om} (hga : ∀ x ∈ kO Om p, ga x = x ^ Q) (M : ℕ) :
    ∀ x ∈ kO Om p, (ga ^ M) x = x ^ (Q ^ M) := by
  induction M with
  | zero => intro x _; simp
  | succ M ih =>
    intro x hx
    rw [pow_succ, AlgEquiv.mul_apply, hga x hx, map_pow, ih x hx, ← pow_mul, pow_succ]

theorem pow_pow_eq_self_of_pow_eq_self₆ {Q : ℕ} {c : Om} (hc : c ^ Q = c) (M : ℕ) : c ^ (Q ^ M) = c := by
  induction M with
  | zero => simp
  | succ M ih => rw [pow_succ, pow_mul, ih, hc]

theorem fixesRootAndConstants_mul {y : Om} {a b : Om ≃ₐ[K] Om} (ha : FixesRootAndConstants p y a) (hb : FixesRootAndConstants p y b) :
    FixesRootAndConstants p y (a * b) :=
  ⟨by show a (b y) = y; rw [hb.1, ha.1], fun x hx => by
    show a (b x) = x; rw [hb.2 x hx, ha.2 x hx]⟩

theorem exists_fixesRootAndConstants_mul_pow_pow_eq {Q : ℕ} (hQ : ∃ m, 1 ≤ m ∧ Q = p ^ m) {y : Om} {b : K} (hy0 : y ≠ 0)
    (hy : y ^ (Q - 1) = algebraMap K Om b) (ga h1 : Om ≃ₐ[K] Om) (hh1 : FixesRootAndConstants p y h1) (N₁ : ℕ) :
    ∀ t : ℕ, ∃ ht : Om ≃ₐ[K] Om, FixesRootAndConstants p y ht ∧ (h1 * ga ^ N₁) ^ t = ht * ga ^ (N₁ * t) := by
  intro t
  induction t with
  | zero => exact ⟨1, ⟨rfl, fun _ _ => rfl⟩, by simp⟩
  | succ t ih =>
    obtain ⟨ht, hht, he⟩ := ih
    refine ⟨ht * (ga ^ (N₁ * t) * h1 * (ga ^ (N₁ * t))⁻¹),
      fixesRootAndConstants_mul hht (resBas2_normal hQ hy0 hy _ _ hh1), ?_⟩
    rw [pow_succ, he, mul_add, mul_one, pow_add]
    group

theorem pow_apply_mem_iff_of_apply_mem_iff (τ : Om ≃ₐ[K] Om) (w : ValuationSubring Om) (hτ : ∀ a, τ a ∈ w ↔ a ∈ w) :
    ∀ t : ℕ, ∀ a, (τ ^ t) a ∈ w ↔ a ∈ w := by
  intro t
  induction t with
  | zero => intro a; simp
  | succ t ih => intro a; rw [pow_succ, AlgEquiv.mul_apply, ih, hτ]

theorem aeval_Ph_X_pow_sub_C_pow_apply (om : TeichmullerMapData kk p) {Q l : ℕ} (io : Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om Q) →+* ZMod l)
    (ep : Om → AlgebraicClosure kk) (y : Om) (ga : Om ≃ₐ[K] Om) (N : ℕ) (c : ZMod l)
    (ka : (Om ≃ₐ[K] Om) → ZMod l) :
    Polynomial.aeval (TwistedConjugationOperator om io ep y ga) (X ^ N - Polynomial.C c ^ N) ka =
      fun h => chi om io ep y ga ^ N * ka (ga ^ N * h * (ga ^ N)⁻¹) - c ^ N * ka h := by
  funext h
  rw [← Polynomial.C_pow, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
    LinearMap.sub_apply, Module.algebraMap_end_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Ph_pow_apply_eq_chi_pow_mul_conj]

end PfA

end LFunctionModPrime
end G
end PadicSections
