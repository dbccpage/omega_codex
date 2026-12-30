import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaLifting.PrimaryExponent

open Nat

namespace PadicSections
namespace G

section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]

theorem algEquiv_isPeriodicPt_minimalPeriod_and_pos (σ : Ω ≃ₐ[K] Ω) (x : Ω) :
    Function.IsPeriodicPt σ (Function.minimalPeriod σ x) x ∧ 0 < Function.minimalPeriod σ x := by
  have hP : minpoly K x ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral x)
  have hmem : ∀ k : ℕ, (σ ^ k) x ∈ (minpoly K x).rootSet Ω := by
    intro k
    rw [Polynomial.mem_rootSet]
    refine ⟨hP, ?_⟩
    have := Polynomial.aeval_algHom_apply (σ ^ k).toAlgHom x (minpoly K x)
    rw [minpoly.aeval, map_zero] at this
    exact this
  let f : ℕ → (minpoly K x).rootSet Ω := fun k => ⟨(σ ^ k) x, hmem k⟩
  have : Finite ((minpoly K x).rootSet Ω) := (Polynomial.rootSet_finite _ _).to_subtype
  obtain ⟨i, j, hij, hf⟩ := Finite.exists_ne_map_eq_of_infinite f
  have hf' : (σ ^ i) x = (σ ^ j) x := congrArg Subtype.val hf
  have key : ∀ a b : ℕ, a < b → (σ ^ a) x = (σ ^ b) x →
      Function.IsPeriodicPt σ (b - a) x ∧ 0 < b - a := by
    intro a b hab h
    refine ⟨?_, by omega⟩
    show (⇑σ)^[b - a] x = x
    rw [← AlgEquiv.coe_pow]
    apply (σ ^ a).injective
    rw [← AlgEquiv.mul_apply, ← pow_add, Nat.add_sub_cancel' hab.le, h]
  have hper : ∃ N, Function.IsPeriodicPt σ N x ∧ 0 < N := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨_, key i j h hf'⟩
    · exact ⟨_, key j i h hf'.symm⟩
  obtain ⟨N, hN, hN0⟩ := hper
  exact ⟨Function.isPeriodicPt_minimalPeriod _ _, hN.minimalPeriod_pos hN0⟩

omit [Algebra.IsAlgebraic K Ω] in
theorem algEquiv_pow_apply_eq_of_isPeriodicPt (σ : Ω ≃ₐ[K] Ω) {N : ℕ} {x : Ω}
    (h : Function.IsPeriodicPt σ N x) : (σ ^ N) x = x := by
  rw [AlgEquiv.coe_pow]; exact h

noncomputable def AlgAutPrimePartFun (p : ℕ) (σ : Ω ≃ₐ[K] Ω) (x : Ω) : Ω :=
  (σ ^ PrimePartExponent p (Function.minimalPeriod σ x)) x

omit [Algebra.IsAlgebraic K Ω] in
theorem algAutPrimePartFun_eq_pow_key {p : ℕ} (hp : p.Prime) (σ : Ω ≃ₐ[K] Ω) {N : ℕ} {x : Ω}
    (hN : 0 < N) (h : Function.IsPeriodicPt σ N x) :
    AlgAutPrimePartFun p σ x = (σ ^ PrimePartExponent p N) x := by
  unfold AlgAutPrimePartFun
  have hd := h.minimalPeriod_dvd
  have hm := primePartExponent_modEq_of_dvd hp hN.ne' hd
  have hpp := Function.isPeriodicPt_minimalPeriod (⇑σ) x
  rw [AlgEquiv.coe_pow, AlgEquiv.coe_pow, ← hpp.iterate_mod_apply, ← hpp.iterate_mod_apply (PrimePartExponent p N)]
  rw [hm]

end

end G
end PadicSections
