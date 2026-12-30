import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerRelation.FrobeniusConjugate

namespace PadicSections
namespace G

open Polynomial

theorem exists_algEquiv_frobenius_finite_level {ka K L : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K]
    [Field L] [Algebra K L] [Normal K L]
    (hK : ∀ a : K, IsAlgebraic ka a → a ∈ Set.range (algebraMap ka K))
    (m : ℕ) (hm : 1 ≤ m) :
    ∃ g : L ≃ₐ[K] L, ∀ y : L, y ^ (Nat.card ka ^ m) = y → g y = y ^ Nat.card ka := by
  classical
  have hq1 : 1 < Nat.card ka := Finite.one_lt_card
  have hdeg : 1 < Nat.card ka ^ m := Nat.one_lt_pow (by omega) hq1
  have : NeZero (Nat.card ka ^ m - 1) := ⟨by omega⟩
  obtain ⟨ζ, hζ⟩ := IsCyclic.exists_generator (α := rootsOfUnity (Nat.card ka ^ m - 1) L)
  set x : L := ((ζ : Lˣ) : L) with hxdef
  have hζ1 : (ζ : Lˣ) ^ (Nat.card ka ^ m - 1) = 1 := (mem_rootsOfUnity _ _).mp ζ.2
  have hx : x ^ (Nat.card ka ^ m) = x := by
    have h1 : x ^ (Nat.card ka ^ m - 1) = 1 := by
      rw [hxdef, ← Units.val_pow_eq_pow_val, hζ1, Units.val_one]
    calc x ^ (Nat.card ka ^ m) = x ^ (Nat.card ka ^ m - 1) * x := by
          rw [← pow_succ]; congr 1; omega
      _ = x := by rw [h1, one_mul]
  obtain ⟨hint, hroot⟩ := isIntegral_and_pow_card_mem_aroots_minpoly hK m hm x hx
  let φ : IntermediateField.adjoin K {x} →ₐ[K] L :=
    (IntermediateField.algHomAdjoinIntegralEquiv K hint).symm ⟨x ^ Nat.card ka, hroot⟩
  let ψ : L →ₐ[K] L := φ.liftNormal L
  have hψx : ψ x = x ^ Nat.card ka := by
    have h := φ.liftNormal_commutes L (IntermediateField.AdjoinSimple.gen K x)
    rw [IntermediateField.AdjoinSimple.algebraMap_gen] at h
    rw [h, IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen]
    rfl
  let g : L ≃ₐ[K] L := AlgEquiv.ofBijective ψ (Algebra.IsAlgebraic.algHom_bijective ψ)
  refine ⟨g, fun y hy => ?_⟩
  by_cases hy0 : y = 0
  · subst hy0
    rw [map_zero, zero_pow (by omega)]
  · let u : Lˣ := Units.mk0 y hy0
    have hu : u ∈ rootsOfUnity (Nat.card ka ^ m - 1) L := by
      rw [mem_rootsOfUnity]
      ext
      rw [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
      have : y ^ (Nat.card ka ^ m - 1) * y = 1 * y := by
        rw [← pow_succ, one_mul]
        convert hy using 2
        omega
      exact mul_right_cancel₀ hy0 this
    obtain ⟨i, hi⟩ := (mem_powers_iff_mem_zpowers.mpr (hζ ⟨u, hu⟩))
    have hyi : y = x ^ i := by
      have := congrArg (fun a : rootsOfUnity (Nat.card ka ^ m - 1) L => ((a : Lˣ) : L)) hi
      simp only [Subgroup.coe_pow, Units.val_pow_eq_pow_val] at this
      rw [hxdef, this]
      rfl
    show ψ y = y ^ Nat.card ka
    rw [hyi, map_pow, hψx, ← pow_mul, ← pow_mul, mul_comm]

end G
end PadicSections
