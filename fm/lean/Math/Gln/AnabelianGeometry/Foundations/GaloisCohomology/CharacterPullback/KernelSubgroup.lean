import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.DivisibilityModPrime.Defs

noncomputable section

namespace PadicSections
namespace G
namespace LFunctionModPrime

open KummerReductionSourceData HE

section N1

variable {p : ℕ} {kk K Om : Type} [Field kk] [Field K] [Field Om] [Algebra K Om]

def FixesGeneratorAndConstants (p : ℕ) (y : Om) (g : Om ≃ₐ[K] Om) : Prop := g y = y ∧ ∀ x ∈ kO Om p, g x = x

theorem fixesGeneratorAndConstants_one (y : Om) : FixesGeneratorAndConstants p y (1 : Om ≃ₐ[K] Om) := ⟨rfl, fun _ _ => rfl⟩

theorem fixesGeneratorAndConstants_mul {y : Om} {g h : Om ≃ₐ[K] Om} (hg : FixesGeneratorAndConstants p y g)
    (hh : FixesGeneratorAndConstants p y h) : FixesGeneratorAndConstants p y (g * h) :=
  ⟨by rw [AlgEquiv.mul_apply, hh.1, hg.1], fun x hx => by rw [AlgEquiv.mul_apply, hh.2 x hx, hg.2 x hx]⟩

theorem fixesGeneratorAndConstants_inv {y : Om} {g : Om ≃ₐ[K] Om} (hg : FixesGeneratorAndConstants p y g) :
    FixesGeneratorAndConstants p y g⁻¹ := by
  refine ⟨?_, fun x hx => ?_⟩
  · conv_lhs => rw [← hg.1]
    exact g.symm_apply_apply y
  · conv_lhs => rw [← hg.2 x hx]
    exact g.symm_apply_apply x

theorem fixesGeneratorAndConstants_pow {y : Om} {g : Om ≃ₐ[K] Om} (hg : FixesGeneratorAndConstants p y g) (k : ℕ) :
    FixesGeneratorAndConstants p y (g ^ k) := by
  induction k with
  | zero => exact fixesGeneratorAndConstants_one y
  | succ k ih => rw [pow_succ]; exact fixesGeneratorAndConstants_mul ih hg

variable [Fact p.Prime] (om : TeichmullerMapData kk p) {Q l : ℕ} (io : Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om Q) →+* ZMod l)
  (ep : Om → AlgebraicClosure kk) (y : Om) (S' : Set (ValuationSubring K))

theorem character_mul_of_fixesGeneratorAndConstants {ka : (Om ≃ₐ[K] Om) → ZMod l} (hka : ka ∈ ContinuousModLCharacterSet om io ep y S')
    {g h : Om ≃ₐ[K] Om} (hg : FixesGeneratorAndConstants p y g) (hh : FixesGeneratorAndConstants p y h) :
    ka (g * h) = ka g + ka h := hka.2.1 g h hg hh

theorem character_eq_zero_of_not_fixesGeneratorAndConstants {ka : (Om ≃ₐ[K] Om) → ZMod l} (hka : ka ∈ ContinuousModLCharacterSet om io ep y S')
    {g : Om ≃ₐ[K] Om} (hg : ¬ FixesGeneratorAndConstants p y g) : ka g = 0 := hka.1 g hg

theorem kummerCharacter_map_one {ka : (Om ≃ₐ[K] Om) → ZMod l} (hka : ka ∈ ContinuousModLCharacterSet om io ep y S') : ka 1 = 0 := by
  have := character_mul_of_fixesGeneratorAndConstants om io ep y S' hka (fixesGeneratorAndConstants_one y) (fixesGeneratorAndConstants_one y)
  rw [one_mul] at this
  exact left_eq_add.1 this

theorem character_inv_of_fixesGeneratorAndConstants {ka : (Om ≃ₐ[K] Om) → ZMod l} (hka : ka ∈ ContinuousModLCharacterSet om io ep y S')
    {g : Om ≃ₐ[K] Om} (hg : FixesGeneratorAndConstants p y g) : ka g⁻¹ = - ka g := by
  have := character_mul_of_fixesGeneratorAndConstants om io ep y S' hka hg (fixesGeneratorAndConstants_inv hg)
  rw [mul_inv_cancel, kummerCharacter_map_one om io ep y S' hka] at this
  exact (neg_eq_of_add_eq_zero_right this.symm).symm

theorem character_pow_of_fixesGeneratorAndConstants {ka : (Om ≃ₐ[K] Om) → ZMod l} (hka : ka ∈ ContinuousModLCharacterSet om io ep y S')
    {g : Om ≃ₐ[K] Om} (hg : FixesGeneratorAndConstants p y g) (k : ℕ) : ka (g ^ k) = k • ka g := by
  induction k with
  | zero => rw [pow_zero, kummerCharacter_map_one om io ep y S' hka, zero_smul]
  | succ k ih =>
    rw [pow_succ, character_mul_of_fixesGeneratorAndConstants om io ep y S' hka (fixesGeneratorAndConstants_pow hg k) hg, ih, succ_nsmul]

def KummerCharacterKernel {ka : (Om ≃ₐ[K] Om) → ZMod l} (hka : ka ∈ ContinuousModLCharacterSet om io ep y S') :
    Subgroup (Om ≃ₐ[K] Om) where
  carrier := {g | FixesGeneratorAndConstants p y g ∧ ka g = 0}
  mul_mem' := fun {a b} ha hb => ⟨fixesGeneratorAndConstants_mul ha.1 hb.1, by
    rw [character_mul_of_fixesGeneratorAndConstants om io ep y S' hka ha.1 hb.1, ha.2, hb.2, add_zero]⟩
  one_mem' := ⟨fixesGeneratorAndConstants_one y, kummerCharacter_map_one om io ep y S' hka⟩
  inv_mem' := fun {a} ha => ⟨fixesGeneratorAndConstants_inv ha.1, by
    rw [character_inv_of_fixesGeneratorAndConstants om io ep y S' hka ha.1, ha.2, neg_zero]⟩

theorem mem_kummerCharacterKernel_iff {ka : (Om ≃ₐ[K] Om) → ZMod l} (hka : ka ∈ ContinuousModLCharacterSet om io ep y S')
    (g : Om ≃ₐ[K] Om) :
    g ∈ KummerCharacterKernel om io ep y S' hka ↔ FixesGeneratorAndConstants p y g ∧ ka g = 0 := Iff.rfl

end N1

end LFunctionModPrime
end G
end PadicSections
