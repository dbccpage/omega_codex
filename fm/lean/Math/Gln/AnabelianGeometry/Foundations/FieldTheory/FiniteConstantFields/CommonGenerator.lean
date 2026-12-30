import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.FiniteConstantFields.Basic

noncomputable section

namespace PadicSections
namespace G
namespace FiniteFieldChoiceGenerator

open Polynomial HE LineArithmeticStep ConstantResidueUnique

variable (p : ℕ) [Fact p.Prime]

theorem gen (k' : Subfield (RatFuncZModClosure p)) (hk : (k' : Set (RatFuncZModClosure p)) ⊆ kA p) (S : Finset (RatFuncZModClosure p))
    (hS : ∀ x ∈ S, x ∈ k') :
    ∃ z ∈ k', ∀ x ∈ S, ∀ f : ℕ, z ^ (p ^ f) = z → x ^ (p ^ f) = x := by
  classical
  obtain ⟨M, hM, hMS⟩ := FrobeniusCommonPeriod.common_per p S (fun x hx => hk (hS x hx))
  have hp1 := (Fact.out : p.Prime).one_lt
  have hL : 0 < p ^ M - 1 := Nat.sub_pos_of_lt (Nat.one_lt_pow (by omega) hp1)
  have : NeZero (p ^ M - 1) := ⟨hL.ne'⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := rootsOfUnity (p ^ M - 1) k')
  refine ⟨(((g : k'ˣ) : k') : RatFuncZModClosure p), Subtype.mem _, fun x hx f hz => ?_⟩
  by_cases h0 : x = 0
  · subst h0; exact zero_pow (pow_ne_zero _ (by omega))
  have hxk : x ∈ k' := hS x hx
  set y : k' := ⟨x, hxk⟩ with hydef
  have hy0 : y ≠ 0 := fun h => h0 (congrArg Subtype.val h)
  have hyL : (Units.mk0 y hy0) ^ (p ^ M - 1) = 1 := by
    ext
    have e := hMS x hx
    have h2 : x ^ (p ^ M - 1) * x = 1 * x := by
      rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega)), one_mul, e]
    simpa [hydef] using mul_right_cancel₀ h0 h2
  have hmem : Units.mk0 y hy0 ∈ rootsOfUnity (p ^ M - 1) k' := (mem_rootsOfUnity _ _).mpr hyL
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg ⟨_, hmem⟩)
  have hu : ((g : k'ˣ)) ^ k = Units.mk0 y hy0 := by
    have := congrArg Subtype.val hk
    simpa using this
  have hgz : (g : k'ˣ) ^ (p ^ f) = (g : k'ˣ) := by
    ext
    simpa using hz
  have hxu : x = (((Units.mk0 y hy0 : k'ˣ) : k') : RatFuncZModClosure p) := rfl
  rw [hxu, ← hu]
  have h3 : ((g : k'ˣ) ^ k) ^ (p ^ f) = (g : k'ˣ) ^ k := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hgz]
  conv_rhs => rw [← h3]
  simp

end FiniteFieldChoiceGenerator
end G
end PadicSections
