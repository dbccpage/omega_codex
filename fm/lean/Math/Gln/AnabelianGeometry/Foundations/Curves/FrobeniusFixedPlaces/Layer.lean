import Mathlib
import Gln.AnabelianGeometry.Foundations.TraceFormula.FiniteLevels.Statements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerFrobenius.TwistStable
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerFrobenius.LayerRestriction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CuspidalInertia.FrobeniusFiniteOrbit

noncomputable section

namespace PadicSections
namespace G
namespace LayerFrobenius

open B FiniteLevelTraceDefs

theorem exists_pow_prime_pow_eq_self₂ {k : Type} [Field k] (p : ℕ) [hp : Fact p.Prime] [CharP k p]
    (h : PadicSections.V.IsAlgebraicOverFiniteField k) (x : k) : ∃ n : ℕ, 1 ≤ n ∧ x ^ (p ^ n) = x := by
  letI : Algebra (ZMod p) k := ZMod.algebra k p
  have hi : IsIntegral (ZMod p) x := (h x).tower_top
  let K := IntermediateField.adjoin (ZMod p) ({x} : Set k)
  have : FiniteDimensional (ZMod p) K := IntermediateField.adjoin.finiteDimensional hi
  have : Finite K := Module.finite_of_finite (ZMod p)
  letI : Fintype K := Fintype.ofFinite K
  have hcard : Fintype.card K = p ^ Module.finrank (ZMod p) K := by
    rw [Module.card_eq_pow_finrank (K := ZMod p) (V := K), ZMod.card]
  refine ⟨Module.finrank (ZMod p) K, Module.finrank_pos, ?_⟩
  have h1 := FiniteField.pow_card (⟨x, IntermediateField.mem_adjoin_simple_self _ x⟩ : K)
  rw [hcard] at h1
  exact congrArg Subtype.val h1

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

theorem char_of_frob {Q : ℕ} {ph : twT k L A l S ≃+* twT k L A l S} (hF : twFrob Q ph) :
    (ringChar k).Prime ∧ ∃ d : ℕ, 1 ≤ d ∧ Q = ringChar k ^ d := by
  obtain ⟨d, hd, hQ⟩ := hF.1
  refine ⟨?_, d, hd, hQ⟩
  rcases CharP.char_is_prime_or_zero k (ringChar k) with h | h
  · exact h
  · exfalso
    have h1 := hF.2.2.2.1 0
    rw [hQ, h, zero_pow (by omega), map_zero, map_zero, map_zero, pow_zero] at h1
    exact zero_ne_one h1

theorem ptStab_of_stable {ph : twT k L A l S ≃+* twT k L A l S}
    {α : towerGaloisGroup₂ k L A l S ≃* towerGaloisGroup₂ k L A l S} (hα : ∀ g, twIsConj ph g (α g))
    {U : Subgroup (towerGaloisGroup₂ k L A l S)} (hS : Stable α U) : ptStab U ph := by
  intro y
  simp only [IntermediateField.mem_fixedField_iff]
  constructor
  · intro hy u hu
    have hu' : α.symm u ∈ U := by rw [hS, MulEquiv.apply_symm_apply]; exact hu
    have h1 := hα (α.symm u) (ph y)
    rw [MulEquiv.apply_symm_apply] at h1
    rw [h1, RingEquiv.symm_apply_apply, hy _ hu']
  · intro hy u hu
    have hu' : α u ∈ U := (hS u).1 hu
    have h1 := hα u (ph y)
    rw [RingEquiv.symm_apply_apply, hy _ hu'] at h1
    exact ph.injective h1.symm

end LayerFrobenius
end G
end PadicSections
