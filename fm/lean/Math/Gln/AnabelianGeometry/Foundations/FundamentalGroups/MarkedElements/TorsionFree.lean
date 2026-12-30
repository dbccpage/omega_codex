import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MarkedElements.DualCharactersStatement

noncomputable section

namespace PadicSections
namespace G
namespace TypeZeroMarkedElements

open B

theorem isAlgebraicOverFiniteField_of_pow_eq_self₂ {p : ℕ} (hp : p.Prime) {k : Type} [Field k]
    (hfin : ∀ x : k, ∃ m : ℕ, 1 ≤ m ∧ x ^ (p ^ m) = x) : PadicSections.V.IsAlgebraicOverFiniteField k := by
  intro x
  obtain ⟨m, hm, hx⟩ := hfin x
  have hlt : 1 < p ^ m := Nat.one_lt_pow (by omega) hp.one_lt
  refine ⟨Polynomial.X ^ (p ^ m) - Polynomial.X, ?_, ?_⟩
  · apply Polynomial.monic_X_pow_sub
    rw [Polynomial.degree_X]; exact_mod_cast hlt
  · simp [hx]

theorem lowerCentralGradedTorsionFree_holds : LowerCentralGradedTorsionFree := by
  intro l _ n hn p k _ hK a ha j hj y hy N hN hyN
  obtain ⟨hp, hpl, hch, hac, hfin⟩ := hK
  have hl : l.Prime := Fact.out
  have hl0 : (l : k) ≠ 0 := by
    intro h
    rw [CharP.cast_eq_zero_iff k p] at h
    exact hpl ((Nat.prime_dvd_prime_iff_eq hp hl).1 h)
  have hne : (HR.ptS a).Nonempty := ⟨_, HR.pointToPlace_mem_cusps a ⟨0, by omega⟩⟩
  obtain ⟨hpro, d, x, hx⟩ := TraceFormulaFiniteLevelParts.galoisGroupFreeProL_holds k (RatFunc k)
    (AlgebraicClosure (RatFunc k)) l (HR.ptS a) hac (isAlgebraicOverFiniteField_of_pow_eq_self₂ hp hfin) (ratFunc_isFunField k)
    inferInstance inferInstance hl0 (HR.towerHypothesis_cuspPlaces_of_ptNorm hn a ha) hne
  obtain ⟨hc, htd⟩ := compact_totallyDisconnected_towerGroup k (RatFunc k) (AlgebraicClosure (RatFunc k)) l (HR.ptS a)
  have := PuncturedLineFrobeniusOrbits.proL_group_t2Space (k' := k) l n a
  exact GenusZeroPrimeToP.freeProLGradedTorsionFree_of_magnus GenusZeroPrimeToP.std_commutator_mem_holds GenusZeroPrimeToP.standardCommutatorsSpanGraded_holds truncated_magnus_holds l (HR.MarkedLineGaloisGroup l a) d x hx
    (fun U hU hUn => hpro U hUn hU) j hj y hy N hN hyN

end TypeZeroMarkedElements
end G
end PadicSections
