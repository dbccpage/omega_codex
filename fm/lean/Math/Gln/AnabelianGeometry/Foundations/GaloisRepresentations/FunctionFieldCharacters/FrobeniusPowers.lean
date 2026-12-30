import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FunctionFieldCharacters.ExistenceStatements

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusElementPowers₂

open HE

theorem s1 : ExistenceStatements.S1 := by
  intro K _ p hp hC g u n j hj hF
  have := Fact.mk hp
  induction j, hj using Nat.le_induction with
  | base => simpa using hF
  | succ j hj ih =>
    obtain ⟨hn, hmem, hv⟩ := hF
    obtain ⟨-, hmem', hv'⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · nlinarith
    · intro a
      rw [pow_succ', AlgEquiv.mul_apply]
      exact (hmem _).trans (hmem' a)
    · intro a ha
      rw [pow_succ', AlgEquiv.mul_apply]
      have ha' : (g ^ j) a ∈ u := (hmem' a).mpr ha
      have e : g ((g ^ j) a) - a ^ (p ^ (n * (j + 1))) =
          (g ((g ^ j) a) - ((g ^ j) a) ^ (p ^ n)) + ((g ^ j) a - a ^ (p ^ (n * j))) ^ (p ^ n) := by
        rw [sub_pow_char_pow, ← pow_mul, ← pow_add, mul_add, mul_one, add_comm (n * j) n]
        ring
      rw [e]
      refine Valuation.map_add_lt _ (hv _ ha') ?_
      rw [map_pow]
      exact pow_lt_one' (hv' a ha) (pow_pos hp.pos n).ne'

end FrobeniusElementPowers₂
end G
end PadicSections
