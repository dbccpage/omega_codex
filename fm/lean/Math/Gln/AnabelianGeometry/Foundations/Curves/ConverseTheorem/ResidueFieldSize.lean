import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorFiniteness.EffectiveDivisorsAndClasses
import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterSums.NormOfUnitValue

noncomputable section

namespace PadicSections
namespace G
namespace PlaceDegreeResidueCard

theorem deg_pos {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K] (hK : B.IsFunField ka K)
    (x : B.HPlace ka K) : 1 ≤ x.deg := by
  by_contra h
  have h0 : x.deg = 0 := by omega
  apply Set.infinite_of_injective_forall_mem (f := fun k : ℕ => Finsupp.single x (k : ℤ))
    (s := {E : B.HDiv ka K | 0 ≤ E ∧ E.deg = 0})
  · intro a b hab
    have := congrArg (fun E : B.HDiv ka K => E x) hab
    simpa using this
  · intro k
    refine ⟨?_, ?_⟩
    · intro v; by_cases hv : v = x
      · subst hv; simp
      · simp [Ne.symm hv]
    · simp [B.HDiv.deg, h0]
  · exact finite_effectiveDivisors_deg_eq hK 0

theorem card_res {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K] (hK : B.IsFunField ka K)
    (x : B.HPlace ka K) : Nat.card (IsLocalRing.ResidueField x.1) = Nat.card ka ^ x.deg := by
  letI : Fintype ka := Fintype.ofFinite ka
  rw [(PuncturedLineFrobeniusOrbits.card_residueField_eq_pow_deg x (by have := deg_pos hK x; omega)).2, Nat.card_eq_fintype_card]

end PlaceDegreeResidueCard
end G
end PadicSections
