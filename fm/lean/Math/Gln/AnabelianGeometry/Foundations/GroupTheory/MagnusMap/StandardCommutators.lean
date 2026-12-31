import Mathlib
import Gln.AnabelianGeometry.Foundations.GroupTheory.TruncatedFreeAlgebra.DegreePiece
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.LowerCentralSeries.TorsionFreeStatement

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

open Classical
open scoped commutatorElement

namespace PadicSections
namespace G

theorem one_le_split_and_split_lt_length {Y : Type} [LinearOrder Y] (w : List Y) (h : 2 ≤ w.length) :
    1 ≤ LyndonWordBrackets.split w ∧ LyndonWordBrackets.split w < w.length := by
  unfold LyndonWordBrackets.split
  split_ifs with hx
  · have := Nat.find_spec hx
    exact ⟨this.1, this.2.1⟩
  · exact ⟨le_refl _, by omega⟩

variable {R : Type} [CommRing R] {X : Type}

theorem equivMonoidAlgebraFreeMonoid_generator (g : X) :
    FreeAlgebra.equivMonoidAlgebraFreeMonoid (FreeAlgebra.ι R g) =
      MonoidAlgebra.single (FreeMonoid.of g) (1 : R) := by
  simp [FreeAlgebra.equivMonoidAlgebraFreeMonoid]

theorem exists_unit_hasLeadingTermInDegree_one_generator (m : ℕ) (g : X) : ∃ u : (truncatedFreeAlgebra R X m)ˣ,
    hasLeadingTermInDegree m 1 u (MonoidAlgebra.single (FreeMonoid.of g) (1 : R)) := by
  set z : MonoidAlgebra R (FreeMonoid X) := MonoidAlgebra.single (FreeMonoid.of g) (1 : R) with hz
  have hF : coeffsVanishBelowLength 1 z := isHomogeneousOfWordDegree_F (isHomogeneousOfWordDegree_of g)
  have hK : (z : truncatedFreeAlgebra R X m) ∈ truncatedAugmentationIdeal m := ⟨z, rfl, hF⟩
  refine ⟨(isNilpotent_of_mem_truncatedAugmentationIdeal _ hK).isUnit_one_add.unit, hF, 1 + z, ?_, ?_⟩
  · rw [IsUnit.unit_spec, RingCon.coe_add, RingCon.coe_one]
  · have : (1 + z - 1 - z : MonoidAlgebra R (FreeMonoid X)) = 0 := by abel
    rw [this]; intro w _; rfl

theorem leadingTerm_standardCommutator_eq_standardBracket {G : Type} [Group G] [LinearOrder X] (m : ℕ)
    (ψ : G →* (truncatedFreeAlgebra R X m)ˣ) (x : X → G)
    (hx : ∀ i, hasLeadingTermInDegree m 1 (ψ (x i)) (MonoidAlgebra.single (FreeMonoid.of i) (1 : R))) :
    ∀ (n : ℕ) (w : List X), w ≠ [] → w.length ≤ n →
      hasLeadingTermInDegree m w.length (ψ (GenusZeroPrimeToP.standardCommutatorAux x n w))
        (FreeAlgebra.equivMonoidAlgebraFreeMonoid (LyndonWordBrackets.standardBracketAux (FreeAlgebra.ι R) n w)) ∧
      isHomogeneousOfWordDegree w.length
        (FreeAlgebra.equivMonoidAlgebraFreeMonoid (LyndonWordBrackets.standardBracketAux (FreeAlgebra.ι R) n w)) := by
  intro n
  induction n with
  | zero => intro w hw hl; exact absurd (List.length_eq_zero_iff.1 (by omega)) hw
  | succ n ih =>
    intro w hw hl
    rcases w with _ | ⟨a, _ | ⟨b, t⟩⟩
    · exact absurd rfl hw
    · simp only [GenusZeroPrimeToP.standardCommutatorAux, LyndonWordBrackets.standardBracketAux, equivMonoidAlgebraFreeMonoid_generator, List.length_singleton]
      exact ⟨hx a, isHomogeneousOfWordDegree_of a⟩
    · set w := a :: b :: t with hwdef
      have h2 : 2 ≤ w.length := by simp [hwdef]
      obtain ⟨hk1, hk2⟩ := one_le_split_and_split_lt_length w h2
      have hu0 : (w.take (LyndonWordBrackets.split w)) ≠ [] := by
        intro h; have := congrArg List.length h; simp at this; omega
      have hv0 : (w.drop (LyndonWordBrackets.split w)) ≠ [] := by
        intro h; have := congrArg List.length h; simp at this; omega
      have hul : (w.take (LyndonWordBrackets.split w)).length = LyndonWordBrackets.split w := by simp; omega
      have hvl : (w.drop (LyndonWordBrackets.split w)).length = w.length - LyndonWordBrackets.split w := by simp
      obtain ⟨hU, hUh⟩ := ih _ hu0 (by omega)
      obtain ⟨hV, hVh⟩ := ih _ hv0 (by omega)
      have eG : GenusZeroPrimeToP.standardCommutatorAux x (n + 1) w =
          ⁅GenusZeroPrimeToP.standardCommutatorAux x n (w.take (LyndonWordBrackets.split w)), GenusZeroPrimeToP.standardCommutatorAux x n (w.drop (LyndonWordBrackets.split w))⁆ := by
        rw [hwdef, GenusZeroPrimeToP.standardCommutatorAux, commutatorElement_def]
      have eL : LyndonWordBrackets.standardBracketAux (FreeAlgebra.ι R) (n + 1) w =
          LyndonWordBrackets.standardBracketAux (FreeAlgebra.ι R) n (w.take (LyndonWordBrackets.split w)) *
            LyndonWordBrackets.standardBracketAux (FreeAlgebra.ι R) n (w.drop (LyndonWordBrackets.split w)) -
          LyndonWordBrackets.standardBracketAux (FreeAlgebra.ι R) n (w.drop (LyndonWordBrackets.split w)) *
            LyndonWordBrackets.standardBracketAux (FreeAlgebra.ι R) n (w.take (LyndonWordBrackets.split w)) := by
        rw [hwdef, LyndonWordBrackets.standardBracketAux, Ring.lie_def]
      have elen : w.length = (w.take (LyndonWordBrackets.split w)).length + (w.drop (LyndonWordBrackets.split w)).length := by
        rw [hul, hvl]; omega
      rw [eG, eL, map_commutatorElement, map_sub, map_mul, map_mul, elen]
      exact ⟨hasLeadingTermInDegree_commutator (by omega) (by omega) hU hV,
        isHomogeneousOfWordDegree_sub (isHomogeneousOfWordDegree_mul hUh hVh)
          (by rw [Nat.add_comm]; exact isHomogeneousOfWordDegree_mul hVh hUh)⟩
