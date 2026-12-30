import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ExponentOne.FiniteDegreesReduction
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusExistence.Main

noncomputable section

namespace PadicSections
namespace G

theorem frobeniusOfResidueDegree_holds : FrobeniusOfResidueDegree := by
  classical
  intro p _ F K' _ _ _ _ _ hK v
  by_cases hex : ∃ s : ValuationSubring (HE.Cl K'), s ≠ ⊤ ∧ HE.below s = v
  · obtain ⟨s0, hs0, hb0⟩ := hex
    haveI := finite_residueField_below hK s0 hs0
    let φ0 : F →+* HE.below s0 :=
      (algebraMap F K').codRestrict (HE.below s0) (fun c => algebraMap_finite_mem_below s0 c)
    let φ : F →+* IsLocalRing.ResidueField (HE.below s0) :=
      (IsLocalRing.residue (HE.below s0)).comp φ0
    haveI : CharP (IsLocalRing.ResidueField (HE.below s0)) p :=
      charP_of_injective_ringHom φ.injective p
    letI : Fintype (IsLocalRing.ResidueField (HE.below s0)) := Fintype.ofFinite _
    obtain ⟨n, _, hcard⟩ := FiniteField.card (IsLocalRing.ResidueField (HE.below s0)) p
    refine ⟨n, n.pos, fun s hs hb => ?_⟩
    have hbs : HE.below s = HE.below s0 := hb.trans hb0.symm
    haveI := finite_residueField_below hK s hs
    have hc : Nat.card (IsLocalRing.ResidueField (HE.below s)) = p ^ (n : ℕ) := by
      rw [hbs, Nat.card_eq_fintype_card, hcard]
    obtain ⟨g, hkeep, hfr⟩ := exists_frobenius_algClosure_pow_card s 1
    refine ⟨g, n.pos, hkeep, fun a ha => ?_⟩
    have := hfr a ha
    rwa [hc, pow_one] at this
  · exact ⟨1, le_rfl, fun s hs hb => absurd ⟨s, hs, hb⟩ hex⟩

end G
end PadicSections
