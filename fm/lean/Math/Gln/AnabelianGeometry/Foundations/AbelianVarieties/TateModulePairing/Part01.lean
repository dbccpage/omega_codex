import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TateModulePairing.Statement

noncomputable section

open Classical

namespace PadicSections
namespace G
namespace TateModulePairingPart01

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians

theorem pj : PadicSections.G.TateModuleExistenceStatement.TorsionCardEq := by
  intro K Ω _ _ _ T m
  let f : (T.TorsionPreimageSubgroup m) →+ ThetaQuotientGroup T := (QuotientAddGroup.mk' T.Λ).comp (T.TorsionPreimageSubgroup m).subtype
  have hker : f.ker = T.Λ.addSubgroupOf (T.TorsionPreimageSubgroup m) := by
    ext A
    simp [f, AddSubgroup.mem_addSubgroupOf, QuotientAddGroup.eq_zero_iff]
  have hrange : ∀ x : ThetaQuotientGroup T, x ∈ f.range ↔ m • x = 0 := by
    intro x
    induction x using QuotientAddGroup.induction_on with
    | H X =>
      constructor
      · rintro ⟨A, hA⟩
        rw [← hA]
        show ((m • (A : T.M) : T.M) : ThetaQuotientGroup T) = 0
        exact (QuotientAddGroup.eq_zero_iff _).2 A.2
      · intro hX
        have hX' : m • X ∈ T.Λ := by
          rw [← QuotientAddGroup.eq_zero_iff]
          exact hX
        exact ⟨⟨X, hX'⟩, rfl⟩
  calc Nat.card (T.TorsionQuotient m) = Nat.card (↥(T.TorsionPreimageSubgroup m) ⧸ f.ker) :=
        Nat.card_congr (QuotientAddGroup.quotientAddEquivOfEq hker.symm).toEquiv
    _ = Nat.card f.range := Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv
    _ = Nat.card {x : ThetaQuotientGroup T // m • x = 0} := Nat.card_congr (Equiv.subtypeEquivRight hrange)

end TateModulePairingPart01
end G
end PadicSections
