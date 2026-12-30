import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.FundamentalGroup.HyperbolicSignature
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.FundamentalGroup.Injectivity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.Theorems

namespace AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
noncomputable section

theorem hyperbolicPuncturedGroupsExist_holds : HyperbolicPuncturedGroupsExist := by
  intro g n h1 h2
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨Γ, E, _, _, _, _, _, _, π, a, b, z, -, hc, -, h⟩ := CurveGroupType.existsGraphMovingExtension_holds 3 (by norm_num) g n h1 h2
  have : CompactSpace π.ker :=
    isCompact_iff_compactSpace.mp (isClosed_singleton.preimage hc : IsClosed (π.ker : Set E)).isCompact
  exact ⟨π.ker, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, a, b, z, h.1⟩

theorem graph_fundamentalGroup_signature : Type_Cut := fundamentalGroup_signature_of_hyperbolicGroupsExist hyperbolicPuncturedGroupsExist_holds

theorem graph_fundamental_group_property (p : ℕ) [Fact p.Prime] : Uni_Cut p := uni_isLevelOfNodalData hyperbolicPuncturedGroupsExist_holds p

end
end AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
