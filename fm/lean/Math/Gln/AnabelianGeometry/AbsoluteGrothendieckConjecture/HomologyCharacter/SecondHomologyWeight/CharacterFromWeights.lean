import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.SecondHomologyWeight.Main

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.SecondHomologyWeight
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem exists_unique_h2_weight_zero_or_one (hA : InertiaStableLineFixed p) (hT : VertexKernelSecondStep p) {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F]
    [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    {ρ : H0 →* MulAut F} {g : ℕ} {a b : Fin g → (⊤ : Subgroup F)} (hG : GalHypS p H0 F ρ)
    (hS : SurfSys p ⊤ g a b) (hW : OnlyWeightsZeroOne p ρ) :
    ∃ w : ℤ, H2O p ρ a b w ∧ (∀ w' : ℤ, H2O p ρ a b w' → w' = w) ∧ (w = 0 ∨ w = 1) ∧ (w = 1 ↔ W1 p ρ) := by
  obtain ⟨w, hw, hu, h012, h1, hall⟩ := wt_main p hA H0 F ρ g a b hG hS hW
  have h2 : w ≠ 2 := fun h => hT H0 F ρ g a b hG hS fun V H k φ hV hH hle h0 hE => by
    have e1 := hall V H k φ hV hH hle h0 hE
    have e2 := hW V H k φ hV hH hle h0 hE
    omega
  refine ⟨w, hw, hu, by omega, h1, ?_⟩
  rintro ⟨V, H, φ, hV, hH, hle, h0, hE⟩
  have e1 := hall V H 1 φ hV hH hle h0 hE
  omega

theorem wt_H2 (hA : InertiaStableLineFixed p) (hT : VertexKernelSecondStep p) : H2ConditionOpenSubgroup p := by
  intro H0 F _ _ _ _ _ _ ρ g a b hG hS hW
  obtain ⟨w, hw, hu, -, h1⟩ := exists_unique_h2_weight_zero_or_one p hA hT hG hS hW
  exact ⟨fun h => h1.2 h ▸ hw, fun h => h1.1 (hu 1 h).symm⟩

theorem h2ActionTrivialOrChi_of_stableLine_of_secondStep (hA : InertiaStableLineFixed p) (hT : VertexKernelSecondStep p) : H2ActionTrivialOrChi p := by
  intro H0 F _ _ _ _ _ _ ρ g a b hG hS hW
  obtain ⟨w, hw, hu, h01, -⟩ := exists_unique_h2_weight_zero_or_one p hA hT hG hS hW
  rcases h01 with rfl | rfl
  · exact Or.inl ⟨hw, fun h => one_ne_zero (hu 1 h)⟩
  · exact Or.inr ⟨hw, fun h => zero_ne_one (hu 0 h)⟩

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.SecondHomologyWeight
