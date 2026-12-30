import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.InertiaSection.Weights
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.InertiaReduction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Assembly
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.Duality

namespace AbsoluteGrothendieck.CrossedProductExtension.InertiaSection
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClosedSurfaceGroups
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem inertia_section_at_cusp : Ctx_Cut p := by
  intro hp Γ E _ _ _ _ _ _ π g n α β x c0 hΓ hπ hsurj hP hMS hME hWE hNS
  have : CompactSpace π.ker := InertiaExtension.compactSpace_ker_galois_extension p π hπ
  obtain ⟨ρ0, hO0, -⟩ := existsSectionGaloisExtension_holds p Γ E π hΓ hπ hsurj hP
  obtain ⟨hM0, hW0⟩ := mHyp_and_weights_zero_one_of_overI p hp π hΓ hπ hP hMS hME hWE ρ0 hO0
  obtain ⟨ρ, hO, hAt, -⟩ := conditionDAtCuspsGaloisExtension_holds p Γ E π ρ0 hΓ hπ hsurj hO0 g n α β x hM0 hW0 c0
  obtain ⟨hM, hW⟩ := mHyp_and_weights_zero_one_of_overI p hp π hΓ hπ hP hMS hME hWE ρ hO
  exact ⟨ρ, hO, hM, hW, (AbsoluteGrothendieck.W71.w71_Ex p).2.2.1 (InertiaOfOpenSubgroup p Γ) π.ker ρ g n α β x hM hW c0 hAt, hAt,
    (noStableClassPassesToInertia_holds p Γ E π ρ hΓ hπ hsurj hO).1 g n α β x hM hNS⟩

end
end AbsoluteGrothendieck.CrossedProductExtension.InertiaSection
