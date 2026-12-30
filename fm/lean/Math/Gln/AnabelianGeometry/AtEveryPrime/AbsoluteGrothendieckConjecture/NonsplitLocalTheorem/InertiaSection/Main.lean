import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.InertiaSection.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Assembly
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataSplitting.GaussFieldsAndJets
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.InertiaSection.Weights
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Statement

namespace AbsoluteGrothendieck.CrossedProductExtension.InertiaSection
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClosedSurfaceGroups

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem inertia_section_at_cusp_atEveryPrime : InertiaSectionAtCuspExistsAtEveryPrime p := by
  intro hp Γ E _ _ _ _ _ _ π g n α β x c0 hΓ hπ hsurj hP hMS hME hWE hNS
  have : CompactSpace π.ker := InertiaExtension.compactSpace_ker_galois_extension p π hπ
  obtain ⟨ρ0, hO0, -⟩ := existsSectionGaloisExtension_holds p Γ E π hΓ hπ hsurj hP
  obtain ⟨hM0, hW0⟩ := markedGaloisHypotheses_and_weights_zero_one_over_inertia_atEveryPrime p hp π hΓ hπ hP hMS hME hWE ρ0 hO0
  obtain ⟨ρ, hO, hAt, -⟩ := conditionDAtCuspsGaloisExtension_holds_atEveryPrime p Γ E π ρ0 hΓ hπ hsurj hO0 g n α β x hM0 hW0 c0
  obtain ⟨hM, hW⟩ := markedGaloisHypotheses_and_weights_zero_one_over_inertia_atEveryPrime p hp π hΓ hπ hP hMS hME hWE ρ hO
  exact ⟨ρ, hO, hM, hW, (AbsoluteGrothendieck.W71.w71_Ex_atEveryPrime p).2.2.1 (InertiaOfOpenSubgroup p Γ) π.ker ρ g n α β x hM hW c0 hAt, hAt,
    (noStableClassPassesToInertia_holds_atEveryPrime p Γ E π ρ hΓ hπ hsurj hO).1 g n α β x hM hNS⟩

end

end AbsoluteGrothendieck.CrossedProductExtension.InertiaSection
