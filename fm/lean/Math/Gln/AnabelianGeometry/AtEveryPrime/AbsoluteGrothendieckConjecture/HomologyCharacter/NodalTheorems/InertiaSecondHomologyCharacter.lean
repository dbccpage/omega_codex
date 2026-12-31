import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.NodalTheorems.InertiaSecondHomologyCharacter
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.LocalSection.InertiaWeights
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HomologyCharacter.SplitCase
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HomologyCharacter.NodalTheorems.InertiaSectionToExtension
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HomologyCharacter.Statement

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.NodalTheorems
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClosedSurfaceGroups AbsoluteGrothendieck.CrossedProductExtension.CuspidalSection AbsoluteGrothendieck.SurfaceGroupCrossedProduct.Lc
open AbsoluteGrothendieck.CrossedProductExtension (KernelHomologyHodgeTateZeroOne)

noncomputable section
variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ}

theorem ex_h2i_atEveryPrime (hH : H2ConditionOpenSubgroupAtEveryPrime p) : InertiaChiOnH2IffAtEveryPrime p := by
  intro hp Γ E _ _ _ _ _ _ π g a b ⟨hΓ, hπ, hs, hP, hS, hW⟩
  obtain ⟨ρ, hO, -⟩ := existsSectionGaloisExtension_holds p Γ E π hΓ hπ hs hP
  have : CompactSpace π.ker := InertiaExtension.compactSpace_ker_galois_extension p π hπ
  have hfd : ∀ U : Subgroup π.ker, IsOpen (U : Set π.ker) → FiniteDimensional ℂ_[p] (AbsoluteGrothendieck.SenOperatorFreeProP.ContinuousPadicComplexHoms p U) :=
    fun U hU => AbsoluteGrothendieck.PuncturedLineInertia.HodgeTateDescent.finiteDimensional_continuousHom_of_isOpen (AbsoluteGrothendieck.ClosedSurfaceTowers.CompleteCurveRecognition.as_fg hP hS) U hU
  have h := hH _ π.ker ρ g a b ⟨hp, InertiaExtension.isOpen_inertiaOfOpenSubgroup p hΓ, hP, ⟨g, a, b, hS⟩, inertiaSection_action p π Γ ρ hO,
    lc_g1 p π Γ hΓ hπ hfd ρ hO hW⟩ hS (weights_zero_one_of_inertia_section_atEveryPrime p hp π Γ hΓ hπ hfd ρ hO hW)
  have k : W1E p π ↔ H2I p π a b :=
    ⟨fun h1 => (chi_on_H2_open_iff_inertia hΓ hO a b).1 (h.1 (ex_w1 hΓ hO h1)),
      fun h1 => weight_one_extension_of_weight_one_atEveryPrime hp hΓ hπ hfd hO hW (h.2 ((chi_on_H2_open_iff_inertia hΓ hO a b).2 h1))⟩
  exact ⟨k, fun h1 => ⟨hΓ, hπ, hs, hP, hS, k.1 h1, hW⟩, fun h1 => k.2 h1.2.2.2.2.2.1⟩

end

end AbsoluteGrothendieck.CharacterOnH2FromWeights.NodalTheorems
