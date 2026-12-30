import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.SurfaceQuotientGroups
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.CuspFormNondegeneracy.HeisenbergMaps
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.InfiniteIndexFreeness.CentralLiftInfiniteIndex

namespace AbsoluteGrothendieck.UniformWeights.Core
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem familyAlmostInvariantElements_of_tensor_induction : Fox_Cut p → Ten_Cut p → Sig_Cut p → AuxiliaryStatement₂ p := by
  intro hF hT hS _ G _ _ _ _ _ _ U g a b x hP hI hSU hx hxp
  have hUo : IsOpen (U : Set G) := by
    obtain ⟨_, ch, hch, -, hmem⟩ := hI
    have hset : ((U : Set G)) = Subtype.val '' {y : (⊤ : Subgroup G) | ch y = 1} := by
      ext z; constructor
      · intro hz; exact ⟨⟨z, trivial⟩, (hmem ⟨z, trivial⟩).1 hz, rfl⟩
      · rintro ⟨y, hy, rfl⟩; exact (hmem y).2 hy
    rw [hset]
    have h1 : IsOpen {y : (⊤ : Subgroup G) | ch y = 1} := hch.isOpen_fiber 1
    have hemb : Topology.IsOpenEmbedding (Subtype.val : (⊤ : Subgroup G) → G) := by
      have : ((⊤ : Subgroup G) : Set G) = Set.univ := rfl
      exact IsOpen.isOpenEmbedding_subtypeVal (by rw [this]; exact isOpen_univ)
    exact hemb.isOpenMap _ h1
  have : CompactSpace U := isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen U hUo).isCompact
  have hPU : ProP p U := AbsoluteGrothendieck.ProPTreeDecomposition.FreeFundamentalGroup.proP_subgroup p hP U
  have hFox : HasFoxDerivativePresentation p U := hF U g _ _ hPU (AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.BetaCaseModular.surf_top p U a b hSU)
  obtain ⟨T, hTh, hTL⟩ := hS G U x hP hI hFox hx
  exact hTL (hT G U x hP hI hFox hx hxp T hTh)

end
end AbsoluteGrothendieck.UniformWeights.Core
