import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.LeafModuleStatements

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent
variable (p : ℕ) [Fact p.Prime]

theorem top_of (hA : AssemblyStatement p) (hC : ProductCoordinatesExist p) (hG : GaloisTheoryStatement p) (hE : ExtensionStatement p) (h0 : LevelZeroModuleExists₂ p)
    (h1 : DirectImageExists p) (hB : DirectImageBound₂ p) (hL : LatticeStatement p) (hI : LeafAlmostInvariantFromLowLevel p) (hT : CoordinateChangeSplitting p) (hK : SpecialCaseStatement p) :
    ThickLeafTheoremOfSplitting p := fun hGeo => hA hC hG hE fun m Z μ0 μ hL1 hμ0 hμ hS => by
  obtain ⟨W, hW⟩ := h0 m Z
  obtain ⟨W', hW'⟩ := h1 m Z W hW
  exact hK m Z W W' μ hW hW'
    (hT hGeo m Z W' μ0 μ hμ0 hμ hS hW'.1 (hB m Z W W' hW hW') (hL m Z W W' hL1 hW hW') (hI m Z))

end AbsoluteGrothendieck.LeafAlmostInvariantDescent
