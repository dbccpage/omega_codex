import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.GaloisActionStatement

namespace AbsoluteGrothendieck.NodalSurfaceGroup
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MarkedGraphOfGroups
variable {p : ℕ} [Fact p.Prime]

theorem nodalTheoremCircleSection_of_closed (hS : CircleSectionCyclotomicAction p) (hN : NodalTheoremClosed p) : NodalTheoremCircleSection p := by
  intro hp Γ E _ _ _ _ _ _ π g a b ε hH hC hε
  obtain ⟨Γ0, a0, b0, h1, h2, h3, h4, -⟩ := hS hp Γ E π g a b hH hC
  have : CompactSpace (Over π Γ0) := isCompact_iff_compactSpace.1
    ((Γ0.isClosed_of_isOpen h3.1).preimage (continuous_subtype_val.comp hH.2.1)).isCompact
  obtain ⟨k, G, h⟩ := hN hp Γ0 (Over π Γ0) (res π Γ0) g a0 b0 ε h3 h4 hε
  exact ⟨Γ0, k, G, h1, h3.1, h2, h⟩

end AbsoluteGrothendieck.NodalSurfaceGroup
