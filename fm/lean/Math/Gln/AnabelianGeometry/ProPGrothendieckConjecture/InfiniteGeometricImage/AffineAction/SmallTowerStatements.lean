import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.RootMultiplicityStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.TransferStatements

namespace ProPGrothendieck.SO.A.B
def ExistsPowerCoboundary : Prop := ForallTowerHomologyModules fun _ _ _ X O _ _ Γ _ _ _ => FixedFamiliesExtend X O O.subtype → ∃ h, Γ.IsPowerCoboundary h
def SmallTowerExtensionStatement : Prop := ForallTowerHomologyModules fun _ _ _ X O _ _ Γ _ _ _ => Γ.EquivariantMapsArePairings → ¬ ProPImageTransferCondition X O
def ExistsSmallTowerNoFixedClass : Prop := ForallLongBlocks fun _ _ Y X _ _ _ _ => ∀ W : OpenSubgroup Y.Q, ∃ O ≤ W.toSubgroup, IsOpen (O : Set Y.Q) ∧ ProPImageTransferCondition X O
def OfB2 : Prop := AffineActionFrame → RootTowerProperties → RelativeTowerConditionsStatement → ExistsPowerCoboundary ∧ SmallTowerExtensionStatement
theorem cyclicLogWordsPairRootsToZero_of_rootTowerProperties (b0 : B0) (tx : RootTowerProperties) (td : SmallLayersTwoFormsKillFloors) (db : ExistsSmallTowerNoFixedClass) (ll : LL) (rz : NoUniversalNormOfTwoForms) (hh : RelativeTowerConditionsStatement) (md : ExistsTowerHomologyModule) (rl : RootOrbitsPermuted) (la : LA) (j2 : J2) (lh : ExistsPowerCoboundary) (en : SmallTowerExtensionStatement) (g1 : G1) (g2 : G2) (g3 : G3) (um : FloorPairingModuleConclusion) : CyclicLogWordsPairRootsToZero := by
  rintro p _ Y τ s q u a b c d k - mx
  by_contra n
  have bk := b0 p Y τ s q u a b c d k mx n
  obtain ⟨t1, -, -, -, t5⟩ := tx p Y τ s q u a b c d k bk
  obtain ⟨W, h2⟩ := td p Y _ t1 t5
  obtain ⟨O, le, o, dg⟩ := db p Y τ s q u a b c d k bk W
  have dp := h2 O le o
  have nn := rz p Y τ s q u a b c d k bk O dp
  obtain ⟨σ, np, Γ, v, π, m⟩ := md p Y τ s q u a b c d k bk O dp nn
  obtain ⟨r, e, r1, r2⟩ := rl p Y τ s q u a b c d k bk O σ Γ v π dp nn m
  obtain ⟨h, hh'⟩ := lh p Y τ s q u a b c d k bk O σ Γ v π dp nn m (ll p Y _ O t1 o dg)
  have l1 := la p Y τ s q u a b c d k bk O σ Γ v π dp nn m r e r1
  have : CompactSpace O := isCompact_iff_compactSpace.1 (O.isClosed_of_isOpen o).isCompact
  have : MeasureValuedCocycles.Pf O := {}
  obtain ⟨g, gf⟩ := g1 p O _ σ dp.2.1 k r Γ h (fun j => π (e j)) hh' (hh p Y _ O t1 dp nn)
  exact en p Y τ s q u a b c d k bk O σ Γ v π dp nn m (um p O _ σ dp.2.1 k r Γ h _ hh' (g3 p O _ σ dp.2.1 k r Γ h _ hh' g gf (g2 p O _ σ dp.2.1 k r Γ h _ hh' g np r2 gf) l1.1
    (j2 p Y τ s q u a b c d k bk O σ Γ v π dp nn m r e r1)) l1.2) dg
end ProPGrothendieck.SO.A.B
