import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeQuotientStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.JumpDivisors
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.Regularity

noncomputable section
namespace ProPGrothendieck.SO.U
open ProPGrothendieck.VirtuallySolubleAction (HoldsForPowersOnAllLayers FiniteOrderCharacters₂ Pt Fa HoldsOffThinSet HoldsOffThinSubset HoldsAtGeneralFiniteOrderPoints IsPrimeDivisorOfDisc sat pq pp IsPersistentOfRank ProjectorPolarDivisors J2 J4 J5 rs)
open ProPGrothendieck.IR (ContinuousTwistedCocycles TwistedCoboundaries)
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
section
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} (G : Subgroup (MulAut Y.Q)) (F U : Subgroup Y.Q)
def PairingVanishesOn (a b : Y.Q) : Prop := a ∈ U → ∀ (m : b ∈ U) l, IsPairingDual U a l → l ⟨b, m⟩ = 1
def Og (a b : Y.Q) : Prop := ∀ O, IsOpenCharacteristicSubgroup O → ∀ g (n : ℕ), PairingVanishesOn O (a ^ n) (g * b ^ n * g⁻¹)
def IsVertexSubgroup : Prop := ∃ S ≤ G, (S ⊔ In Y).relIndex G ≠ 0 ∧ (∀ y, y ∈ F ↔ (MulAction.orbit S y).Finite) ∧ ∃ a ∈ F, ∃ b ∈ F, ¬ Commute a b
def Kf : Fa p U := fun ψ => .span _ {c | c ∈ ContinuousTwistedCocycles ψ ∧ ∃ s, ∀ y : U, y.1 ∈ F → c y = s * (ψ y - 1)}
def VertexPerpFamily : Fa p U := pp (sat (Kf F U))
def VertexKilledCocycles : Fa p U := fun ψ => ContinuousTwistedCocycles ψ ⊓ ⨅ F, ⨅ _ : IsVertexSubgroup G F, Kf F U ψ
def VertexKilledPerp : Fa p U := pp (sat (VertexKilledCocycles G U))
variable {U} in
def rk (ψ : Pt p U) : ℕ := Module.finrank ℂ_[p] ((⨅ χ, ⨅ _ : χ * ψ = 1, pq ψ (VertexKilledCocycles G U χ)).map (VertexKilledCocycles G U ψ).mkQ)
def RankJumpSets : Set (Set (Pt p U)) := {S | IsPrimeDivisorOfDisc S ∧ HoldsOffThinSubset S fun ψ => HoldsOffThinSet fun χ : Pt p U => rk G ψ < rk G χ}
def VertexPerpPointSets : Set (Set (Pt p U)) := {S | ∃ F, IsVertexSubgroup G F ∧ S ∈ ProjectorPolarDivisors (VertexPerpFamily F U)}
def IsLargeOn₂ : Prop := ∃ (y : Fin 3 → U) (l : Fin 3 → U →* Multiplicative ℤ_[p]), (∀ i, (y i).1 ∈ F ∧ Continuous (l i)) ∧ (Matrix.of fun i j => (l i (y j)).toAdd).det ≠ 0
def Lo : Prop := IsOpenCharacteristicSubgroup U ∧ (∃ m, IsPersistentOfRank (In Y) U (VertexKilledPerp G) m) ∧ ∀ O ≤ U, IsOpen (O : Set Y.Q) → ∀ F, IsVertexSubgroup G F → IsLargeOn₂ F O ∧ ¬ VertexPerpFamily F O ≤ pp (VertexPerpFamily F O) ∧ ∃ F', IsVertexSubgroup G F' ∧ ∀ q ∈ O, F' ≠ F.map (MulAut.conj q).toMonoidHom
def GenericallyNondegeneratePerp : Prop := ∀ O ≤ U, IsOpen (O : Set Y.Q) → HoldsOffThinSet fun ψ => VertexKilledPerp G O ψ ⊓ pp (VertexKilledPerp G O) ψ = TwistedCoboundaries ψ
end
def OrthogonalFamiliesFinite : Prop := ForallSurfaceGroups fun _ _ Y => ∀ S : Set Y.Q, (∀ a ∈ S, ∀ b ∈ S, Og a b) → ∃ T : Finset Y.Q, ∀ a ∈ S, ∃ t ∈ T, ∃ q, q * a * q⁻¹ ∈ (Subgroup.zpowers t).topologicalClosure
def ExponentFiniteWithMultiplier : Prop := ForallSurfaceGroups fun p _ Y => ∀ (k : MulAut Y.Q) (u v : ℤ_[p]ˣ) (c : Multiplicative ℤ_[p] →* Y.Q), HasMultiplier₂ k u → Continuous c → c ≠ 1 → k (c (.ofAdd 1)) = c (.ofAdd v) → IsOfFinOrder u → IsOfFinOrder v
def K0 : Prop := ForallSurfaceGroups fun p _ Y => ∀ (F U : Subgroup Y.Q), IsOpen (U : Set Y.Q) → HoldsOffThinSet (fun ψ => sat (Kf F U) ψ = Kf F U ψ) ∧ ∀ ψ χ : Pt p U, Continuous ψ → χ * ψ = 1 → ¬ F.subgroupOf U ≤ ψ.ker → sat (Kf F U) ψ ≤ Kf F U ψ ∧ pq ψ (Kf F U χ) ≤ VertexPerpFamily F U ψ
def ForallInfiniteOuterGroups (T : ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p), Subgroup (MulAut Y.Q) → Prop) : Prop := ForallSurfaceGroups fun p _ Y => ∀ G, IsCompactOverInner G → (In Y).relIndex G = 0 → (∀ k ∈ G, ∀ u, HasMultiplier₂ k u → IsOfFinOrder u) → T p Y G
def V1 : Prop := ForallInfiniteOuterGroups fun p _ Y G => ∀ (U : Subgroup Y.Q) a b, IsOpen (U : Set Y.Q) → HoldsForPowersOnAllLayers p G a → HoldsForPowersOnAllLayers p G b → ¬ PairingVanishesOn U a b → ∃ g ∈ U, ∃ F, IsVertexSubgroup G F ∧ a ∈ F ∧ g * b * g⁻¹ ∈ F ∧
  ∀ O', IsOpenCharacteristicSubgroup O' → ∃ O ≤ O', ∃ n : ℕ, IsOpenCharacteristicSubgroup O ∧ ¬ PairingVanishesOn O (a ^ n) (g * b ^ n * g⁻¹)
def ForallNondegenerateNodeGroups (T : ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p), Subgroup (MulAut Y.Q) → Prop) : Prop := ForallInfiniteOuterGroups fun p _ Y G => (∀ a, HoldsForPowersOnAllLayers p G a → ∃ b, HoldsForPowersOnAllLayers p G b ∧ ¬ Og a b) → T p Y G
def V2 : Prop := ForallNondegenerateNodeGroups fun _ _ _ G => ∀ F F', IsVertexSubgroup G F → IsVertexSubgroup G F' → F ⊓ F' ≠ ⊥ → F = F'
def V3 : Prop := ForallNondegenerateNodeGroups fun _ _ Y G => ∀ F F' (U : Subgroup Y.Q), IsVertexSubgroup G F → IsVertexSubgroup G F' → IsOpen (U : Set Y.Q) → Subgroup.normalizer (F : Set Y.Q) = F ∧ ((∀ q ∈ U, F' ≠ F.map (MulAut.conj q).toMonoidHom) →
  (∀ a ∈ F, ∀ b ∈ F', PairingVanishesOn U a b) ∧ VertexPerpFamily F U ≤ sat (Kf F' U))
def V4 : Prop := ForallNondegenerateNodeGroups fun _ _ Y G => (∃ T : Finset (Subgroup Y.Q), ∀ F, IsVertexSubgroup G F → ∃ q, F.map (MulAut.conj q).toMonoidHom ∈ T) ∧ ∃ U, Lo G U
def ForallNodeGroupLayers (T : ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p), Subgroup (MulAut Y.Q) → Subgroup Y.Q → Prop) : Prop := ForallNondegenerateNodeGroups fun p _ Y G => ∀ U, Lo G U → T p Y G U
def X0 : Prop := ForallNodeGroupLayers fun _ _ _ G U => ∃ U' ≤ U, Lo G U' ∧ GenericallyNondegeneratePerp G U'
def ForallNondegenerateOpen (T : ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p), Subgroup (MulAut Y.Q) → Subgroup Y.Q → Prop) : Prop := ForallNodeGroupLayers fun p _ Y G U₀ => GenericallyNondegeneratePerp G U₀ → ∀ U ≤ U₀, IsOpen (U : Set Y.Q) → T p Y G U
def G1 : Prop := ForallNondegenerateOpen fun p _ _ G U => ∀ F, IsVertexSubgroup G F → ∀ S ∈ ProjectorPolarDivisors (VertexPerpFamily F U), ∀ s : Pt p U, Continuous s → F.subgroupOf U ≤ s.ker → ∀ ψ ∈ S, ψ * s ∈ S
def G2 : Prop := ForallNondegenerateOpen fun p _ _ G U => ∀ F, IsVertexSubgroup G F → ∀ S ∈ ProjectorPolarDivisors (VertexPerpFamily F U), ∀ (y : U) l, y.1 ∈ F → IsPairingDual U y l → (∀ ψ ∈ S, ψ y = 1) ∨ ∀ s : Pt p U, Continuous s → l.ker ≤ s.ker → ∀ ψ ∈ S, ψ * s ∈ S
def E1 : Prop := ForallNondegenerateOpen fun _ _ _ G U => (RankJumpSets G U).Finite ∧ VertexPerpPointSets G U ⊆ RankJumpSets G U ∧ J2 U (RankJumpSets G)
def E4 : Prop := ForallNondegenerateOpen fun _ _ _ G U => J4 U (VertexPerpPointSets G) ∧ ∀ F, IsVertexSubgroup G F → HoldsOffThinSet fun ψ => VertexPerpFamily F U ψ ⊓ pp (VertexPerpFamily F U) ψ = TwistedCoboundaries ψ ∧ VertexPerpFamily F U ψ ≠ TwistedCoboundaries ψ ∧ VertexPerpFamily F U ψ ≠ ContinuousTwistedCocycles ψ
def E5 : Prop := ForallNondegenerateOpen fun _ _ _ G U => J5 U (VertexPerpPointSets G)
def OfF : Prop := VirtuallySolubleAction.SectionsFoxVectorsFibres ∧ VirtuallySolubleAction.PrimitivesFromValuesAndPairing ∧ VirtuallySolubleAction.SaturatedFamilies₂ ∧ VirtuallySolubleAction.BoundedFunctionRingProperties ∧ VirtuallySolubleAction.RisingFamiliesPersist ∧ DualsAreNorms → K0 ∧ (VirtuallySolubleAction.FiniteOrbitOfAllLayers → ExponentFiniteWithMultiplier → V1) ∧ (K0 → V1 → V2 ∧ (V2 → V3 ∧ (V3 → (VirtuallySolubleAction.RanksWithAlgebraicConstants → V4) ∧ (V4 → (VirtuallySolubleAction.CharacterFamilyRegularity → VirtuallySolubleAction.KoszulExactAtEnds → VirtuallySolubleAction.TensorExtensionFoxMatrices → VirtuallySolubleAction.ExpansionsAndFreeLinesDense → X0) ∧ G1 ∧ G2 ∧ E1 ∧ E4 ∧ (G1 → G2 → E4 → E5))))) ∧
  (OrthogonalFamiliesFinite → V1 → V4 → X0 → E1 → E4 → E5 → VirtuallySolubleAction.NoIdempotentAtTrivialCharacter → VirtuallySolubleAction.TranslateCount → NormalSubgroupNodeGivesNode)
end ProPGrothendieck.SO.U
