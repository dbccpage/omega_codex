import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.CohomologyStatements


noncomputable section

namespace ProPGrothendieck.IR
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix MvPowerSeries
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open scoped MvPowerSeries.WithPiTopology

def ForallSurfaceGroupAutomorphismsAtEveryPrime (T : ∀ (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q], Subgroup (MulAut Q) → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] g (a b : Fin g → Q) (G : Subgroup (MulAut Q)), 2 ≤ p → ProP p Q → IsProPSurfaceGroup p a b → MulAut.conj.range ≤ G →
  (∀ k ∈ G, Continuous k ∧ ∀ l m : Q →* Multiplicative ℤ_[p], Continuous l → Continuous m → om p (k ∘ a) (k ∘ b) l m = om p a b l m) → T p Q G

def ForallSurfaceLayerAtEveryPrime (T : ∀ (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q] (_ : Set (Q → Q)) (O : Subgroup Q) (h : ℕ), (Fin h ⊕ Fin h → O) → (O →* SurfacePowerSeriesRing p h) → Prop) : Prop :=
  ForallSurfaceGroupAutomorphismsAtEveryPrime fun p _ Q _ _ _ G => ∀ O h x χ, IsOpenCharacteristicSubgroup O → IsUniversalSurfaceCharacter x χ → T p Q ((↑) '' (G : Set (MulAut Q))) O h x χ

def FXAtEveryPrime : Prop := ForallSurfaceLayerAtEveryPrime fun p _ _ _ _ _ O h x χ => (∀ y, ∃ α, IsSurfaceFoxVector x χ y α ∧ ∑ i, α i * X i = χ y - 1) ∧ (∀ (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] (ev : SurfacePowerSeriesRing p h →+* R), Continuous ev →
  ∀ w, mu (ev ∘ X) w = 0 ↔ ∃ c ∈ ContinuousTwistedCocycles (ev.toMonoidHom.comp χ), c ∘ x = w) ∧ (∀ ψ : O →* DualNumber ℂ_[p], Continuous ψ → ∃ ev : SurfacePowerSeriesRing p h →+* _, Continuous ev ∧ ev.toMonoidHom.comp χ = ψ) ∧
  ∀ (I : Type) [Finite I] (ψ : O →* MvPowerSeries I ℤ_[p]), Continuous ψ → (∀ y, constantCoeff (ψ y) = 1) → ∃! ev : SurfacePowerSeriesRing p h →+* _, Continuous ev ∧ ev.toMonoidHom.comp χ = ψ

end ProPGrothendieck.IR
