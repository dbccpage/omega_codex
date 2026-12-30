import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.PairingCommuting

namespace ProPGrothendieck.SO.U
open ProPGrothendieck.IR ProPGrothendieck.VirtuallySolubleAction MvPowerSeries
open scoped MvPowerSeries.WithPiTopology Classical
def ExistsDualClass : Prop := ForallNondegenerateNodeGroups fun p _ Y G => ∃ I, IsIntersectionPairingFamily I ∧ ∀ (F U : Subgroup Y.Q) (h : ℕ) (y : U), IsVertexSubgroup G F → IsOpen (U : Set Y.Q) → y.1 ∈ F →
    ∃ D : U → (U → (SurfacePowerSeriesRing p h)) →ₗ[(SurfacePowerSeriesRing p h)] (SurfacePowerSeriesRing p h), (∀ W ≤ U, IsOpen (W : Set Y.Q) → y.1 ∈ W → ∀ g : U, g.1 ∈ W → D g (fun s => if s.1 ∈ W then 1 else 0) = C (I W y g)) ∧
      (∀ g r, (∀ J : Ideal (SurfacePowerSeriesRing p h), IsClosed (J : Set (SurfacePowerSeriesRing p h)) → (∀ s, r s ∈ J) → D g r ∈ J) ∧ ∀ d : (SurfacePowerSeriesRing p h) →+ (SurfacePowerSeriesRing p h), Continuous d → (∀ a b, d (C a * b) = C a * d b) → d (D g r) = D g (d ∘ r)) ∧
      (∀ r : U → U → (SurfacePowerSeriesRing p h), Continuous r.uncurry → (∀ g s, r g (s * y) = r g s) → Continuous fun g => D g (r g)) ∧ ∀ r, Continuous r → (∀ s, r (s * y) = r s) →
      ∀ g, (∀ g', D (g * g') r = D g r + D g' (r ∘ (g * ·))) ∧ (g.1 ∈ F → (∀ f : U, f.1 ∈ F → r f = 0) → D g r = 0)
def PrimitiveForms : Prop := ForallSurfaceGroups fun p _ Y => ∀ (U : Subgroup Y.Q) (l : U →* Multiplicative ℤ_[p]), IsOpen (U : Set Y.Q) → Continuous l → l ≠ 1 → ∃ (m : U →* Multiplicative ℤ_[p]) (a : ℤ_[p]), Continuous m ∧ a ≠ 0 ∧ (∀ s, (l s).toAdd = a * (m s).toAdd) ∧
    ∀ s : Pt p U, Continuous s → l.ker ≤ s.ker → ∃ κ : Multiplicative ℤ_[p] →* ℂ_[p], Continuous κ ∧ s = κ.comp m
end ProPGrothendieck.SO.U
