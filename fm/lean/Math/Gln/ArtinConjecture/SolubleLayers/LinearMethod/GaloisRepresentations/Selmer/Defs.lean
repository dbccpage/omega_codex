import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Layers.Main
noncomputable section
namespace ArtinSoluble.L.Rep
open R R.Layers
variable {p : ℕ} [Fact p.Prime] {D : R.Setting p} (X : Slice D) [X.Principal]

structure SelmerModules where
  mod : Bool → SafeModules D (X.O (⊥ : D.Pt X.toSliceRing))
  le : ∀ L Q, (mod false).mod L Q ≤ (mod true).mod L Q
  atlas : ∀ w {B : D.Layer} {Q y} (h : X.SafeAt B Q y), B.IsAnticyclotomic₂ → B.Clean X.n ∨ D.R ⊆ Cube.harmlessSet y →
    B.Sufficient y Q → ∃ Z, Atlas y B Q h.site (mod w).family Z
  relabel : Relabel D
  lam_ne : relabel.lam ≠ -1
  truth : ∀ w {B : D.Layer} {Q}, B.IsAnticyclotomic₂ → B.Sufficient (⊥ : D.Pt X.toSliceRing) Q →
    (fun v => relabel.equiv B Q _ ((X.reduction D.Γ).red ⊥ ∘ v)) '' (mod w).mod B Q =
      B.selmerBundle X.toSliceRing Q (Localization.AtPrime (⊥ : D.Pt X.toSliceRing).asIdeal) (cond w ∅ (pPlaces p))

variable {X} in
def SelmerModules.W (C : SelmerModules X) (w : Bool) : Bundle (algebraMap X.Λ (Iwasawa X.Λ D.Γ) X.u) D.Probe D.GK := (C.mod w).family.bundle _

end ArtinSoluble.L.Rep
