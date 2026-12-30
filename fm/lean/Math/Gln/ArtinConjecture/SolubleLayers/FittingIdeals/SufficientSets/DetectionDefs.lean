import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.BasicData.Basic
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.SelmerBundles.Defs
namespace ArtinSoluble.R.Setting.Layer
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {R : Type} [CommRing R]

abbrev Detects (L : D.Layer) (A : Type) [CommRing A] [Algebra A R] (ρ : MatRep D.GK (ZMod p) R) (S : Set (Place p))
    (Q : Finset D.Probe) : Prop :=
  (ρ.res (L := L.U.toSubgroup) L.le_K).Detects A S (fun w : L.Places Q => L.marked w.1 w.2) fun w => ρ (L.lift w.2)⁻¹ 0

end ArtinSoluble.R.Setting.Layer
