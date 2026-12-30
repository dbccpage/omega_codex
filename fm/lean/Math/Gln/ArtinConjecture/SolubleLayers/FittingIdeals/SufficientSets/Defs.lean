import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.SufficientSets.DetectionDefs
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Points.Defs
namespace ArtinSoluble.R.Setting
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : SliceRing p D.d}

structure Layer.Sufficient (L : D.Layer) (y : D.Pt X) (Q : Finset D.Probe) : Prop where
  inU : D.MemOpenSet y
  splits : L.Splits Q
  simple : ∀ q ∈ Q, D.Simple y q
  detects : L.Detects (Iwasawa X.Λbar D.Γ) ((D.VΓ X).base y.asIdeal.ResidueField) (pPlaces p) Q
  detects_dual : L.Detects (Iwasawa X.Λbar D.Γ) ((D.VΓ X).dual.base y.asIdeal.ResidueField) (pPlaces p) Q

end ArtinSoluble.R.Setting
