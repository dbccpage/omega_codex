import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Selmer.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Points.BoundaryRing
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.FittingIdeals.QuotientDefs
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Divisibility.FittingIdeal
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.MainRepresentation.OfComplexes
noncomputable section
namespace ArtinSoluble.L.Rep
open R IsLocalRing
variable {p : ℕ} [Fact p.Prime] {D : R.Setting p} {X : Slice D} [X.Principal] (Y : SelmerModules X)

def rk (D : R.Setting p) : ℕ := p * (D.K.toSubgroup.index / 2)

def SelmerModules.rels (w : Bool) (L : D.Layer) (Q : Finset D.Probe) (m : ℕ) {C : Type} [CommRing C] [Algebra (Iwasawa X.Λ D.Γ) C]
    (η : D.GK →* Cˣ) : Submodule C (Q → C) :=
  letI := Fintype.ofFinite (D.GK ⧸ L.sub)
  .span C {v | ∃ x, R.Divides.Annihilates (Y.W w) L.sub Q m x ∧ v = fun q => ∑ g, x (.inr q) g • (η g.out : C)}

variable {D : ArtinSoluble.L.Setting p} {X : Slice D.toR} [X.Principal] (Y : SelmerModules X)

def Covered (y : D.Pt X.toSliceRing) : Prop := y.asIdeal.height ≤ 4 ∨ y = under (exists_linePoint X).choose

structure SelmerModules.Lift extends R.Main.LocalExt (Iwasawa X.Λ D.Γ) where
  V : MatRep D.GK (ZMod p) A
  isLift : R.Main.IsLift D.toR (maximalIdeal A) V
  lam : Y.relabel.lam = 1
  P : Type
  [ringP : CommRing P]
  toP : A →+* P
  sep : ∀ a : A, a ≠ 0 → ∃ μ : P →+ Iwasawa X.Λ D.Γ, (∀ r z, μ (toP (algebraMap _ A r) * z) = r * μ z) ∧ μ (toP a) ≠ 0
  realises : ∀ {S}, D.IsGoodModulus S → D.CStable S → ∀ {L : D.Layer}, L.Admissible X.n → UnramOutside D.K L.U S →
    ∀ {y : D.Pt X.toSliceRing} {Q}, Covered y → L.Sufficient y Q →
    ∀ (C : Type) [CommRing C] [Algebra (Iwasawa X.Λ D.Γ) C] [Algebra A C] [IsScalarTower (Iwasawa X.Λ D.Γ) A C],
    (∃ f : P →+* C, f.comp toP = algebraMap A C) → ∀ m, algebraMap _ C ((X.reduction D.Γ).u ^ m) = 0 →
    (∀ t, (X.reduction D.Γ).π t ∉ y.asIdeal → IsUnit (algebraMap _ C t)) →
    ∀ η : D.GK →* Cˣ, (∀ g ∈ L.sub, η g = 1) →
    Realises A ((V.base C).twist η) S (Y.rels true L Q m η) (Y.rels false L Q m η)

attribute [instance] SelmerModules.Lift.ringP

end ArtinSoluble.L.Rep
