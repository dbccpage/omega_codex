import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.ResidualForms
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.GaloisNumbers.Defs
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Reduction.Lines
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.SufficientSets.Basic
noncomputable section
namespace ArtinSoluble.L.LagrangianBundles.Tr
open Charts Function
open Rep (Chain Indep GModel LModel)
open ArtinSoluble.R.Red (marksK baseFieldRows)
attribute [local instance] R.Moduli.isCompleteNoetherianLocal_iwasawa
variable {p : ℕ} [Fact p.Prime] {D : R.Setting p} {X : R.SliceRing p D.d} [X.Principal] {B : D.Layer} {Q Q' : Finset D.Probe} {S : Set (Place p)}
  {κ A : Type} [Field κ] [Algebra (Iwasawa X.Λbar D.Γ) κ] [CommRing A] [Algebra (Iwasawa X.Λbar D.Γ) A] {ι : Type}

variable (D) in
abbrev rK : ℕ := Rep.half D.K (ZMod p)

variable (B S) in
structure Adm : Prop where
  anti : B.IsAnticyclotomic₂
  level : IsLevel D.K S
  R : D.R ⊆ S
  tame : (S \ pPlaces p).Nonempty
  good : ∀ w ∈ S \ pPlaces p, D.Good w
  unram : UnramOutside D.K B.U S

variable (X) (η : B.Gal →* A)

def rep : MatRep D.K.toSubgroup (ZMod p) A := ((D.VΓ X).base A).twist (η.toHomUnits.comp B.toGal)

variable (S Q) in
abbrev Mod := LModel (Iwasawa X.Λbar D.Γ) (rep X η) S (marksK Q)

variable (S Q) in
def sp (c : ι → Chain D.K A (ZMod p)) : Submodule A (Q ⊕ Q → A) :=
  ((rep X η).cocycles (Iwasawa X.Λbar D.Γ) (S ∪ Lines.primes D.K (marksK Q)) ⊓ ⨅ i, LinearMap.ker (Rep.Point.ev (c i))).map
    (Lines.sf D.K.toSubgroup (marksK Q) (baseFieldRows A Q))

def eul {K : Subgroup (𝔾 p)} (ρ : MatRep K (ZMod p) A) (Z : Set (Place p)) : A :=
  ∏ᶠ (v : MulAction.orbitRel.Quotient K (Place p)) (_ : v.out ∈ Z), (1 - ρ (Lines.inK K (Classical.epsilon (v.out.IsFrob K)))).det

variable {X} in
def Prim [Fintype ι] [DecidableEq ι] (y : D.Pt X) (r : ℕ) (w : Pair ι κ) : Prop :=
  ∃ Y, Fits r Y ∧ (∀ a, RegAt y (tensor w Y a)) ∧ ∃ a, UnitAt y (tensor w Y a)

end ArtinSoluble.L.LagrangianBundles.Tr
