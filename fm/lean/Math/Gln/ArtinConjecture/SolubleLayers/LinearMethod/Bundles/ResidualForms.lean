import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.LiftableForms
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Reduction.Defs
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.SufficientSets.Defs
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Cube.LayersAtPoint
noncomputable section
namespace ArtinSoluble.L.LagrangianBundles
open Charts

variable {p : ℕ} [Fact p.Prime] {D : R.Setting p} {X : R.SliceRing p D.d} {κ : Type} [Field κ] [Algebra (Iwasawa X.Λbar D.Γ) κ]

def RegAt (y : D.Pt X) (x : κ) : Prop := ∃ b ∉ y.asIdeal, ∃ a : Iwasawa X.Λbar D.Γ, algebraMap _ κ b * x = algebraMap _ κ a
def UnitAt (y : D.Pt X) (x : κ) : Prop := ∃ b ∉ y.asIdeal, ∃ a ∉ y.asIdeal, algebraMap _ κ b * x = algebraMap _ κ a

variable (X) in
abbrev trueFlag (B : D.Layer) (Q : Finset D.Probe) (A : Type) [CommRing A] [Algebra (Iwasawa X.Λbar D.Γ) A] (b : Bool) :=
  B.selmerBundle X Q A (cond b ∅ (pPlaces p))

variable (X) in
structure IsTrue (B : D.Layer) (Q : Finset D.Probe) (F : Forms D κ) (w : Lifts D κ) : Prop where
  solves : Solves B Q ⟨fun L Q t J => w L Q t (sel J), F.blk⟩ 1 w
  flag : ∀ b, flag (w B Q) b = trueFlag X B Q κ b
  block : ∀ t (A : Type) [CommRing A] (f : κ →+* A) η, HasBlock 1 (F.blk B Q t) (space (w B Q t)) f η
  blk_ne : ∀ t (η : B.Gal →* κ), ∃ J, ∑ g, F.blk B Q t J g * η g ≠ 0
  ne_zero : ∀ t, ∀ Q' ⊆ Q, B.Sufficient (⊥ : D.Pt X) Q' →
    ∃ x : Q → κ, (∀ q, q.1 ∉ Q' → x q = 0) ∧ ∑ J, F.lay B Q t J * ∏ z ∈ J, x z.1 ≠ 0
  scale : ∀ t (x : Q → κ), ∑ J, w B Q t (sel J) * ∏ z ∈ J, x z.1 = ∑ J, F.lay B Q t J * ∏ z ∈ J, x z.1

variable (X) in
structure Residual (n : ℕ) (F : Forms D κ) : Prop where
  kida : ∀ {B L : D.Layer} {Q} {y : D.Pt X}, B.IsAnticyclotomic₂ → B.Clean n ∨ D.R ⊆ R.Cube.harmlessSet y → B.Sufficient y Q →
    ∀ h : L ∈ R.Cube.layers B Q (R.Cube.harmlessSet y), L.Safe → ∃ b : Bool → κ, UnitAt y (b true * b false) ∧
      ∀ t J, F.lay L Q t {z | under h.1 z ∈ J} = b t * F.lay B Q t J ^ Nat.card (R.Setting.Layer.res h.1).ker
  truth : ∃ w, (∀ {B : D.Layer} {Q}, B.IsAnticyclotomic₂ → B.Sufficient (⊥ : D.Pt X) Q → IsTrue X B Q F w) ∧
    ∀ {B : D.Layer} {Q} {y : D.Pt X}, B.IsAnticyclotomic₂ → B.Clean n ∨ D.R ⊆ R.Cube.harmlessSet y → B.Sufficient y Q →
      ∃ Y, Fits B.r Y ∧ (∀ a, RegAt y (tensor (w B Q) Y a)) ∧ ∃ a, UnitAt y (tensor (w B Q) Y a)

end ArtinSoluble.L.LagrangianBundles
