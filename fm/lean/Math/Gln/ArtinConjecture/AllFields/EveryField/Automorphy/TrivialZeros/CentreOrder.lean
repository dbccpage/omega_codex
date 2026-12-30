import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.CentreOrder.Main
attribute [-instance] ArtinAllFields.GaloisLifts.Classicality₂.ClassicalControl.instFactPrimeCh
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TrivialZeros₂
open ArtinSoluble Gal RankInduction₂ Filter Topology
open ArtinSoluble.L (PField Chars Emb cmType)
open ArtinSoluble.L.Blk (weilToGalois recip)
open MC (𝕆)
open scoped Classical Matrix TensorProduct MC An
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {S : D.K.Lev} {C : Companions₂.CompleteFieldOverPadicComplex p} [CharZero C] [Algebra O C]
  {N : Num O C} {k : Kind O D} {u : DistinguishedWildPrimes D} {n : ℕ} {R : ArtinLocalAlgebra N.E.κ} {B : Bases O A} {𝔜 : Chain O A} {𝔈 : L.Loc.Curve p}
  [Fact (7 ≤ p)]
open Pat (OO)
variable {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [Algebra (L.Op.Witt p) W] [MC.Ints p W] [MC.Fits p W] [Algebra (OO W) C] {𝔨 : MC.GlobalChoices₂ D.B}
  {X : Rat.Ctx W A} {𝔬 : MC.FieldChoices 𝔨 X.𝔱.𝔫} {k : Kind (OO W) D} (H : Real C X 𝔬 k) (f : ∀ S, X.Ops (2 * D.b) S)
include H
local notation "ζ" => Rat.Ctx.zeta X (Companions₂.zetaOfOperator 𝔬 (Kind.dual k)) k f

theorem Real.centre (σ : Site (ζ).toKind u) : ∀ᶠ S in high A, ∃ Y : Set _, Y.Countable ∧ ∀ (N : Num (OO W) C) (P : Pt S N X.B), IsGen S X.B Y P.a →
    ∀ᶠ b in atTop, ∀ i (c : Test σ P i b), Nonempty (Centre ζ (𝔬.M σ.v) c 0 (P.a.comp (toK _ D Empty _))) :=
  (Lw.low H σ).mono fun _ => .imp fun _ => .imp_right fun h N P g => (h N P g).mono fun _ h i c => (h i c).centre H f

theorem Real.centre₂ (σ : Site (ζ).toKind u) : ∀ᶠ S in high A, ∃ Y : Set _, Y.Countable ∧ ∀ (N : Num (OO W) C) (P : Pt S N X.B) (y),
    IsGen S X.B Y P.a → IsGen S X.B Y y → y.comp (comps _ D _) = P.a.comp (comps _ D _) → ∀ (j : ℤ) (z'), 2 * D.h 0 + 2 ≤ (if k.dual then -j else j) →
    Linked (E := N.E) X.𝔜 S u j y (P.z.comp (toK _ D Empty _)) z' → ∀ᶠ b in atTop, ∀ i (c : Test σ P i b), Nonempty (Centre ζ (𝔬.M σ.v) c j z') :=
  (Lw.low₂ H σ).mono fun _ => .imp fun _ => .imp_right fun h N P y g g' e j z l L => (h N P y g g' e j z l L).mono fun _ h i c => (h i c).centre H f

end ArtinAllFields.EF.LocalAtP.TrivialZeros₂
