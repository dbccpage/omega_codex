import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.VanishingOrderDefs
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.ProductFormula.Main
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

theorem Real.isProd : ∀ᶠ S in high A, (ζ).IsProd S := TrivialZeroProductFormula.isProd X 𝔬 H.X_eq H.inp H.ctx.under f

end ArtinAllFields.EF.LocalAtP.TrivialZeros₂
