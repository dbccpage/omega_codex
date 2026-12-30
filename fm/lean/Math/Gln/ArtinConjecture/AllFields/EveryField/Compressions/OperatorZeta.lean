import Gln.ArtinConjecture.AllFields.EveryField.Compressions.FormDefs
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Statement
noncomputable section
namespace ArtinAllFields.EF.Rat
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ LocalAtP Filter IsLocalRing
open Pat (OO)
open scoped Classical TensorProduct
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {n b m : ℕ} {S : D.K.Lev}
variable [Algebra (ArtinSoluble.L.Op.Witt p) W]

def Ctx.Picks (X : Ctx W A) (f : X.Ops (2 * D.b) S) : Prop := ∀ m > 0, ∃ a : X.OperatorForm (2 * D.b) S, X.Free 0 m a ∧
  (Near (X.B.P 0 _ 0 S) fun E z => ∀ (R) (x : Tay E _ R), X.JetAt 0 m z x S →
    (∃ val, X.IsCompressionAtJet f x val) ∧ ∀ val, X.IsCompressionAtJet f x val → ∀ T ∈ X.polys _ S, val T = Ctx.value a x T) ∧
  ∃ u ∉ overK (X.B.P 0 (2 * D.b) 0 S), ∀ (Q : Type) [CommRing Q] [IsLocalRing Q] [IsArtinianRing Q] (x : PlainUniversalRingEmpty (OO W) D (2 * D.b) →+* Q), IsUnit (x u) →
    X.C _ 0 m S ≤ RingHom.ker x → ∃ val, IsComp X.𝔱 _ 0 S (X.Z _ S) (x.comp (plainDataHom (OO W) D _).toRingHom) val ∧ ∀ T ∈ X.polys _ S, x (a 1) * val T = x (a T)

def Ctx.zeta (X : Ctx W A) (𝔷 : MC.OperatorMeasure X.𝔱.𝔫) (k : Kind (OO W) D) (f : ∀ S, X.Ops (2 * D.b) S) : LocalAtP.OrdinaryEigenvalueData X.𝔜 where
  toKind := k
  ord S n T c := Classical.epsilon fun h : NormalisedHeckeRing X.𝔜 S n => h.1 = (X.𝔱.fr n S).theta (RankInduction₂.hecke (LocalAtP.sheet X.𝔜 S n)) (X.letter n S 𝔷 T c)
  Crit S _ _ x θ := ∃ val, X.IsCompressionAtJet (f S) x val ∧ ∀ T, θ T = val ∘ X.letter _ S 𝔷 T

end ArtinAllFields.EF.Rat
