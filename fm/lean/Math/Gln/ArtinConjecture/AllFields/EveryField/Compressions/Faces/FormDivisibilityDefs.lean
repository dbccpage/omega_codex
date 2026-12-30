import Gln.ArtinConjecture.AllFields.EveryField.Compressions.Faces.Defs
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.FormDefs
noncomputable section
namespace ArtinAllFields.EF.Rat.CompressionFaces
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ LocalAtP Filter IsLocalRing
open Pat (OO)
open scoped Classical TensorProduct
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {n b b' m : ℕ} {S T : D.K.Lev} {X : Ctx W A}
  {𝔭 J : Ideal (PlainUniversalRingEmpty (OO W) D n)}
variable [Algebra (ArtinSoluble.L.Op.Witt p) W] (𝔷 : Purity₃.ZetaOperatorFamily X.𝔱)

def Factor {Q : Type} [CommRing Q] {k : ℕ} (x : PlainUniversalRingEmpty (OO W) D n →+* Q) (a : X.Ops k S → PlainUniversalRingEmpty (OO W) D n) (a' : X.OperatorForm n S) : Prop :=
  ∀ (B : Type) [CommRing B] [IsCNL B] (π : PlainUniversalRingEmpty (OO W) D n →+* B) (j : B →+* Q), IsLocalHom π → Function.Injective j → j.comp π = x →
    ∀ κ T, 𝔷.X κ ⊔ S ≤ T → 𝔷.Reg S κ T ⊥ → ∀ μ μ' : MC.𝔸 B T.LevelClassGroup, meas μ = π ∘ a ∘ coef k S 𝔷 κ T → meas μ' = π ∘ a' ∘ coef n S 𝔷 κ T → Divides j μ μ'

structure IsZetaOperatorOfKind (κ : 𝔷.Kind) (ζ : MC.OperatorMeasure X.𝔱.𝔫) (k : Kind (OO W) D) : Prop where
  alph : X.Z = fun n S => (𝔷.zetaAlphabet true S).set n
  curve : κ.1 ≠ none
  letter : ∀ n S T, X.letter n S ζ T = coef n S 𝔷 κ T
  lev : 𝔷.X κ = k.X
  dual : κ.2 = k.dual
  reg : ∀ᶠ S in high A, ∀ T, k.X ⊔ S ≤ T → Prim k T → 𝔷.Reg S κ T ⊥

end ArtinAllFields.EF.Rat.CompressionFaces
