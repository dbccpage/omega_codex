import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Continuation.Statement
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.DualDefs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.ValueDefs
noncomputable section
namespace ArtinAllFields.EF.An
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Iwasawa Filter
open ArtinSoluble.L.Loc (Curve Model Z2)
open ArtinSoluble.L.Op (Witt)
open scoped MC
open MC (𝕆)
open Pat (OO ultraLimitHom)
variable {p n : ℕ} [Fact p.Prime] {D : Setting p} {𝔫 : Sh.Num D.K} {𝔨 : MC.GlobalChoices₂ D.B} {S : D.K.Lev} {W R C : Type}
  [CommRing W] [EF.IsScal p W] [Algebra ℤ_[p] W] [Algebra (Witt p) W] [CommRing R]

inductive IsKind (𝔬 : MC.FieldChoices 𝔨 𝔫) : Bool → MC.OperatorMeasure 𝔫 → Prop
  | std : IsKind 𝔬 false 𝔬.patchedTheta
  | dual : IsKind 𝔬 true 𝔬.patchedTheta.dual

open Classical in
def inP (v : D.B.PrimesAboveP D.K.K) : Bool := D.B.place v.emb ∈ D.E.P

variable (𝔣 : RankInduction₂.Frame W n S) (g : RankInduction₂.𝕋 (OO W) D.K n →+* R) (v : D.B.PrimesAboveP D.K.K) (dual : Bool)

def chars (i : Fin (n + 1)) (s : v.K.fixingSubgroup) : R := g <| 𝔣.ι <| ultraLimitHom _ fun _ =>
  (𝔣.y.δ (if inP v = dual then i.rev else i) (S.loc (D.B.place v.emb) (D.B.dec v.emb (cond dual s⁻¹ s).1))).1

def scalars : W →+* R := g.comp (MC.const W _)

variable [IsCNL R] [Algebra (Z2 p) R] [NormedField C] [NormedAlgebra ℂ_[p] C]

structure HasCrystallineWeights (h : Fin (n + 1) → ℤ) : Prop where
  anti : StrictAnti h
  gap : ∀ i j, h i + 1 ≠ h j
  eq : ∀ i s, HasDeg s.1 0 → chars 𝔣 g v dual i s = scalars g (algebraMap ℤ_[p] W (MC.fixingCyclotomicCharacter s ^ h i).1)

structure Consts (e : W →+* ℂ_[p]) : Prop where
  inj : Function.Injective e
  witt : ∀ a : Witt p, e (algebraMap _ W a) = a
  ok : ∀ (v : D.B.PrimesAboveP D.K.K) (a : NormalClosureIntegers v.K), ∃ b, e b = (a : PadicAlgCl p)
  z2 : ∀ (z : Z2 p) b, e b = (z : PadicAlgCl p) → scalars g b = algebraMap _ R z

def BanachAlgebraPoint.Fits (x : BanachAlgebraPoint p R C) (e : W →+* ℂ_[p]) : Prop := ∀ a, x.baseRingHom₂ (scalars g a) = algebraMap _ _ (e a)

end ArtinAllFields.EF.An
