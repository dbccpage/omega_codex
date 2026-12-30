import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.ThetaDefs
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Duality.CharacterTwist
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC
open ArtinSoluble hiding eps
open ArtinSoluble.CA IsLocalRing Filter RankInduction₂
open Gal (frob wildLev Wild GPt)
open Pat (OO ultraLimitHom StageIndex₂ StageUltrafilter₃)
open ArtinSoluble.L.Op (Witt)
open CategoryTheory Ch _root_.ArtinAllFields.Cx
variable {p n : ℕ} [Fact p.Prime] {K R M : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup M] [Module R M] (X : Side p K)
  {L : Set (Pl K)}

variable {X}

abbrev dualOp (T : Sh.Oper (n + 1) R X L) : Sh.Oper (n + 1) R X L := Sh.Oper.flip T

def OperatorMeasure.dual {E : ImagQuad p} {F : Fld E} {𝔫 : Sh.Num F} (𝔷 : OperatorMeasure 𝔫) : OperatorMeasure 𝔫 := ⟨𝔷.X, fun R _ _ _ n L c => dualOp (𝔷.op R n L c)⟩

def dualRep {G ι : Type} [Group G] [Fintype ι] [DecidableEq ι] (x : MatRep G ι R) : MatRep G ι R where
  toFun g := (x g⁻¹).transpose
  map_one' := by simp
  map_mul' := by simp

end ArtinAllFields.EF.MC
