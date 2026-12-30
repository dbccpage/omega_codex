import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.ThetaDefs
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.Th
open ArtinSoluble hiding eps
open ArtinSoluble.CA IsLocalRing Filter
open Gal (frob)
open Pat (OO ultraLimitHom StageIndex₂ StageUltrafilter₃)
open ArtinSoluble.L.Op (Witt)
open ArtinAllFields.Cx (Af Pl IsClassFn IsLev unif)
open Sh (Oper)
variable {p n : ℕ} [hp : Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev}
  {𝔫 : Sh.Num F} {B : L.Base p} {𝔨 : GlobalChoices₂ B} (𝔬 : FieldChoices 𝔨 𝔫) (A : Type) [CommRing A] [Algebra ℤ_[p] A] [Algebra (Witt p) A]

def idelicThetaOperator (n : ℕ) (L M : Set (Pl 𝔫.K)) (U : (Af 𝔫.K)ˣ → Prop) (ℓ : LaurentRing₃ A →+ A) : Oper (n + 1) A 𝔫.X L := letI := 𝔬.alg; haveI := Fact.mk B.seven_le
  if h : Nonempty (𝔬.Cyc A) then Sh.Oper.of 𝔫.X L fun _ => EF.Op.coeff 𝔫.X M (h.some.1.ker 𝔫.X (n + 1)) (fun a => if U a then h.some.1.tame a else 0) ℓ _ else 0

theorem op_eq (L) (c : ThetaCoefficientIndex F) : 𝔬.raw.op A n L c = idelicThetaOperator 𝔬 A n L (𝔫.lev c.S 0) (fun a => 𝔫.limCl c.S (fun _ => a) / c.g ∈ c.U) (LaurentRing₃.coeff c.k) := rfl

structure Adm (L M : Set (Pl 𝔫.K)) (U : (Af 𝔫.K)ˣ → Prop) : Prop where
  lev : IsLev p L
  le : L ⊆ M
  fin : M.Finite
  X : 𝔫.lev 𝔬.X 0 ⊆ M
  cls : IsClassFn M U

def rd (s : PowerSeries (Witt p)) (k : ℤ) : LaurentRing₃ A →+ A := (LaurentRing₃.coeff k).comp (.mulLeft (algebraMap _ _ s))

theorem coeffReading_one (k) : rd (p := p) A 1 k = LaurentRing₃.coeff k := by ext; simp [rd]

def polar (n : ℕ) (L : Set (Pl 𝔫.K)) (e : ℕ) (k : ℤ) : Ideal (Oper (n + 1) A 𝔫.X L) := .span {Z | Z.Null ∨ ∃ M U s k', idelicThetaOperator 𝔬 A n L M U (rd (p := p) A s k') = Z ∧ Adm 𝔬 L M U ∧
  (∀ a b, U (a * b ^ p ^ e) ↔ U a) ∧ k' < k}

end ArtinAllFields.EF.MC.Th
