import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.MeasureSystemDefs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Complexes
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedField
import Gln.ArtinConjecture.AllFields.EveryField.Operators.ThetaDefs
import Gln.ArtinConjecture.AllFields.EveryField.Operators.LocalMeasure.WittCoefficients
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Theta.Constant
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.RankOneChains.Defs
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC
open ArtinSoluble hiding eps
open ArtinSoluble.CA IsLocalRing Filter RankInduction₂
open Gal (frob wildLev Wild GPt)
open Pat (OO ultraLimitHom StageIndex₂ StageUltrafilter₃)
open ArtinSoluble.L.Op (Witt)
open ArtinAllFields.Cx (Af Pl)
open ArtinSoluble.L.Loc (Curve Model)
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {W R : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [Algebra (Witt p) W]
  [CommRing R] [IsCNL R] {S : F.Lev} (B : L.Base p) (𝔫 : Sh.Num F)

variable (F) in
structure ThetaCoefficientIndex where
  S : F.Lev
  U : OpenSubgroup S.LevelClassGroup
  g : S.LevelClassGroup
  k : ℤ

def ThetaCoefficientIndex.of (c : ThetaCoefficientIndex F) (θ : Sys F R) : R := co (θ c.S) c.U c.g c.k
def ThetaCoefficientIndex.Mem (c : ThetaCoefficientIndex F) (g : 𝔾 p) : Prop := cl F.G c.S.set g / c.g ∈ c.U
structure ThetaCoefficientIndex.Terms (c : ThetaCoefficientIndex F) (c' : ℕ → ThetaCoefficientIndex F) : Prop where
  stages : Stages c.S (c' · |>.S)
  k : ∀ m, (c' m).k = c.k
  mem : ∀ s, c.Mem (ofSeq p s) ↔ ∀ᶠ m in NatHyperfilter, (c' m).Mem (ofAbsGaloisRat p (s m))

structure OperatorMeasure where
  X : F.Lev
  op : ∀ (R : Type) [CommRing R] [Algebra ℤ_[p] R] [Algebra (Witt p) R] (n : ℕ) (L : Set (Pl 𝔫.K)), ThetaCoefficientIndex F → Sh.Oper (n + 1) R 𝔫.X L

namespace OperatorMeasure
variable {𝔫} (𝔷 : OperatorMeasure 𝔫) (𝔣 : Frame W n S)
variable (S) in
def IsSeq (c : ℕ → ThetaCoefficientIndex F) : Prop := ∀ᶠ m in NatHyperfilter, Mod 𝔷.X (c m).S ∧ 𝔫.lev S m ⊆ 𝔫.lev (c m).S 0
def seq (c : ℕ → ThetaCoefficientIndex F) : 𝔣.Ops 𝔫 := fun i => 𝔷.op _ n _ (c i.2)
def IsSys (θ : 𝔣.Ops 𝔫 → R) (Θ : Sys F R) : Prop := ∀ (c : ThetaCoefficientIndex F) c', 𝔷.X ⊔ S ≤ c.S → c.Terms c' → c.of Θ = θ (𝔷.seq 𝔣 c')

def IsEig [Algebra ℤ_[p] R] [Algebra (Witt p) R] {Q : F.Lev} (δ : Fin (n + 1) → Q.H →* Rˣ) (x : MatRep F.G (Fin (n + 1)) R) (Θ : Sys F R) : Prop :=
  ∃ d : ℤ, |d| ≤ F.d * (n + 1) ^ 2 ∧ ∀ j, ∃ y : Vec (Sh.functionChainComplex 𝔫.X (𝔫.lev Q 0) (𝔫.X.principalSeriesAt (Sh.TruncatedStageRing R j) (𝔫.lev Q 0) fun i =>
    (Units.map (algebraMap R (Sh.TruncatedStageRing R j)).toMonoidHom).comp ((δ i).comp ((𝔫.lim Q).comp (Pi.constMonoidHom ℕ _)))) ∅) d,
    ∀ (w : List ({v : F.Prime // v.place.IsFixed ∧ v ∉ Q.primes} × ℕ)) (c : Option (ThetaCoefficientIndex F)), (∀ a ∈ c, Mod (𝔷.X ⊔ Q) a.S) →
      y.val (((w.map fun a : Subtype _ × ℕ => Sh.Oper.hecke (N := n + 1) (R := Sh.TruncatedStageRing R j) 𝔫.X (𝔫.lev Q 0) (𝔫.pl a.1.1 0) a.2).prod * c.elim 1 (𝔷.op (Sh.TruncatedStageRing R j) n _)).on _ _) =
        algebraMap R _ ((w.map fun a => (x (frob a.1.1)).charpolyRev.coeff a.2).prod * c.elim 1 (·.of Θ))
end OperatorMeasure

variable (p) in
class Fits (O : Type) [CommRing O] [IsCNL O] [Ints p O] [Algebra (Witt p) O] : Prop where
  e_witt : ∀ w : Witt p, Ints.e (algebraMap _ O w) = (w : ℂ_[p])

variable (W R) in
def const [Algebra (OO W) R] : W →+* R := (algebraMap (OO W) R).comp ((ultraLimitHom W).comp (Pi.constRingHom _ _))

scoped instance instNumberFieldSubtypeQbMemIntermediateFieldIsRationalInFrame₀_oRD : NumberField B.F₀ := {}
scoped instance instIsCNLSubtypePadicComplexMemSubringWitt : IsCNL (Witt p) := {}

structure GlobalChoices₂ where
  𝔈 : Curve p
  Q : L.Op.Quad p B.F₀ 𝔈
  σ_eq : ∀ x, Q.σ x = Qb.toC x.1
  j_eq : ∀ z, (Q.j z : ℂ_[p]) = B.ι z
  s : Bool
  (j l : ℕ)
  prime : j.Prime ∧ l.Prime
  ne : [p, j, l].Nodup

variable {B} in
structure FieldChoices (𝔨 : GlobalChoices₂ B) (𝔫 : Sh.Num F) where
  [alg : Algebra B.F₀ 𝔫.fld]
  coe_alg : ∀ x, (algebraMap B.F₀ 𝔫.fld x).1 = x.1
  M : ∀ v : B.PrimesAboveP F.K, Model 𝔨.𝔈 v.K
  𝔰 : EF.Op.Stage 𝔨.Q 𝔫.fld M
  π_eq : ∀ v (x : 𝔫.fld), (𝔰.X.π v (algebraMap 𝔫.fld _ x) : PadicAlgCl p) = B.j (toAbsoluteGalois p v.emb x.1)
  s_eq : 𝔰.s = 𝔨.s
  j_eq : 𝔰.j = 𝔨.j
  X : F.Lev
  mem_X : ∀ w, w ∈ X ↔ ∃ q ∈ [p, 𝔨.j, 𝔨.l], w.char = .const q

def LaurentRing₃ (A : Type) [CommRing A] : Type := LaurentSeries A

section
variable (A : Type) [CommRing A] [Algebra ℤ_[p] A] [Algebra (Witt p) A]
instance : CommRing (LaurentRing₃ A) := inferInstanceAs (CommRing (LaurentSeries A))
instance : Algebra (PowerSeries (Witt p)) (LaurentRing₃ A) := ((HahnSeries.ofPowerSeries ℤ A).comp (PowerSeries.map (algebraMap (Witt p) A))).toAlgebra
instance : Algebra ℤ_[p] (LaurentRing₃ A) := ((HahnSeries.C (Γ := ℤ)).comp (algebraMap ℤ_[p] A)).toAlgebra
variable {A} in
def LaurentRing₃.coeff (k : ℤ) : LaurentRing₃ A →+ A := HahnSeries.coeff.addMonoidHom k
end

variable {B 𝔫} {𝔨 : GlobalChoices₂ B} (𝔬 : FieldChoices 𝔨 𝔫)

def FieldChoices.Cyc (A : Type) [CommRing A] [Algebra (Witt p) A] : Type 1 := letI := 𝔬.alg
  {τ : 𝔬.𝔰.Twist (PowerSeries (Witt p)) (LaurentRing₃ A) // ∀ a, (τ.ψ a).1 = algebraMap _ _ (onePow (Witt p) (unitLog₂ (ArtinAllFields.Cx.eps p .univ ℤ_[p] a))).1}

def FieldChoices.raw : OperatorMeasure 𝔫 where
  X := 𝔬.X
  op A _ _ _ n L c := letI := 𝔬.alg; haveI := Fact.mk B.seven_le
    if h : Nonempty (𝔬.Cyc A) then Sh.Oper.of 𝔫.X L fun _ => EF.Op.coeff 𝔫.X (𝔫.lev c.S 0) (h.some.1.ker 𝔫.X (n + 1))
      (fun a => if 𝔫.limCl c.S (fun _ => a) / c.g ∈ c.U then h.some.1.tame a else 0) (LaurentRing₃.coeff c.k) _ else 0

def FieldChoices.patchedTheta : OperatorMeasure 𝔫 where
  X := 𝔬.X
  op A _ _ _ n L c := (𝔬.raw.op (Th.Im p A) n L c).push (Th.Im.ι p A) L

variable (R) in
def FieldChoices.one [Algebra ℤ_[p] R] [Algebra (Witt p) R] : Sys F R := Classical.epsilon fun Θ => ∀ c : ThetaCoefficientIndex F, Mod 𝔬.X c.S → ∀ j,
  algebraMap R (Sh.TruncatedStageRing R j) (c.of Θ) = ArtinAllFields.Zeta.mass (Sh.TruncatedStageRing R j) 𝔫.X (𝔫.lev c.S 0) (Sh.Oper.ch (𝔬.patchedTheta.op (Sh.TruncatedStageRing R j) 0 (𝔫.lev c.S 0) c)
    ⟨Sh.TruncatedStageRing R j, 𝔫.X.principalSeriesAt (Sh.TruncatedStageRing R j) (𝔫.lev c.S 0) fun _ => 1, .univ, fun _ _ _ _ => trivial⟩ (ArtinAllFields.Zeta.RankOneChains.gen 𝔫.X (𝔫.lev c.S 0) 1 1 [default]))

end ArtinAllFields.EF.MC
