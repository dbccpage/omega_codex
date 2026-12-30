import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.ThetaDefs
import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.CyclotomicKernelDefs
import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.LocallyAlgebraicDefs
import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.ArtinMap
import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.WildCharacter
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.RankOneMeasure.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.RankOne.Main
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.RankOneMainConjecture
open ArtinSoluble hiding eps
open ArtinSoluble.CA IsLocalRing Filter
open Gal (wildLev frob)
open ArtinSoluble.L (Chars)
open ArtinSoluble.L.Op (Witt)
open ArtinAllFields.Cx (Af wild)
open ArtinAllFields.EF.Op.EulerCycleRatio (boundaryValueAtZeta evZ)
open ArtinAllFields.EF.Op.EulerCycleRatio.RatioDeterminant (rc lv)
variable {p k : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {𝔫 : Sh.Num F} {B : L.Base p} [B.Over F.G] {𝔨 : GlobalChoices₂ B} (𝔬 : FieldChoices 𝔨 𝔫) {S : F.Lev}
  (V : ∀ v, L.Vec.Vectors (𝔬.M v) .one)

variable (p) in
structure Rng where
  O : Type
  [ring : CommRing O] [cnl : IsCNL O] [pc : PComplete p O] [zp : Algebra ℤ_[p] O] [witt : Algebra (Witt p) O] [ints : Ints p O] [fits : Fits p O]
attribute [instance] Rng.ring Rng.cnl Rng.pc Rng.zp Rng.witt Rng.ints Rng.fits

variable (W : Type) [CommRing W] [IsCNL W] [Ints p W]

variable (p) in
structure Ext extends Rng p where
  i : W →+* O
  [loc : IsLocalHom i]
  e_i : ∀ w, Ints.e (p := p) (i w) = Ints.e w
attribute [instance] Ext.loc

variable (𝔨 S k) in
structure OneSidedWeightCharacter extends Ext p W where
  big : 20 ≤ k
  even : Even k
  ψ : S.LevelClassGroup →* Oˣ
  small : ∀ g, (ψ g).1 - 1 ∈ maximalIdeal O
  wt : ∃ χ, ArtinAllFields.EF.Op.EulerCycleRatio.WildLevelCharacter.HasSides B F (fun t => if t = 𝔨.s then k else 0) χ ∧ ∀ g, Ints.e (ψ (S.toCl g)).1 = (χ g : ℂ_[p])

namespace OneSidedWeightCharacter
variable {W} (x : OneSidedWeightCharacter k 𝔨 S W)
def ev : 𝔸 W S.LevelClassGroup →+* 𝕆 x.O := (evAt x.ψ).comp (measureRingMap x.i)

structure IsAt (n : ℕ) (ζ : ℂ_[p]) (χ : Chars S.LevelClassGroup ℂ_[p]) : Prop where
  root : IsPrimitiveRoot ζ (p ^ (2 * n))
  eq : ∀ g, (χ (S.toCl g)).1 = evZ ζ (onePow x.O (unitLog₂ (F.ε g))).1 * Ints.e (x.ψ (S.toCl g)).1

def Has (y : 𝕆 x.O) (P : ℕ → Chars S.LevelClassGroup ℂ_[p] → ℂ_[p] → Prop) : Prop := L.Bdry.IsOver y ∧ ∀ᶠ n in atTop, ∀ ζ χ, x.IsAt n ζ χ → P n χ (boundaryValueAtZeta ζ y)
end OneSidedWeightCharacter

def scal (n : ℕ) (χ : Chars S.LevelClassGroup ℂ_[p]) : ℂ_[p] := ∏ v : B.PrimesAboveP F.K, L.CharacterCase.CharacterBoundary.U (V v) 𝔨.s ⟨2 * n, 1, B.comp v.emb (χ.comp S.toCl)⟩

variable (B) in
def IsPartialLValueAtZero (χ : Chars S.LevelClassGroup ℂ_[p]) (y : ℂ_[p]) : Prop := ∃ (P : {v : F.Prime // v.place.IsFixed ∧ v ∉ S.primes} → ℂ) (l : ℂ), l ≠ 0 ∧ HasProd P l⁻¹ ∧
  (∀ v, B.ι (P v) = 1 - (χ (S.toCl (frob v.1))).1) ∧ y = B.ι l

variable (k) in
def gam : ℂ_[p] := letI := 𝔬.alg; ((k - 1).factorial / (𝔬.𝔰.𝔭.Ω 𝔨.s : ℂ_[p]) ^ k) ^ Module.finrank B.F₀ 𝔫.fld

def IsReps {I : Type} (a : I → (Af 𝔫.fld)ˣ) : Prop := ∀ x, ∃! i, ∃ γ, ArtinAllFields.Cx.IsSUnit ∅ (x * ArtinAllFields.Cx.princ γ / a i)

def test {R : Type} [Zero R] (f : S.LevelClassGroup → R) (a : (Af 𝔫.fld)ˣ) (y : ArtinAllFields.Cx.Mat 𝔫.fld 1 1) : R :=
  if y 0 0 ∈ ArtinAllFields.Zeta.RankOneMeasure.shell (lv 𝔫 S) a then f (rc 𝔫 S (EF.Op.EulerCycleRatio.cl (lv 𝔫 S) a⁻¹ y)) else 0

abbrev RankOneSiteVertex : Type := letI := 𝔬.alg; EF.Op.MatrixSiteVertex B.F₀ 𝔫.fld 1

def cube {R : Type} [AddCommGroup R] (c : List (RankOneSiteVertex 𝔬) → R) : R := letI := 𝔬.alg
  ArtinAllFields.Kron.kuhn c fun T : Finset (Fin (NumberField.Units.rank 𝔫.fld + 1)) =>
    ((1, Matrix.GeneralLinearGroup.scalar _ (∏ i, if i.succ ∈ T then ArtinAllFields.Zeta.RankOneMeasure.fundUnit 𝔫.fld i else 1)), if 0 ∈ T then ⊤ else ⊥)

variable {W} in
def piece (x : OneSidedWeightCharacter k 𝔨 S W) (a : (Af 𝔫.fld)ˣ) : 𝕆 x.O := letI := 𝔬.alg; haveI := Fact.mk B.seven_le
  cube 𝔬 fun r => EF.Op.EulerCycleRatio.theta 𝔬.𝔰 (lv 𝔫 S) 1 a⁻¹ r (test (fun g => (x.ψ g).1) a)

variable (S k) in
def IsCocycleOnClassicalVectors (T : List (RankOneSiteVertex 𝔬) → (ArtinAllFields.Cx.Mat 𝔫.fld 1 1 → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]) : Prop := letI := 𝔬.alg
  ∀ r, EF.Op.EulerCycleRatio.IsVal 𝔬.𝔰 (lv 𝔫 S) .one (fun σ => if L.side σ.2 = 𝔨.s then k else 0) r (T r)

def term (h : ArtinAllFields.Cx.Mat 𝔫.fld 1 1 → ℂ_[p]) (l : 𝔫.fld) : ℂ_[p] := letI := 𝔬.alg
  ArtinAllFields.Cx.integ (fun Y => (𝔬.𝔰.fourier (N := 1) Y (Matrix.scalar _ l) : ℂ_[p])) fun y => if ∀ v ∈ wild p 𝔫.fld, Z.K.Ad.val v (y 0 0) = 1 then
    h (Matrix.scalar _ (ArtinAllFields.Cx.idem (wild p 𝔫.fld) * algebraMap _ _ l + ArtinAllFields.Cx.idem (wild p 𝔫.fld)ᶜ * y 0 0)) else 0

def IsSer (h : ArtinAllFields.Cx.Mat 𝔫.fld 1 1 → ℂ_[p]) (s : ℂ_[p]) : Prop :=
  ∃ (f : (𝔫.fld)ˣ ⧸ (Units.map (algebraMap (NumberField.RingOfIntegers 𝔫.fld) 𝔫.fld).toMonoidHom).range → ℂ) (z : ℂ),
    HasSum f z ∧ s = B.ι z ∧ ∀ l : (𝔫.fld)ˣ, B.ι (f l) = term 𝔬 h l.1

end ArtinAllFields.EF.MC.RankOneMainConjecture
