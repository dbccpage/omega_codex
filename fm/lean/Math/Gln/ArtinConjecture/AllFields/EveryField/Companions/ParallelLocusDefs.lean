import Gln.ArtinConjecture.AllFields.EveryField.Companions.GlobalTwistDefs
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Continuation.OperatorDefs
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.RatioDefs
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFields.EF.Companions₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open An (HolOn IsPt)
open LocalAtP (OfType IsOrd V2)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {D : Setting p} {A : D.Cls} {S : D.K.Lev} {W : Type} [CommRing W] [IsScal p W]
  [Algebra ℤ_[p] W] [Algebra (L.Op.Witt p) W] [Ints p W] [Fits p W] {𝔣 : RankInduction₂.Frame W (2 * D.b) S} {𝔫 : Sh.Num D.K} {𝔨 : GlobalChoices₂ D.B} {u : D.B.PrimesAboveP D.K.K} {C : CompleteFieldOverPadicComplex p}
open scoped An
open Pat (OO)
open LocalAtP (PlainUniversalRingEmpty plainDataHom uP)

variable (D W) in
class Big where
  j : ∀ u : D.B.PrimesAboveP D.K.K, CompletedUnramifiedIntegers p u.K →+* W
  e_j : ∀ u a, Ints.e (j u a) = a.1

def zetaOfOperator (𝔬 : FieldChoices 𝔨 𝔫) (dual : Bool) : OperatorMeasure 𝔫 := cond dual 𝔬.patchedTheta.dual 𝔬.patchedTheta

variable (𝔣 𝔫) in
structure ParallelLocusPoint (𝔓 : Ideal (PlainUniversalRingEmpty (OO W) D (2 * D.b))) where
  R : Type
  [i₁ : CommRing R] [i₂ : IsCNL R] [i₃ : IsDomain R] [i₄ : CharZero R] [i₅ : PComplete p R] [i₆ : Algebra (OO W) R] [i₇ : Algebra (Z2 p) R]
  z2 : ∀ z : Z2 p, algebraMap _ R z = MC.const W R (algebraMap (L.Op.Witt p) W (algebraMap _ _ z))
  s : PlainUniversalRingEmpty (OO W) D (2 * D.b) →ₐ[OO W] R
  loc : IsLocalHom s
  θ : 𝔣.Ops 𝔫 → R
  val : IsVal 𝔣 𝔫 (plainDataHom (OO W) D _).toRingHom 𝔓 s.toRingHom θ

namespace ParallelLocusPoint
attribute [instance] i₁ i₂ i₃ i₄ i₅ i₆ i₇
variable {𝔓 : Ideal (PlainUniversalRingEmpty (OO W) D (2 * D.b))} (z : ParallelLocusPoint 𝔣 𝔫 𝔓) (𝔬 : FieldChoices 𝔨 𝔫) (dual : Bool)

structure IsGen : Prop where
  ker : RingHom.ker z.s = 𝔓
  finite : z.s.Finite
  normal : IsIntegrallyClosed z.R
  frac : ∀ r, ∃ a b, z.s b ≠ 0 ∧ z.s b * r = z.s a
  simple : Simple 𝔣 𝔫 (𝔓.comap (plainDataHom (OO W) D _).toRingHom)
  sol : LocalAtP.conditionSolutionIdeal (OO W) 0 D.F (RankInduction₂.blk D 0) S ≤ 𝔓
  t : ∀ i, (uP (OO W) D Empty _).t i ∉ 𝔓

def SpecialisesPrimeAbove (𝔮 : Ideal (PlainUniversalRingEmpty (OO W) D (2 * D.b))) (ι : 𝕆 z.R →+* C) : Prop := ∃ 𝔯 : Ideal z.R, 𝔯.IsPrime ∧ 𝔯.comap z.s = 𝔮 ∧ 𝔯 ≤ RingHom.ker (restrictToBase ι)

def sol : LocalAtP.Pl D Empty (2 * D.b) z.R := (uP (OO W) D Empty _).map z.s
def g : RankInduction₂.𝕋 (OO W) D.K (2 * D.b) →+* z.R := (z.s.comp (plainDataHom _ D _)).toRingHom
def j [Big D W] (u : D.B.PrimesAboveP D.K.K) : CompletedUnramifiedIntegers p u.K →+* z.R := (MC.const W _).comp (Big.j u)

def rep : MatRep D.K.G (Fin D.N) z.R := asHom fun g => Gal.toMat z.sol.t (cond dual (z.sol.x g⁻¹).yᵀ (z.sol.x g).y)
def sys : Sys D.K z.R := Classical.epsilon ((zetaOfOperator 𝔬 dual).IsSys 𝔣 z.θ)
def edge (𝒯 : Torus u.K) (T) (r : Retr 𝒯 𝔬.X T) : 𝒯.E.𝔸 (𝕆 z.R) := r.edge 𝔨.s (𝔬.M u) D.h (z.sys 𝔬 dual T)

def M2 [Big D W] {𝒯 : Torus u.K} (m : Emb p u.K → ℤ) (μ : Chars 𝒯.G ℂ_[p]) (i : Fin D.N) (d : Dir 𝒯 𝔨.s) {T} (r : Retr 𝒯 𝔬.X T) : Prop :=
  ∀ (C : CompleteFieldOverPadicComplex p) (ι : 𝕆 z.R →+* C) (γ : Path 𝒯 𝔨.s C m), IsPt p ι → (∀ a, restrictToBase ι (MC.const W _ a) = algebraMap ℂ_[p] C (Ints.e a)) → Function.Injective ι → γ.toDir = d →
    (∀ g, γ.χ (𝒯.π g) * restrictToBase ι (An.chars 𝔣 z.g u dual i g) = algebraMap ℂ_[p] C (μ (𝒯.π g))) →
    HasOrderLEAlong (𝔬.M u) D.h (determinantAtP u (z.rep dual)) (z.edge 𝔬 dual 𝒯 T r) ι γ (collisionCount 𝔨.s m D.h)
end ParallelLocusPoint

def centreOf (𝔅 : LocalAtP.Bases (OO W) A) (a : ℕ) (S : D.K.Lev) : Ideal (PlainUniversalRingEmpty (OO W) D (2 * D.b)) := LocalAtP.parallelLocus 0 (𝔅.pt a _) { RankInduction₂.blk D 0 with zero := .univ } S

end ArtinAllFields.EF.Companions₂
