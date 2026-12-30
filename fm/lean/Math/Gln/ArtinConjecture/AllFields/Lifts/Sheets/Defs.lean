import Gln.ArtinConjecture.AllFields.Lifts.LiftingRing.SetDefs
import Gln.ArtinConjecture.AllFields.Lifts.Deformations.Defs
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Statement
import Gln.ArtinConjecture.AllFields.Monodromy.AmpleLevels
noncomputable section
namespace ArtinAllFields.GaloisLifts.LiftSheets
open ArtinSoluble Gal IsLocalRing LiftingRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O R k : Type} [CommRing O] [IsCoef p O] [CommRing R] [Field k] {n : ℕ}
  {b : Base F} {S : F.Lev} (D : Ends E O) (J : Set (Place p))

variable (S) in
def IsBad : Prop := ∀ w ∈ J, w ∈ S.set ∧ w ∉ pPlaces p ∧ w.IsFixed ∧ ∀ g ∈ F.G, g • w ∈ J

structure Typed (δ : S.Tor (n + 1) → R) : Prop where
  root : ∀ t, t ^ F.q = 1 → δ t = 1
  off : ∀ t ∈ IrreducibleDeformations.gens S n (S.set \ J), IsOfFinOrder t → δ t = 1

structure Agree (x x' : Pt O (S.Tor (n + 1)) R) : Prop where
  res : ∀ μ, x' μ - x μ ∈ nonunits R
  chr : Set.EqOn x'.chr x.chr (IrreducibleDeformations.matched S n J)

structure IsSeed (o : 𝒴 n b S →+* k) : Prop where
  f1 : F.F1
  polar : S.Polar
  null : b.null = ∅
  lev : b.lev ≤ S
  isChain : LiftingRing.IsChain b (pt o)
  seed : S.IsSeed (LiftingRing.characterRatioPrime o S)
  chain : S.IsChain (LiftingRing.characterRatioPrime o S)
  regular : S.IsRegularPt (RingHom.ker (sumPt o S))
  deep : ∃ w ∈ S, w.IsDeep F.G

variable [IsLocalRing R]

structure IsOver (f : 𝒴 n b S →+* R) (x : Pt O (S.Tor (n + 1)) R) : Prop where
  chars : ∀ v ∈ S.primes, CharsAt (pt f) x.chr v
  centre : (x.map (residue R)).zp = sumPt ((residue R).comp f) S

structure IsTyped (A : Type) [CommRing A] [Algebra A R] (x : Pt O (S.Tor (n + 1)) R) (P : GPt F n R) : Prop where
  seed : S.IsSeedPt x.centre
  chain : S.IsChain (S.ratios x.centre)
  regular : S.IsRegularPt x.centre
  cont : x.ContOver A
  typedIsFlagged : IsFlagged S A P
  above : P.Above x
  sigma : ∀ v ∈ S.primes, ¬ Wild v → ¬ Deep v → P.x (sigma v) = 1
  off : ∀ v ∈ S.primes, ¬ Wild v → ¬ Deep v → v.place ∉ J → (P.x (tau v)).y = 1
  unr : ∀ v ∈ S.primes, ¬ Wild v → ¬ Deep v → (P.x (tau v)).map (residue R) = 1

structure Lands (x : Pt O (S.Tor (n + 1)) R) (P : GPt F n R) (x' : Pt O (S.Tor (n + 1)) R) : Prop extends Agree J x x' where
  on : ∀ e, D.IsPointOfLocus e x'
  hecke : ∀ w ∉ S, ∀ φ : F.G, w.IsFrob F.G φ → D.hecke x' (F.prime w) = (P.mat φ).charpolyRev

end ArtinAllFields.GaloisLifts.LiftSheets
