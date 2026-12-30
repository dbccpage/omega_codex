import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedFieldDefs
import Gln.ArtinConjecture.AllFields.GaloisPoints.Defs
import Gln.ArtinConjecture.AllFields.Monodromy.InitialPoint
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh
open CategoryTheory MonoidalCategory _root_.ArtinAllFields.Cx
open Polynomial
variable {p N M : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} (D : Num F) {S : F.Lev} {A : Type} [CommRing A]
  {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)]
  {Λ L ι : Type} [CommRing Λ] [Field L]

def genEig (Y : ArtinAllFields.OperatorCalculus.Cx L) (T : ι → (Y ⟶ Y)) (t : ι → L) (k : ℤ) : Submodule L (Y.homology k) :=
  ⨅ a, Module.End.maxGenEigenspace (HomologicalComplex.homologyMap (T a) k).hom (t a)

def kosLine [Fintype ι] (r : ι → A) (j : ℤ) : ArtinAllFields.OperatorCalculus.Cx A :=
  kos.obj ⟨(HomologicalComplex.single _ _ j).obj (ModuleCat.of A A), fun i => r i • 𝟙 _, fun _ _ => by simp [smul_smul, mul_comm]⟩

variable (N S) in
def codim : ℕ := F.d * N - 1 + N * S.primes.card

def Ample (V : Set F.Prime) : Prop := (Set.range (fun P => F.prime (.ofQ p P)) \ V).Finite

structure Datum.Same (y z : Datum N Λ S) : Prop where
  δ : ∀ i a, y.δ i (S.part {v | Gal.Wild v.1} a) = z.δ i (S.part {v | Gal.Wild v.1} a)
  η : y.η = z.η
  s : y.s = z.s

variable (N Λ S) in
@[ext] structure Eig extends Datum N Λ S where
  hecke : F.Prime → Λ[X]

def Eig.map (e : Eig N S Λ) (f : Λ →+* A) : Eig N S A := ⟨e.toDatum.map f, fun v => (e.hecke v).map f⟩

structure Eig.BelongsTo₂ {n : ℕ} (e : Eig (n + 1) S Λ) (P : Gal.GPt F n Λ) : Prop where
  small : e.Small
  δ : ∀ v, Gal.Wild v → ∀ g ∈ Gal.Dec v, ∀ i, e.δ i (S.loc v.place g) = P.δ v i g
  η : ∀ v, e.η v = P.η v
  s : ∀ v k, e.s v k = (-1) ^ (k.1 + 1) * (P.mat (Gal.frob v.1.1)).charpolyRev.coeff (k + 1)
  hecke : ∀ v ∉ S.primes, e.hecke v = (P.mat (Gal.frob v)).charpolyRev

variable (S) in
structure IsSeedAt {n : ℕ} (P : Gal.GPt F n Λ) (𝔰 : Ideal Λ) : Prop where
  prime : 𝔰.IsPrime
  t : ∀ j, P.t j ∈ 𝔰
  span : ∃ c ∉ 𝔰, ∀ m, c • m ∈ Submodule.span Λ (Set.range fun g => (P.x g).y)
  seed : ∃ x : ArtinAllFields.Pt ℤ_[p] (S.Tor (n + 1)) (Λ ⧸ 𝔰), (∀ g i, x.chr (S.glob i (S.toCl g)) = Ideal.Quotient.mk 𝔰 (P.χ i g)) ∧
    S.IsSeedPt (RingHom.ker x) ∧ S.IsChain (S.ratios (RingHom.ker x)) ∧ S.IsRegularPt (RingHom.ker x)

namespace Num
variable (𝒜 : ℕ → Set (Pos D.K)) (V : Set F.Prime)

def borelChartComplex (x : StageRingProduct R →+* A) (y : Datum N (StageRingProduct R) S) : ArtinAllFields.OperatorCalculus.Cx A := (D.cx S x 𝒜).obj ((D.sharp y).obj (D.ordWild y))

def sop (x : StageRingProduct R →+* A) (y : Datum N (StageRingProduct R) S) (T : D.Ops N S R) : End (D.borelChartComplex 𝒜 x y) := (D.op x 𝒜 T).app _

def heckePart {Y : ArtinAllFields.OperatorCalculus.Cx L} (op : D.Ops N S R → End Y) (t : F.Prime → L[X]) (k : ℤ) : Submodule L (Y.homology k) :=
  genEig Y (fun a : (V \ S.primes : Set _) × ℕ => op (D.hecke N S R a.1 a.2)) (fun a => (t a.1).coeff a.2) k

variable [IsLocalRing Λ] [IsNoetherianRing Λ] [Algebra ℤ_[p] Λ] (e : Eig N S Λ) (𝔭 : Ideal Λ)

def mult (k : ℤ) : ℕ := sInf {m | ∃ (L : Type) (_ : Field L) (f : OO Λ →+* L) (g : Λ →+* L), (∀ a, g a = f (Pat.ultraLimitHom Λ fun _ => a)) ∧ RingHom.ker g = 𝔭 ∧
  m = Module.finrank L (D.heckePart V (D.sop 𝒜 (f.comp (Sh.lim Λ)) e.st) (e.map g).hecke k)}

def MultiplicityLowerBound : Prop := ∀ 𝒜, 𝒜 = ⊥ ∨ 𝒜 = ⊤ → ∀ k : ℕ, (codim N S).choose k ≤ D.mult 𝒜 .univ e 𝔭 (top N D.K - k)

def MultiplicitySumUpperBound : Prop := ∀ V, Ample V → ∀ s : Finset ℤ, ∑ k ∈ s, D.mult 𝒜 V e 𝔭 k ≤ 2 ^ codim N S

end ArtinAllFields.EF.Sh.Num
