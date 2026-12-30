import Gln.ArtinConjecture.AllFields.SphereSpectrum.CanonicalLifts
noncomputable section
namespace ArtinAllFields.SphereSpectrum
open CategoryTheory Ch ArtinAllFields.Cx
variable {p N : ℕ} [Fact p.Prime] [NeZero N] {K k G : Type} [Field K] [NumberField K] [Field k] [Group G] [MulSemiringAction G K] {X : Side p K} {S : Set (Pl K)}
  (h : IsGalLev G X S) (f : List (Set (GA K N) × G) → List (SubspaceFlagVertex K N) → ℤ) (e : EqKer N K k G) (c : Ker N N K k)

variable (X S) in
def IsZetaOf : Prop := ∀ {R W : Type} [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W] (ι : k →+* R) (π : Submodule R (GA K N → W))
    (la : (Af K)ˣ → R), IsClassFn S la →
  let z := X.zeta S (fun s U => ι (c s U)) la (X.sys (coef S (cong p K N) π) .univ)
  IsHom 0 z ∧ Htpy R 0 (eqZeta X S f (fun s U => ι (e s U)) la (coef S (cong p K N) π)) fun x => Sys.map _ _ id id (z (Sys.map _ _ Prod.fst id x))

variable [CharP k p] [PerfectRing k p] [StableData p] [Stable p]

def IsSphZeta : Prop := ∀ {R J : Type} [CommRing R] [Algebra ℤ_[p] R] [Algebra (ZMod p) R] [SmallCategory J] {W : J → Type} [∀ j, AddCommGroup (W j)]
    [∀ j, Module R (W j)] [∀ j, Module (ZMod p) (W j)] [∀ j, Mean p (W j)] {V : Vals N K R G W} (me : V.HasMeans p) (ι : k →+* R) (la : (Af K)ˣ → R),
  (∀ j, IsMean₂ p fun (a : k) (w : W j) => ι a • w) → IsClassFn S la → (∀ (σ : G) x, la (ideleMap (gal K σ) x) = la x) →
  (∀ j x, IsMean p fun w : W j => la x • w) →
  Sph (𝟭 J) ((me.sourceSystemDiagram h).lift 1) ((me.layerChainDiagram h ∅).lift 1) 0 fun j => eqZeta X S f (fun s U => ι (e s U)) la (coef S (cong p K N) (V.π j))

structure SphericalZetaLift (c : Ker N N K k) where
  f : List (Set (GA K N) × G) → List (SubspaceFlagVertex K N) → ℤ
  e : EqKer N K k G
  fund : IsEqFund X f
  cocycle : (eqSite N k G X S).IsCocycle (dimX K N - 1) e
  zeta : IsZetaOf X S f e c
  sph : IsSphZeta h f e

end ArtinAllFields.SphereSpectrum
