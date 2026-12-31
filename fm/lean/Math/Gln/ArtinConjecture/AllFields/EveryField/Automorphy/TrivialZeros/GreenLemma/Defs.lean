import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.Defs
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.GreenLemma.GreenClassDefs
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TrivialZeros₂.GreenLemma
open ArtinSoluble Gal RankInduction₂ Filter Topology MC.GreenLemmaOverField
open ArtinSoluble.L (PField Chars Emb cmType)
open ArtinSoluble.L.Blk (weilToGalois recip)
open MC (𝕆 𝕀 cpt)
open scoped Classical Matrix TensorProduct MC An
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {S : D.K.Lev} {C : Companions₂.CompleteFieldOverPadicComplex p} [CharZero C] [Algebra O C]
  {N : Num O C} {k : Kind O D} {u : DistinguishedWildPrimes D} {R : ArtinLocalAlgebra N.E.κ} {B : Bases O A} {𝔈 : L.Loc.Curve p} {σ : Site k u} {P : Pt S N B} {i : Fin D.N} {b : ℤ}
  {x : Tay N.E (PlainUniversalRingEmpty O D (2 * D.b)) R} {η : σ.𝒯.G →* R} {a : CommonLineData N σ}

variable (N R) in
structure Order where
  B : Type
  [ring : CommRing B] [cnl : CA.IsCNL B] [compl : PComplete p B] [alg : Algebra N.Λ B] [fin : Module.Finite N.Λ B] [loc : IsLocalHom (algebraMap N.Λ B)]
  i : B →+* R
  comm : ∀ a : N.Λ, i (algebraMap _ _ a) = algebraMap N.E.Λ R a
  inj : Function.Injective i
  res : B →+* N.Λ
  [loc' : IsLocalHom res]
  res_eq : ∀ a, R.r (i a) = (res a).1

namespace Order
attribute [instance] ring cnl compl alg fin loc loc'
variable (o : Order (p := p) N R) (c : Test σ P i b)

def ctr : MC.𝔸 o.B σ.𝒯.G →+* C :=
  letI := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C; (P.point.evHom c.γ.χ).comp (MC.measureRingMap o.res)

variable (σ) in
def Q : Type := FractionRing (σ.𝒯.E.𝔸 (𝕆 o.B))
instance : CommRing (o.Q σ) := inferInstanceAs (CommRing (FractionRing _))
variable (σ) in
def toQ : σ.𝒯.E.𝔸 (𝕆 o.B) →+* o.Q σ := algebraMap _ (FractionRing _)
instance : Algebra (MC.𝔸 o.B σ.𝒯.G) (o.Q σ) := ((o.toQ σ).comp (algebraMap _ _)).toAlgebra

variable (𝔈) in
def good : Submodule (MC.𝔸 o.B σ.𝒯.G) (o.Q σ) := .span _ {t | ∃ n d, c.IsGood 𝔈 n d ∧
  t * o.toQ σ (σ.𝒯.E.spec (MC.𝕆.map (algebraMap N.Λ o.B)) d) = o.toQ σ (σ.𝒯.E.spec (MC.𝕆.map (algebraMap N.Λ o.B)) n)}

def ev (χ : σ.𝒯.G →* Oˣ) (θ : MC.𝔸 o.B σ.𝒯.G) : R ⊗[N.E.κ] N.E.W := integ (E := N.E) (o.i ∘ meas θ) fun g => algebraMap O R (χ g)
end Order

variable (S a) in
structure IsJetTarget : Prop where
  deep : (k.X ⊔ S).DeepLE a.T
  ne : (MC.tames a.T).Nonempty
  tame : MC.Tame k.X.set ∅ a.lam
  eps : D.K.ε a.g = 1
  φ : a.r.φ (a.T.toCl a.g) = 1
  lam : (a.lam (a.T.toCl a.g)).toAdd = 1

variable (S x η a) in
structure Mod extends Order (p := p) N R where
  aim : IsJetTarget S a
  j : ArtinSoluble.C.Rec.CompletedUnramifiedIntegers p σ.v.K →+* B
  j_eq : j.comp (L.CharacterCase.CharacterBoundary.unr σ.v.K) = (algebraMap N.Λ B).comp ((algebraMap O N.Λ).comp k.j)
  y : MatRep D.K.G (Fin (2 * D.b + 1)) B
  isRep : y.IsRep B S.set
  y_one : ∀ g m n, (y g - 1) m n ∈ IsLocalRing.maximalIdeal B
  y_eq : ∀ g, (y g).map i = k.rep x.sol.mat g
  η' : σ.𝒯.G →* Bˣ
  η_one : ∀ g, res (η' g) = 1
  η_eq : ∀ g, i (η' g) = η g
  ψ : Multiplicative ℤ_[p] →* Bˣ
  ψ_one : ∀ g, (ψ g).1 - 1 ∈ IsLocalRing.maximalIdeal B
  ψ_res : res (ψ (.ofAdd (if k.dual then 1 else -1))) = a.α
  root : (x.sol.mat a.g).charpoly.IsRoot (i (ψ (.ofAdd (if k.dual then 1 else -1))))
  simple : ((x.sol.mat a.g).map R.r).charpoly.Separable

namespace Mod
variable (M : Mod S x η a)
def Y : MatRep D.K.G (Fin (2 * D.b + 1)) M.B := M.y.twist ((M.η'.comp a.r.φ.toMonoidHom * M.ψ.comp a.lam.toMonoidHom).comp a.T.toCl.toMonoidHom)
abbrev ρ : MatRep D.K.G (Fin (2 * D.b + 1)) (𝕀 M.B σ.𝒯.G) := a.r.rep M.Y

structure Pos extends An.Two.Maps σ.𝒯.E M.B σ.𝒯.d where
  c : MC.Half σ.v × Fin (2 * D.b + 1) → MC.Form σ.v.K.fixingSubgroup (Fin (2 * D.b + 1)) (σ.𝒯.E.𝔸 M.B)
  far : MC.IsFarPos k.t (M.j.comp (L.CharacterCase.CharacterBoundary.unr σ.v.K)) σ.𝒯.E σ.𝒯.π (cpt M.Y σ.v) c

variable {M} in
def Pos.conds (m : M.Pos) : MC.Conds D.B D.K (Fin (2 * D.b + 1)) (An.Two σ.𝒯.E M.B) :=
  Function.update ((Companions₂.away k.t M.j M.Y).map m.away) σ.v fun i => (m.c i).map m.here
end Mod

end ArtinAllFields.EF.LocalAtP.TrivialZeros₂.GreenLemma
