import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.RatioDefs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.MeasureSystemDefs
noncomputable section
namespace ArtinAllFields.EF.LocalAtP
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n : ℕ} {S T : D.K.Lev}
open scoped TensorProduct
open MC (𝕆)
variable {G : Type} [CommGroup G] [TopologicalSpace G] {E : Scal O} {R : ArtinLocalAlgebra E.κ}

instance : PComplete p E.Λ := .of_mem (maximalIdeal _) (by simpa using map_nonunit (algebraMap O E.Λ) _ (IsScal.p_mem (p := p)))

abbrev Meas (B G : Type) [CommGroup G] [TopologicalSpace G] : Type := OpenSubgroup G × G × ℤ → B
def meas {B : Type} [CommRing B] [IsCNL B] (θ : MC.𝔸 B G) : Meas B G := fun a => MC.co θ a.1 a.2.1 a.2.2
def IsMeas (θ : Meas R G) : Prop := θ ∈ Submodule.span R (Set.range fun a : MC.𝔸 E.Λ G => algebraMap E.Λ R ∘ meas a)

variable (E) in
abbrev Scal.W : Type := E.κ ⊗[E.Λ] FractionRing (𝕆 E.Λ)
def HasCoeff (v : R ⊗[E.κ] E.W) (c : ℤ → R) : Prop := (v, c) ∈ Submodule.span R
  (Set.range fun a : 𝕆 E.Λ => (((1 : R) ⊗ₜ ((1 : E.κ) ⊗ₜ algebraMap _ _ a) : R ⊗[E.κ] E.W), fun k => algebraMap E.Λ R (a.coeff k)))
def integ (θ : Meas R G) (F : G → R) : R ⊗[E.κ] E.W := Classical.epsilon fun v => ∃ c, HasCoeff v c ∧ ∃ M : Submodule E.Λ R, M.FG ∧
  ∀ (e : ℕ) (k), ∀ᶠ U : OpenSubgroup G in atBot, ∑ᶠ g : G ⧸ U.toSubgroup, F g.out * θ (U, g.out, k) - c k ∈ maximalIdeal E.Λ ^ e • M

variable (O D) in
structure Kind where
  dual : Bool
  t : Bool
  j : L.Blk.Unr p →+* O
  X : D.K.Lev

def Kind.rep (k : Kind O D) {Γ B : Type} [Group Γ] (x : Γ → Mat n B) (g : Γ) : Mat n B := if k.dual then (x g⁻¹)ᵀ else x g

def Kind.KuriharaMeasure (k : Kind O D) (T : D.K.Lev) (x : D.K.G → Mat n R) : Meas R T.LevelClassGroup := Classical.epsilon fun θ =>
  ∃ (B : Type) (_ : CommRing B) (_ : IsCNL B) (_ : PComplete p B) (_ : Algebra E.Λ B) (i : B →ₐ[E.Λ] R) (y : MatRep D.K.G (Fin (n + 1)) B),
    Module.Finite E.Λ B ∧ MC.Small T y ∧ (∀ g, (y g).map i = k.rep x g) ∧
    θ = i ∘ meas (MC.Xi D.B k.t ((algebraMap E.Λ B).comp ((algebraMap O E.Λ).comp k.j)) y T)

structure Line (k : Kind O D) (S : D.K.Lev) where
  (T T' : D.K.Lev)
  le : (k.X ⊔ S).DeepLE T
  le' : T.DeepLE T'
  ne : (MC.tames T).Nonempty
  q : TamePrime D.K
  new : T'.primes \ T.primes = {q.1}
  (lam ξ : T'.LevelClassGroup →ₜ* Multiplicative ℤ_[p])
  tame : MC.Tame k.X.set {q.1.place} lam
  tame' : MC.Tame k.X.set ∅ ξ
  lam_frob : (lam (T'.toCl (frob q.1))).toAdd = 1
  ξ_tau : ξ (T'.toCl (tau q.1)) ≠ 1

namespace Line
variable {k : Kind O D} (τ : Line k S)

def IsSmall (χ : G →* Oˣ) : Prop := ∀ g, (χ g).1 - 1 ∈ maximalIdeal O

def twist (χ : τ.T.LevelClassGroup →* Oˣ) (Q : Polynomial R) (α : E.Λ) : τ.T'.LevelClassGroup →* R := Classical.epsilon fun ψ : τ.T'.LevelClassGroup →* R => IsCont E.Λ ψ ∧
  (∀ g, τ.lam (τ.T'.toCl g) = 1 → ψ (τ.T'.toCl g) = algebraMap O R (χ (τ.T.toCl g))) ∧
  let a := ψ (τ.T'.toCl (if k.dual then frob τ.q.1 else (frob τ.q.1)⁻¹)); Q.IsRoot (a - 1) ∧ R.r a = algebraMap _ _ α

variable (χ : τ.T.LevelClassGroup →* Oˣ) (θ : Meas R τ.T'.LevelClassGroup) (Q : Polynomial R) (α : E.Λ)
def der (ξ : τ.T'.LevelClassGroup → Multiplicative ℤ_[p]) : R ⊗[E.κ] E.W := integ θ fun g => padicIntHom p O (ξ g).toAdd • τ.twist χ Q α g
def ratio : R ⊗[E.κ] E.W := τ.der χ θ Q α τ.ξ * Ring.inverse (τ.der χ θ Q α τ.lam)

def Γ (x : D.K.G → Mat n R) (α : E.Λ) : R ⊗[E.κ] E.W := τ.ratio χ (k.KuriharaMeasure τ.T' x) (x (frob τ.q.1) - 1).charpoly α

variable (E) in
abbrev _root_.ArtinAllFields.EF.LocalAtP.Scal.pt : ArtinLocalAlgebra E.κ := ⟨E.κ, .id _ _⟩

structure Fits (z : PlainUniversalRingEmpty O D n →ₐ[O] E.Λ) (α : E.Λ) : Prop where
  root : IsRoot τ.q (z.comp (plainDataHom O D n)) α
  out : let x := ((uP O D Empty n).map fun a => algebraMap E.Λ E.pt (z a)).mat
    (x (frob τ.q.1)).charpoly.Separable ∧ IsUnit (τ.der χ (k.KuriharaMeasure τ.T' x) (x (frob τ.q.1) - 1).charpoly α τ.lam)

abbrev Fun (O : Type) [CommRing O] [IsScal p O] (D : Setting p) : Type 1 :=
  ∀ (n _b : ℕ) (E : Scal O) (R : ArtinLocalAlgebra E.κ), Tay E (PlainUniversalRingEmpty O D n) R → E.Λ → R ⊗[E.κ] E.W
def toRatio (G : Fun O D) : Ratio O D where
  q := τ.q
  W E := .of E.κ E.W
  G b _ _ x α := G _ b _ _ x α
  Γ x α := τ.Γ χ x.sol.mat α
end Line

end ArtinAllFields.EF.LocalAtP
