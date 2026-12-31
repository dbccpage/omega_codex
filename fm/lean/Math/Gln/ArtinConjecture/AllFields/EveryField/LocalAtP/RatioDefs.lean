import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.JetDefs
noncomputable section
namespace ArtinAllFields.EF.LocalAtP
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n : ℕ} {S T : D.K.Lev}
open scoped TensorProduct

variable (O) in
structure Num (C : Type) [Field C] [Algebra O C] where
  Λ : Subalgebra O C
  [fin : Module.Finite O Λ] [cnl : IsCNL Λ] [loc : IsLocalHom (algebraMap O Λ)] [normal : IsIntegrallyClosed Λ]
attribute [instance] Num.fin Num.cnl Num.loc Num.normal
abbrev Num.E {C : Type} [Field C] [CharZero C] [IsAlgClosed C] [Algebra O C] (N : Num O C) : Scal O := ⟨N.Λ, C⟩

variable {E : Scal O} {R : ArtinLocalAlgebra E.κ}

variable (O D n) in
abbrev PlainUniversalRingEmpty : Type := PlainUniversalRing O D Empty n

section
variable (O D n)
def blockP (b : ℕ) : 𝔹 O D →ₐ[O] PlainUniversalRingEmpty O D n := ((uP O D Empty n).block D b).hom O
def subSolutionHom (c k : ℕ) : PlainUniversalRingEmpty O D k →ₐ[O] PlainUniversalRingEmpty O D n := ((uP O D Empty n).sub c k).hom O
def noW : PlainUniversalRingEmpty O D n →ₐ[O] PlainUniversalRingEmpty O D n := Pl.hom O { uP O D Empty n with w := 0 }
def comps : PlainLocalUniversalRing O D Empty n →ₐ[O] PlainUniversalRingEmpty O D n := (Pl.hom O { uP O D Empty n with t := 0 }).comp (plainLocalToUniversal O D Empty n)

def parallelBlockIdeal : Ideal (𝔹 O D) := .span {r | ∃ (v u : DistinguishedWildPrimes D) (g : Dec v.1.1) (h : Dec u.1.1), u.1 = base D v ∧
  g.1.1 * carry D v = carry D v * h.1.1 ∧ ∃ i k, r = (uB O D).δ v g i - (uB O D).δ u (if up v.1.1 then h else h⁻¹) i ∨
    r = (uB O D).c v g i k - if up v.1.1 then (uB O D).c u h i k else (uB O D).c u h⁻¹ k i}
def genericBlockIdeal : Ideal (𝔹 O D) := sat (ordinaryBlockIdeal O D ⊔ parallelBlockIdeal O D) (ordinaryBlockIdeal O D ⊔ parallelBlockIdeal O D ⊔ .span {r | ∃ v g i k, i ≠ k ∧ r = (uB O D).c v g i k})
end

def Pl.turn {B J : Type} [CommRing B] (ζ : B) (P : Pl D J n B) : Pl D Empty n B :=
  let N (ζ : B) (v : WildPrime D.K) := turnMat D (if up v.1 then ζ else -ζ) P.t v
  ⟨⟨⟨P.toPar.swap D, P.t, fun v g => ⟨triangularAlgebraMul P.t (N (-ζ) v) (triangularAlgebraMul P.t (P.c v g).y (N ζ v)), 0⟩⟩, P.x, P.η,
    fun v => ⟨triangularAlgebraMul P.t (P.j v).y (N ζ v), 0⟩⟩, Empty.elim, P.r⟩

section
variable (V : ℕ → Ideal (𝔹 O D)) (S : D.K.Lev) (m n b : ℕ)

def HasArc : Prop := ∀ k < m, (uB O D).w ^ k ∉ sat (V m ⊔ parallelBlockIdeal O D) (genericBlockIdeal O D)

def onC : Ideal (PlainUniversalRingEmpty O D n) := plainSolutionIdeal O 0 D.K.G S ⊔ .span {r | BlockTri D b (uP O D Empty n).toLoc r} ⊔ (V m).map (blockP O D n b)
def parallelPartIdeal : Ideal (PlainUniversalRingEmpty O D n) := plainSolutionIdeal O 0 D.F S ⊔ (onC V S m n b).map (toK O D Empty n)

def turnPairClosureIdeal : Ideal (PlainUniversalRing O D Unit (n + n + 1)) :=
  let P := uP O D Unit (n + n + 1)
  .span {r | ∃ e : ℕ, (P.l () * ∏ j, P.t j) ^ e * r ∈
    (onC V S m _ b).map ((P.toChain 0).hom O) ⊔ (onC V S m _ (n + 1 + b)).map ((P.turn (P.l ())).hom O)}
end

def IsRoot (q : TamePrime D.K) (x : 𝕋 O D.K n →ₐ[O] E.Λ) (α : E.Λ) : Prop := (((uT O D.K n).map x).Q q).IsRoot (α - 1)
variable (O D n) in
def plainDataHom : 𝕋 O D.K n →ₐ[O] PlainUniversalRingEmpty O D n := (uP O D Empty n).dat.hom O

variable (O D) in
structure Ratio where
  q : TamePrime D.K
  W : ∀ E : Scal O, ModuleCat.{0} E.κ
  G : ∀ {n} (_b : ℕ) {E R}, Tay E (PlainUniversalRingEmpty O D n) R → E.Λ → R ⊗[E.κ] W E
  Γ : ∀ {n E R}, Tay E (PlainUniversalRingEmpty O D n) R → E.Λ → R ⊗[E.κ] W E

namespace Ratio
variable (ρ : Ratio O D) (V : ℕ → Ideal (𝔹 O D)) (S : D.K.Lev) (m b : ℕ)

structure Reg (z : PlainUniversalRingEmpty O D n →ₐ[O] E.Λ) (α : E.Λ) : Prop where
  G : ∀ {R R' : ArtinLocalAlgebra E.κ} (f : R →ₐ[E.κ] R') (x : Tay E _ R), x.pt = z.comp (toK O D Empty n) → onC V S m n b ≤ x.ker →
    ρ.G b (x.map f) α = f.toLinearMap.rTensor _ (ρ.G b x α)
  Γ : ∀ {R R' : ArtinLocalAlgebra E.κ} (f : R →ₐ[E.κ] R') (x : Tay E _ R) (y : Tay E _ R'), x.pt = z → y.pt = z → plainSolutionIdeal O 0 D.F S ≤ x.ker ⊓ y.ker →
    y.sol.r = (x.map f).sol.r → ρ.Γ y α = f.toLinearMap.rTensor _ (ρ.Γ x α)

structure RootInFirstSummand (z : PlainUniversalRingEmpty O D (n + n + 1) →ₐ[O] E.Λ) (α : E.Λ) : Prop where
  reg : ρ.Reg V S m b (z.comp (subSolutionHom O D _ 0 n)) α
  reg₁ : ρ.Reg V S m b z α
  reg₂ : ρ.Reg V S m (n + 1 + b) z α
  ord : ∀ {R} (x : Tay E _ R), x.pt = z.comp (toK O D Empty _) → onC V S 1 _ b ⊔ onC V S 1 _ (n + 1 + b) ≤ x.ker → ρ.G (n + 1 + b) x α = ρ.G b x α
  face₁ : ∀ {R} (x : Tay E _ R), x.pt = z.comp (toK O D Empty _) → onC V S m _ b ≤ x.ker → x.sol.t ⟨n, by omega⟩ = 0 →
    ρ.G b x α = ρ.G b (x.comp (subSolutionHom O D _ 0 n)) α
  face₂ : ∀ {R} (x : Tay E _ R), x.pt = z.comp (toK O D Empty _) → onC V S m _ (n + 1 + b) ≤ x.ker → x.sol.t ⟨n, by omega⟩ = 0 →
    onC V S 1 n b ≤ ((x.comp (subSolutionHom O D _ 0 n)).comp (noW O D n)).ker →
    ρ.G (n + 1 + b) x α = ρ.G b ((x.comp (subSolutionHom O D _ 0 n)).comp (noW O D n)) α
  face : ∀ {R} (x : Tay E _ R), x.pt = z → plainSolutionIdeal O 0 D.F S ≤ x.ker → x.sol.t ⟨n, by omega⟩ = 0 → ρ.Γ x α = ρ.Γ (x.comp (subSolutionHom O D _ 0 n)) α
  swap : ∀ {R} (x : Tay E (PlainUniversalRing O D Unit _) R), x.pt.comp (((uP O D Unit _).toChain 0).hom O) = z.comp (toK O D Empty _) →
    IsNilpotent (x.sol.l ()) → turnPairClosureIdeal V S m n b ≤ x.ker →
    ρ.G (n + 1 + b) (x.comp (((uP O D Unit _).turn ((uP O D Unit _).l ())).hom O)) α = ρ.G b (x.comp (((uP O D Unit _).toChain 0).hom O)) α

def Agree (z : PlainUniversalRingEmpty O D n →ₐ[O] E.Λ) (α : E.Λ) : Prop :=
  ∀ {R} (x : Tay E _ R), x.pt = z → parallelPartIdeal V S m n b ≤ x.ker → ρ.G b (x.comp (toK O D Empty n)) α = ρ.Γ x α

def AgreeOn (I : Ideal (PlainUniversalRingEmpty O D n)) : Prop := ∃ (E : Scal O) (R : _) (x : Tay E _ R), IsLocalHom x.pt ∧ x.ker = I ∧
  (((uT O D.K n).map (x.pt.comp (plainDataHom O D n))).Q ρ.q).Splits ∧
  ∀ α, IsRoot ρ.q (x.pt.comp (plainDataHom O D n)) α → ρ.G b (x.comp (toK O D Empty n)) α = ρ.Γ x α

def Closed (𝔓 : Ideal (PlainUniversalRingEmpty O D n)) (z : PlainUniversalRingEmpty O D n →ₐ[O] E.Λ) (α : E.Λ) : Prop := ∀ k ≤ m, ρ.AgreeOn b (sat (parallelPartIdeal V S k n b) 𝔓) →
  ∀ {R} (x : Tay E _ R), x.pt = z → sat (parallelPartIdeal V S k n b) 𝔓 ≤ x.ker → ρ.G b (x.comp (toK O D Empty n)) α = ρ.Γ x α

structure Sound (B : Bases O A) (n : ℕ) : Prop where
  main : ρ.AgreeOn b (B.P 0 n b S)
  tie : ∀ {E : Scal O} (z : _ →ₐ[O] E.Λ) (α), IsLocalHom z → z.Finite → RingHom.ker z = B.Z 0 n b S →
    IsRoot ρ.q ((z.comp (subSolutionHom O D _ 0 n)).comp (plainDataHom O D n)) α →
    ρ.RootInFirstSummand V S m b z α ∧ ∀ b' ∈ [b, n + 1 + b], ρ.Closed V S m b' (B.P 0 _ b' S) z α
end Ratio

abbrev Tay.const (x : Tay E (PlainUniversalRingEmpty O D n) R) : Pl D Empty n R := ((uP O D Empty n).map x.pt).map (algebraMap _ _)

def Pl.half {B : Type} [CommRing B] (P : Pl D Empty (n + n + 1) B) (v : WildPrime D.K) (g : Dec v.1) (i j : Fin 2) : Mat n B :=
  (toMat (Function.update P.t ⟨n, by omega⟩ 1) (if up v.1 then (P.c v g).y else (P.c v g).yᵀ)).submatrix (sh (i * (n + 1))) (sh (j * (n + 1)))

def Twin (S : D.K.Lev) (X : Set (WildPrime D.K)) (z : PlainUniversalRingEmpty O D (n + n + 1) →ₐ[O] E.Λ) (x₁ x₂ : Tay E (PlainUniversalRingEmpty O D (n + n + 1)) R) : Prop :=
  ∃ (R' : ArtinLocalAlgebra E.κ) (x : Tay E (PlainUniversalRingEmpty O D (n + n + 1)) R') (c : TwoLegCoordinates R') (o : ∀ v : WildPrime D.K, Dec v.1 → Mat n E.κ) (f g : R' →ₐ[E.κ] R) (t ζ ζ' y : R),
    x.pt = z ∧ plainSolutionIdeal O 0 D.K.G S ≤ x.ker ∧ c.Ok 0 ∧ (∀ v ∉ X, o v = 0) ∧ x.sol.toPar = x.const.toPar ∧
    x.sol.t = Function.update x.const.t ⟨n, by omega⟩ c.t ∧
    (∀ v g i j, x.sol.half v g i j = x.const.half v g i j + (o v g).map (· • c.m i j)) ∧
    Algebra.adjoin E.κ (insert c.t {a | ∃ i j, c.m i j = a}) = ⊤ ∧ t ^ 2 = 0 ∧ ζ ^ 2 = 0 ∧
    c.map f = .corner t y ∧ (c.map g).act ζ = .corner t y ∧ ζ = -ζ' * ∏ j, Function.update x₁.const.t ⟨n, by omega⟩ 1 j ∧
    x₁ = x.map f ∧ x₂.pt = z ∧ x₂.sol = (x.map g).sol.turn ζ'

section
variable (𝔜 : Chain O A) (S : D.K.Lev)
abbrev sheet (n : ℕ) : Ideal (𝒰 O D.K n) := Cond.locus {} (𝔜.pt 0 n) S
abbrev NormalisedHeckeRing (n : ℕ) : Type := integralClosure (𝕋 O D.K n) (FractionRing (𝕋 O D.K n ⧸ hecke (sheet 𝔜 S n)))
variable {𝔜 S}

def Above {B : Type} [CommRing B] [Algebra O B] (h : NormalisedHeckeRing 𝔜 S n →ₐ[O] B) (x : PlainUniversalRingEmpty O D n →ₐ[O] B) : Prop :=
  (sheet 𝔜 S n).comap (plainToLadder O D n) ≤ RingHom.ker x ∧ ∀ θ, ∃ a b, IsRegular (x b) ∧ x b * h θ = x a ∧
    ∀ s t : 𝕋 O D.K n, t • θ = algebraMap _ _ s → plainToLadder O D n (plainDataHom O D n t * a - plainDataHom O D n s * b) ∈ sheet 𝔜 S n

def OnFace (C : Cut n) (h : Tay E (NormalisedHeckeRing 𝔜 S n) R) (h₁ : Tay E (NormalisedHeckeRing 𝔜 S C.k) R) (h₂ : Tay E (NormalisedHeckeRing 𝔜 S C.k') R) : Prop :=
  ∃ (B : Type) (_ : CommRing B) (_ : IsDomain B) (_ : Algebra O B) (x : PlainUniversalRingEmpty O D n →ₐ[O] B) (y : Tay E B R) (k : _) (k₁ : _) (k₂ : _),
    x.Finite ∧ IsLocalHom (y.pt.comp x) ∧ RingHom.ker x = (Cond.locus { zero := {C.edge} } (𝔜.pt 0 n) S).comap (plainToLadder O D n) ∧ Above k x ∧
    Above k₁ (x.comp (subSolutionHom O D n C.c C.k)) ∧ Above k₂ (x.comp (subSolutionHom O D n C.c' C.k')) ∧ y.comp k = h ∧ y.comp k₁ = h₁ ∧ y.comp k₂ = h₂

variable (𝔜 S E) in
structure OrdRatio where
  q : TamePrime D.K
  α : E.Λ
  Reg : ∀ {n}, (NormalisedHeckeRing 𝔜 S n →ₐ[O] E.Λ) → Prop
  G : ∀ {n R}, Tay E (NormalisedHeckeRing 𝔜 S n) R → R
  nat : ∀ {n} {R R' : ArtinLocalAlgebra E.κ} (f : R →ₐ[E.κ] R') (h : Tay E (NormalisedHeckeRing 𝔜 S n) R), G (h.map f) = f (G h)
  face : ∀ {n R} (C : Cut n) (h : Tay E _ R) (h₁ h₂), n < 3 * D.N → D.N ∣ C.k + 1 → D.N ∣ C.k' + 1 → OnFace C h h₁ h₂ →
    ¬ IsRoot q (h₂.pt.comp (Algebra.algHom O (𝕋 O D.K C.k') _)) α →
    (Reg h.pt ↔ Reg h₁.pt ∧ Reg h₂.pt) ∧ (Reg h.pt → IsRoot q (h₁.pt.comp (Algebra.algHom O (𝕋 O D.K C.k) _)) α → G h = G h₁)

def OrdRatio.Zero (ρ : OrdRatio E 𝔜 S) (z : PlainUniversalRingEmpty O D n →ₐ[O] E.Λ) : Prop :=
  ∀ {R} (x : Tay E _ R) (h : Tay E _ R), x.pt = z → Above h.f x.f → x.sol.toPar = x.const.toPar → ρ.Reg h.pt ∧ ρ.G h = 0
end

end ArtinAllFields.EF.LocalAtP
