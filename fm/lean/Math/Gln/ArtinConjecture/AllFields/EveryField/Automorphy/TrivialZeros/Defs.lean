import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Statement
import Gln.ArtinConjecture.AllFields.EveryField.Companions.GlobalTwistDefs
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TrivialZeros₂
open ArtinSoluble Gal RankInduction₂ Filter Topology
open ArtinSoluble.L (PField Chars Emb cmType)
open ArtinSoluble.L.Blk (weilToGalois recip)
open MC (𝕆)
open scoped Classical Matrix TensorProduct MC An
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {S : D.K.Lev} {C : Companions₂.CompleteFieldOverPadicComplex p} [CharZero C] [Algebra O C]
  {N : Num O C} {k : Kind O D} {u : DistinguishedWildPrimes D} {n : ℕ} {R : ArtinLocalAlgebra N.E.κ} {B : Bases O A} {𝔜 : Chain O A} {𝔈 : L.Loc.Curve p}

scoped instance (priority := high) : IsLocalRing N.Λ := N.cnl.isLocalRing
scoped instance : PComplete p N.Λ := .of_mem (IsLocalRing.maximalIdeal _) (by simpa using map_nonunit (algebraMap O N.Λ) _ (IsScal.p_mem (p := p)))

variable (k u) in
structure Site where
  v : D.B.PrimesAboveP D.K.K
  e : v.K.fixingSubgroup ≃ₜ* Dec u.1.1
  conj : ∃ γ : D.K.G, γ.1 • D.B.place v.emb = u.1.1.place ∧ ∀ s, (e s).1 = γ * D.B.loc D.K.K v.emb s * γ⁻¹
  side : up u.1.1 = k.dual
  𝒯 : Companions₂.Torus v.K
  dirs : Finset (Companions₂.Dir 𝒯 k.t)

variable (k C) in
structure Ok : Prop where
  fixed : ∀ w ∈ k.X, w.IsFixed
  tame : (MC.tames k.X).Nonempty
  wi : ∀ v : D.B.PrimesAboveP D.K.K, ∃ j : ArtinSoluble.C.Rec.CompletedUnramifiedIntegers p v.K →+* O, j.comp (L.CharacterCase.CharacterBoundary.unr v.K) = k.j ∧ ∀ a, algebraMap O C (j a) = algebraMap ℂ_[p] C a
  le : ∀ a : O, ‖algebraMap O C a‖ ≤ 1
  gauss : ∀ N : Num O C, ∃ ι : 𝕆 N.Λ →+* C, L.IsPoint ι ∧ ∀ a : N.Λ, ι (algebraMap _ _ a) = a

variable (S N B) in
structure Pt where
  z : PlainUniversalRingEmpty O D (2 * D.b + 2 * D.b + 1) →ₐ[O] N.Λ
  v : D.K.Prime
  mem : v.place ∈ A.set
  level : D.IsLevel A.set S
  le : B.Z 0 _ 0 S ≤ RingHom.ker z
  flag : conditionSolutionIdeal O 0 D.F (Bases.zCond D 0 (2 * D.b) 0) S ≤ RingHom.ker z
  spans : SpansAt (fun g : D.Γ => (uP O D Empty _).r g) ⊤ (RingHom.ker z)
  t : ∀ j, j.1 ≠ 2 * D.b → z ((uP O D Empty _).t j) ≠ 0
  apart : Apart (E := N.E) (frob v) z
  ι : 𝕆 N.Λ →+* C
  point : L.IsPoint ι
  ι_eq : ∀ a : N.Λ, ι (algebraMap _ _ a) = a
abbrev Pt.a (P : Pt S N B) : PlainUniversalRingEmpty O D (2 * D.b) →ₐ[O] N.Λ := P.z.comp (subSolutionHom O D _ 0 _)

variable (σ : Site k u) (P : Pt S N B) (i : Fin D.N)

def Site.chr (s : σ.v.K.fixingSubgroup) : PlainUniversalRingEmpty O D (2 * D.b) := (uP O D Empty _).δ u (σ.e (if k.dual then s⁻¹ else s)) i

structure Test (b : ℤ) where
  m : Emb p σ.v.K → ℤ
  γ : Companions₂.Path σ.𝒯 k.t C m
  first : Bool
  dir : γ.toDir ∈ σ.dirs
  rigid : ∀ x ∈ cmType σ.v.K k.t, b ≤ m x
  moving : if first then ∀ x ∉ cmType σ.v.K k.t, m x ≤ -b else ∃ x ∉ cmType σ.v.K k.t, b ≤ m x
  centre : ∃ j, (first → j = i) ∧ ∀ w, (γ.χ (σ.𝒯.π (weilToGalois w)) : C) * P.a (σ.chr j (weilToGalois w)) =
    algebraMap _ C (L.Blk.mono (m · - D.h j) (recip w) * if first then 1 else L.Blk.absK (recip w))

structure IsJet (x : Tay N.E (PlainUniversalRingEmpty O D (2 * D.b)) R) (η : σ.𝒯.G →* R) : Prop where
  pt : x.pt = P.a
  sol : plainSolutionIdeal O 0 D.F S ≤ x.ker
  cont : IsCont N.E.Λ η
  eq : ∀ s, η (σ.𝒯.π s) * x.f (σ.chr i s) = algebraMap N.E.Λ R (x.pt (σ.chr i s))

def Site.generic : Filter (σ.𝒯.G →* Oˣ) := ⨅ e ≠ (0 : Iwasawa O σ.𝒯.G), 𝓟 {χ | Line.IsSmall χ ∧ ArtinAllFields.Pt.ofChr (.id O) χ e ≠ 0}

namespace Test
variable {σ P i} {b : ℤ} (𝔈) (c : Test σ P i b)

def IsGood (a a' : σ.𝒯.E.𝔸 (𝕆 N.Λ)) : Prop := a' ≠ 0 ∧ ∃ (e e' : σ.𝒯.E.𝔸 (𝕆 N.Λ)) (f f' : Chars σ.𝒯.G C → C), e.IsOver ∧ e'.IsOver ∧ e' ≠ 0 ∧ a * e' = a' * e ∧
  An.HolOn (σ.𝒯.hyp k.t C c.m) f ∧ An.HolOn (σ.𝒯.hyp k.t C c.m) f' ∧ c.γ.jet f' ≠ 0 ∧ c.γ.jet f' ∣ c.γ.jet f ∧ (c.first ∨ f' c.γ.χ ≠ 0) ∧
  (∃ᶠ y in σ.𝒯.far 𝔈 k.t C c.m, σ.𝒯.E.val P.ι e' y.2 ≠ 0) ∧ ∀ᶠ y in σ.𝒯.far 𝔈 k.t C c.m, f y.2 * σ.𝒯.E.val P.ι e' y.2 = f' y.2 * σ.𝒯.E.val P.ι e y.2

def 𝓡 : Submodule N.E.κ ((σ.𝒯.G →* Oˣ) → N.E.W) := .span _ {F | ∃ (m : An.Two.Maps σ.𝒯.E N.Λ σ.𝒯.d) (a a' : _), c.IsGood 𝔈 (m.edge a) (m.edge a') ∧
  ∀ᶠ χ in σ.generic, letI v a := algebraMap _ (FractionRing (𝕆 N.E.Λ)) (MC.evAt ((Units.map (algebraMap O N.E.Λ).toMonoidHom).comp χ) (m.mc a))
    F χ = 1 ⊗ₜ (v a * Ring.inverse (v a'))}

def PosGood (U : σ.v.K.fixingSubgroup → Mat (2 * D.b) R) : Prop :=
  ∃ (d r o : ℕ) (β : Module.Basis (Fin d) C R) (V : MatRep σ.v.K.fixingSubgroup (Fin D.N × Fin d) C)
    (z : Fin r → Chars σ.𝒯.G C → BoundedContinuousFunction σ.v.K.fixingSubgroup (Fin D.N × Fin d → C))
    (f : cmType σ.v.K k.t × Fin D.N → Fin r → Chars σ.𝒯.G C → C),
    (∀ g a a', V g a a' = Algebra.leftMulMatrix β (U g a.1 a'.1) a.2 a'.2) ∧ (c.first ∨ o = 0) ∧
    (∀ l, An.HolOn .univ (z l) ∧ ∀ χ, ⇑(z l χ) ∈ L.Blk.cocycles fun g => (χ (σ.𝒯.π g) : C) • V g) ∧
    (∀ j l, An.HolOn (σ.𝒯.hyp k.t C c.m) (f j l) ∧ .X ^ o ∣ c.γ.jet (f j l)) ∧
    (∀ᶠ y in σ.𝒯.far 𝔈 k.t C c.m, ∀ j, Companions₂.InPos k.t V y.2 ⇑(∑ l, f j l y.2 • z l y.2)) ∧
    ∀ (a : _ → C) (y : Fin D.N → C), (∀ g x, ∑ j, ∑ l, ∑ s, a j * (c.γ.jet (f j l)).coeff o * R.r (β s) * z l c.γ.χ g (x, s) =
      ((c.γ.χ (σ.𝒯.π g) : C) • (U g).map R.r *ᵥ y - y) x) → a = 0
end Test

def Site.rep (x : Tay N.E (PlainUniversalRingEmpty O D (2 * D.b)) R) (η : σ.𝒯.G →* R) (s : σ.v.K.fixingSubgroup) : Mat (2 * D.b) R :=
  η (σ.𝒯.π s) • k.rep x.sol.mat (D.B.loc D.K.K σ.v.emb s)

variable (N) in
structure CommonLineData where
  T : D.K.Lev
  r : Companions₂.Retr σ.𝒯 (wildLev D.K) T
  lam : T.LevelClassGroup →ₜ* Multiplicative ℤ_[p]
  g : D.K.G
  α : N.Λ

variable (S N) in
def Site.aims : Filter (CommonLineData N σ) := (Companions₂.mods (wildLev D.K) (k.X ⊔ S)).bind fun T => (residual (Companions₂.CyclotomicRetraction σ.𝒯 (wildLev D.K) (k.X ⊔ S) T)).bind fun r =>
  ⨆ (lam : T.LevelClassGroup →ₜ* Multiplicative ℤ_[p]) (_ : MC.Tame k.X.set ∅ lam), map (fun x : D.K.G × N.Λ => ⟨T, r.1, lam, x.1, x.2⟩)
    (comap (·.2.1) (𝓝 1) ⊓ 𝓟 {x | D.K.ε x.1 = 1 ∧ r.1.φ (T.toCl x.1) = 1 ∧ (lam (T.toCl x.1)).toAdd = 1})

namespace CommonLineData
variable {σ} (a : CommonLineData N σ) (τ : Line k S)

def Via : Prop := (∃ e > (0 : ℕ), (frob P.v ^ e)⁻¹ * a.g ∈ (Subgroup.closure (inertiaOff D.K.G S.set)).topologicalClosure) ∧ (((uP O D Empty _).map P.a).mat a.g).charpoly.IsRoot a.α

structure MatchesLineData : Prop where
  T : τ.T = a.T
  lam : ∀ g, τ.lam (τ.T'.toCl g) = a.lam (a.T.toCl g)
  cl : a.T.toCl (frob τ.q.1) = a.T.toCl a.g
  conj : ∀ (G : Type) [Group G] [Finite G] (f : D.K.G →* G), IsPGroup p G → IsLocallyConstant f → inertiaOff D.K.G S.set ≤ f.ker → IsConj (f (frob τ.q.1)) (f a.g)

def tw {M : Type} [Monoid M] (T : D.K.Lev) (χ : σ.𝒯.G →* M) : T.LevelClassGroup →* M := χ.comp (T.desc (a.r.φ.comp a.T.toCl).toMonoidHom)

def ratio (η : σ.𝒯.G →* R) (θ : Meas R τ.T'.LevelClassGroup) (Q : Polynomial R) (χ : σ.𝒯.G →* Oˣ) : R ⊗[N.E.κ] N.E.W :=
  letI d (ξ : τ.T'.LevelClassGroup → Multiplicative ℤ_[p]) := integ θ fun g => padicIntHom p O (ξ g).toAdd • (τ.twist (a.tw τ.T χ) Q a.α g * a.tw τ.T' η g)
  d τ.ξ * Ring.inverse (d τ.lam)
def Γ (x : Tay N.E (PlainUniversalRingEmpty O D n) R) (η : σ.𝒯.G →* R) := a.ratio τ η (k.KuriharaMeasure τ.T' x.sol.mat) (x.sol.mat (frob τ.q.1) - 1).charpoly

def Fits (r : ℕ) : Prop := ∀ᶠ χ in σ.generic, τ.FitsAll (a.tw τ.T χ) B r ∧ τ.Fits (E := N.E) (a.tw τ.T χ) P.z a.α

variable {P i} {b : ℤ} (𝔈) (c : Test σ P i b)
structure Good (I : Set (σ.𝒯.G →* Oˣ)) (x : Tay N.E (PlainUniversalRingEmpty O D n) R) (η : σ.𝒯.G →* R) (θ : Meas R τ.T'.LevelClassGroup) : Prop where
  meas : IsMeas θ
  unit : ∀ χ ∈ I, IsUnit (τ.der (a.tw τ.T χ) θ (x.sol.dat.Q τ.q) a.α τ.lam)
  mem : OrdinaryEigenvalueData.CoordinatesMem (c.𝓡 𝔈) (a.ratio τ η θ (x.sol.dat.Q τ.q))
end CommonLineData

section
variable (𝔈) (ζ : OrdinaryEigenvalueData 𝔜) (V : ℕ → Ideal (𝔹 O D)) {σ : Site ζ.toKind u} {P i} {b : ℤ} (c : Test σ P i b) (a : CommonLineData N σ) (τ : Line ζ.toKind S)

def OrdGood (z' : PlainUniversalRingEmpty O D n →ₐ[O] N.Λ) : Prop := ∃ I ∈ σ.generic, ∀ {R} (x : Tay N.E _ R) (h : Tay N.E (NormalisedHeckeRing 𝔜 S n) R), x.pt = z' → Above h.f x.f →
  x.sol.toPar = x.const.toPar → a.Good 𝔈 τ c I x 1 (h.f ∘ ζ.ord S n τ.T')

def CritGood (m : ℕ) : Prop := ∃ I ∈ σ.generic, ∀ {R} (x : Tay N.E _ R) (η : σ.𝒯.G →* R) (θ), x.pt = P.a.comp (toK O D Empty _) → onC V S m _ 0 ≤ x.ker →
  (∀ v ∉ DistinguishedWildPrimes D, x.sol.δ v = x.const.δ v) → IsCont N.E.Λ η → (∀ s, η (σ.𝒯.π s) * x.f (σ.chr i s) = algebraMap N.E.Λ R (x.pt (σ.chr i s))) →
  ζ.Crit S x θ → a.Good 𝔈 τ c I x η (θ τ.T')

variable (S B) in
structure IsGen (X : Set (PlainUniversalRingEmpty O D (2 * D.b))) (y : PlainUniversalRingEmpty O D (2 * D.b) →ₐ[O] N.Λ) : Prop where
  le : B.P 0 _ 0 S ≤ RingHom.ker y
  out : ∀ f ∈ X, y f = 0 → f ∈ B.P 0 _ 0 S

variable (C B) in
structure Auto : Prop where
  crit : ∀ {u} (σ : Site ζ.toKind u), ∀ᶠ S in high A, ∃ X : Set _, X.Countable ∧ ∀ (N : Num O C) (P : Pt S N B), IsGen S B X P.a →
    ∀ᶠ b in atTop, ∀ i ≠ Fin.last _, ∀ (c : Test σ P i b) (m), ∀ᶠ a in σ.aims S N, a.Via P → ∀ τ, a.MatchesLineData τ → CritGood 𝔈 ζ V c a τ m
  ord : ∀ {u} (σ : Site ζ.toKind u), ∀ᶠ S in high A, ∃ X : Set _, X.Countable ∧ ∀ (N : Num O C) (P : Pt S N B) (y), IsGen S B X P.a → IsGen S B X y →
    y.comp (comps O D _) = P.a.comp (comps O D _) → ∀ (j : ℤ) (z'), 2 * D.h 0 + 2 ≤ (if ζ.dual then -j else j) → Apart (E := N.E) (frob P.v) z' →
    Linked (E := N.E) 𝔜 S u j y (P.z.comp (toK O D Empty _)) z' →
    ∀ᶠ b in atTop, ∀ i ≠ Fin.last _, ∀ c : Test σ P i b, ∀ᶠ a in σ.aims S N, a.Via P → ∀ τ, a.MatchesLineData τ → OrdGood 𝔈 ζ c a τ z'
end

end ArtinAllFields.EF.LocalAtP.TrivialZeros₂
