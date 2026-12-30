import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Theorems.Statement
import Gln.ArtinConjecture.AllFields.BaseChange.Main.Statement
import Gln.ArtinConjecture.AllFields.BaseChange.Main.Defs
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.RestrictionDefs
noncomputable section
namespace ArtinAllFields.EisensteinLadder
open ArtinSoluble Gal IsLocalRing EisensteinContinuation₃
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {O R : Type} [CommRing O] [IsCoef p O] [CommRing R]
  (Th : Theory E O) (n : ℕ) (A : Set (Place p))

structure Site (S : F.Lev) : Type 1 where
  𝒜 : Base O (n + 1) (.std F A) S
  Γ : GenericLocalData Th 𝒜

structure Hyp : Prop where
  one : Th.ComplexesTheorems
  two : Th.BaseChangeTheorems
  ih : ∀ {F : Fld E}, F.F1 → ∀ {S : F.Lev}, S.IsDeep → S.Large → ∀ k ≤ n, Th.IsGalois S k
  symbols : ∀ {F : Fld E} {A} {S : F.Lev} (σ : Site Th n A S), ∀ 𝒬 ∈ BaseChange₃.fresh F,
    ∃ Q : Finset F.Prime, (∀ w ∈ Q, w.place.prime F.G ⊆ 𝒬) ∧ σ.Γ.Symbols Q

def Laws : Prop := ∀ {F : Fld E} {A} {S : F.Lev} (σ : Site Th n A S), σ.Γ.ContinuationLaw

def Mode (c : ℕ) : Prop := c = p ∨ c = 0 ∧ Laws Th n

def Dom (S T : F.Lev) : Prop := ∃ V, S ≤ V ∧ V ≤ T ∧ Ready (n + 1) (.std F A) V ∧ S.InfOrder S V ∧ V.InfOrder V T

variable (F O) in
abbrev Fam : Type 1 := ∀ (S : F.Lev) (R : Type) [CommRing R] [IsLocalRing R], Pt O (S.Tor (n + 2)) R → R

variable (p) in
abbrev Coef : Type := MvPolynomial (Fin (n + 1) ⊕ 𝔾 p × Fin (n + 2) × Fin (n + 2)) ℤ

variable {n}

open Classical in
def Coef.ev (P : GPt F (n + 1) R) : Coef p n →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) <|
  Sum.elim P.t fun a => if h : a.1 ∈ F.G then (P.x ⟨a.1, h⟩).y a.2.1 a.2.2 else 0

def Coef.IsSupportedOnFieldGroup (G : Coef p n) (F : Fld E) : Prop := ∀ a, .inr a ∈ G.vars → a.1 ∈ F.G

structure OnChain [IsLocalRing R] {S : F.Lev} {N : ℕ} (x : Pt O (S.Tor N) R) : Prop where
  on : Th.IsPointOfSheet x
  deep : S.IsDeep
  large : S.Large
  chain : S.IsChain (S.ratios x.centre)

structure Fam.Ok (f : Fam F O n) (S B : F.Lev) : Prop where
  map : ∀ T, S ≤ T → T ≤ B → ∀ {R R' : Type} [CommRing R] [IsLocalRing R] [CommRing R'] [IsLocalRing R']
    (x : Pt O (T.Tor (n + 2)) R) (g : R →+* R'), OnChain Th x → Th.IsPointOfSheet (x.map g) → f T R' (x.map g) = g (f T R x)
  adm : ∀ T, S ≤ T → T ≤ B → ∀ {R : Type} [CommRing R] [IsLocalRing R] (x : Pt O (T.Tor (n + 2)) R), OnChain Th x →
    Th.IsSheet (.univ O _) x → f T R x ∈ Th.Adm x .univ
  lower : ∀ T V, S ≤ T → T ≤ V → V ≤ B → ∀ {R : Type} [CommRing R] [IsLocalRing R] (x : Pt O (V.Tor (n + 2)) R),
    OnChain Th x → V.Unr T x → OnChain Th (x.pull (T.toTor V _ le_rfl)) → f V R x = f T R (x.pull (T.toTor V _ le_rfl))

def Fam.IsPull (f : Fam F O n) (f' : Fam F' O n) {S : F.Lev} {S' : F'.Lev} {ψ} (h : S.HasStep S' ψ) : Prop :=
  ∀ {R : Type} [CommRing R] [IsLocalRing R] (x : Pt O (S.Tor (n + 2)) R), OnChain Th x → S.IsTransverse (S.ratios x.centre) ψ →
    OnChain Th (x.pull (S'.toTor S _ h.step.le)) → f' S' R (x.pull (S'.toTor S _ h.step.le)) = f S R x

variable (F) in
def heckeFam (H : MvPolynomial (HVar p (n + 2)) ℤ) : Fam F O n :=
  fun _ R _ _ x => MvPolynomial.eval₂Hom (Int.castRingHom R) (Th.heckeVariableValue x) H

structure IsSymmetry (P : GPt F (n + 1) R) (ξ : Derivation ℤ R R) (β : R) : Prop where
  t : ∀ j, ξ (P.t j) = if j = .last n then -β * P.t j else 0
  δ : ∀ v, Wild v → ∀ g ∈ Dec v, ∀ i, ξ (P.δ v i g) = 0
  η : ∀ w i, ξ (P.η w i) = 0
  charpoly : ∀ g i, ξ ((P.mat g).charpoly.coeff i) = 0

def edge (col : Bool) (y : Mat n R) : Mat n R :=
  .of fun i l => if i ≠ l ∧ (if col then l else i) = Fin.last n then y i l else 0

namespace Site
variable {Th A} {S : F.Lev} (σ : Site Th n A S) {ι : Type} [Fintype ι]

abbrev t : σ.Γ.X := σ.Γ.u σ.Γ.a
abbrev val (f : Fam F O n) : σ.Γ.X := f S _ σ.Γ.x
abbrev Ord (m : ℕ) (f : Fam F O n) : Prop := σ.t ^ m ∣ σ.val f
def form (m : ℕ) (G : ι → Coef p n) (f : ι → Fam F O n) : σ.Γ.C :=
  ∑ i, σ.Γ.c (Coef.ev σ.𝒜.P (G i)) * σ.Γ.lead m (σ.val (f i))
def ideal (c : ℕ) : Ideal σ.𝒜.A := .span {(c : σ.𝒜.A), σ.𝒜.P.t (.last n)}
def IsSym (e c : ℕ) (r : σ.Γ.C) (s : σ.𝒜.A) : Prop := (p ^ e * c : σ.Γ.C) ∣ r - p ^ e * σ.Γ.c s

structure IsPoint [Algebra O R] (c : ℕ) (y : σ.𝒜.A →ₐ[O] R) : Prop where
  isLocalHom : IsLocalHom y.toRingHom
  c : (c : R) = 0
  t : y (σ.𝒜.P.t (.last n)) = 0

def IsBlindFlagInvariantSymbol (c : ℕ) (s : σ.𝒜.A) : Prop :=
  ∀ {R : Type} [CommRing R] [IsLocalRing R] [IsArtinianRing R] [Algebra O R] (y : σ.𝒜.A →ₐ[O] R), σ.IsPoint c y →
    ∀ d ∈ Der y.toRingHom ∅, Still (σ.𝒜.P.map y) (σ.𝒜.P.map d) → d s = 0

def Transports {S' : F'.Lev} (σ' : Site Th n A S') {ψ} (h : S.HasStep S' ψ) : Prop :=
  ∀ {c}, Mode Th n c → ∀ {ι : Type} [Fintype ι] (G : ι → Coef p n) (f : ι → Fam F O n) (f' : ι → Fam F' O n) (m e : ℕ),
    (∀ i, (G i).IsSupportedOnFieldGroup F') → (∀ i, Fam.Ok Th (f i) S S) → (∀ i, Fam.Ok Th (f' i) S' S') → (∀ i, Fam.IsPull Th (f i) (f' i) h) →
    (∀ i, σ.Ord m (f i)) → (∀ i, σ'.Ord m (f' i)) → ∀ s s', σ.IsSym e c (σ.form m G f) s → σ'.IsSym e c (σ'.form m G f') s' →
    ∀ {R : Type} [CommRing R] [IsLocalRing R] [IsArtinianRing R] [Algebra O R] (y : σ.𝒜.A →ₐ[O] R) (y' : σ'.𝒜.A →ₐ[O] R),
      σ.IsPoint c y → σ'.IsPoint c y' → ResStep A ψ (σ.𝒜.P.map y) (σ'.𝒜.P.map y') → y s = y' s'
end Site

def newton (N : ℕ) (a : ℕ → R) : ℕ → R
  | 0 => N
  | k + 1 => -(k + 1 : R) * a (k + 1) - ∑ i : Fin k, a (k - i) * newton N a (i + 1)

structure CycAt [IsLocalRing R] {S : F.Lev} {N : ℕ} (x : Pt O (S.Tor N) R) (d : R) : Prop where
  pow : ∀ v w g (k : ℕ), FrobIs S v g → FrobIs S w (g ^ k) →
    d ∣ (Th.hecke x (F.prime w)).coeff 1 + newton N (Th.hecke x (F.prime v)).coeff k
  loc : ∀ v ∈ S, ∀ w, ∀ g ∈ v.D, FrobIs S w g → d ∣ (Th.hecke x (F.prime w)).coeff 1 - (S.locPoly x v g).coeff 1

variable (n) in
def Cyc (m : ℕ) : Prop := ∀ {F : Fld E} {A} {S : F.Lev} (σ : Site Th n A S), CycAt Th σ.Γ.x (σ.t ^ m)

end ArtinAllFields.EisensteinLadder
