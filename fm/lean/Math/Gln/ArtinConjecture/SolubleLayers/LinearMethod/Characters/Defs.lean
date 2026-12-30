import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.Statement
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.Defs
noncomputable section
namespace ArtinSoluble.L.CharacterCase
open C C.Mix C.Zeta.Flip Filter
open PadicHodge (Qp)
variable {p : ℕ} [Fact p.Prime]

def IsWedge {G R : Type} [CommRing R] {a : ℕ} (χ : G → R) (d : (Option (Fin a ⊕ Fin a) → G) → R) (e h : Fin a → G → R) (x : R) : Prop :=
  ∀ g, (Matrix.of fun i j => Option.elim' (χ - 1) (Sum.elim e h) j (g i)).det = x * d g

section
variable {F : PField p} [FiniteDimensional ℚ_[p] F] {𝒢 : Type} [CommGroup 𝒢] [TopologicalSpace 𝒢] (A : Rec.Ab F 𝒢) {a : ℕ}

def at₀ (χ : Rec.Char p 𝒢) : Iwasawa ℤ_[p] 𝒢 →ₐ[ℤ_[p]] Qp p :=
  @Classical.epsilon _ ⟨(Algebra.ofId _ _).comp (Iwasawa.aug _ _)⟩ fun f => ∀ g, f (Iwasawa.of _ g) = χ g

def univ₀ : MatRep F.fixingSubgroup Unit (Iwasawa ℤ_[p] 𝒢) := .ofChar ((Iwasawa.univChar ℤ_[p] 𝒢).comp A.gal.toMonoidHom)

def IsUniversalCharCocycle (h : F.fixingSubgroup → Iwasawa ℤ_[p] 𝒢) : Prop :=
  (fun g _ => h g) ∈ (univ₀ A).cocycleFam (Iwasawa ℤ_[p] 𝒢) ∅ (Iwasawa ℤ_[p] 𝒢)

abbrev IsDet₀ (d : (Option (Fin a ⊕ Fin a) → F.fixingSubgroup) → Iwasawa ℤ_[p] 𝒢) : Prop := Gal.IsLocDet (Iwasawa ℤ_[p] 𝒢) (univ₀ A) d

def IsWedge₀ (d : (Option (Fin a ⊕ Fin a) → F.fixingSubgroup) → Iwasawa ℤ_[p] 𝒢) (χ : Rec.Char p 𝒢) (e : Fin a → PadicAbsoluteGaloisGroup₂ p → ℂ_[p])
    (h : Fin a → F.fixingSubgroup → ℂ_[p]) (x : ℂ_[p]) : Prop :=
  IsWedge (fun g => χ.toC (A.gal g)) (fun g => (at₀ χ (d g) : ℂ_[p])) (fun i g => e i g.1) h x
end

namespace Places
variable {B : Base p} {K : LimitField p} (P : Places B K) {R W : Type} [CommRing R] [CommRing W] [Algebra ℤ_[p] W] [Algebra W (𝕌 p)]
  {T : Set (Place p)} (z : ArtinSoluble.P.Roots p) (t : Bool) (u : WeightSign B)

variable (W T) in
abbrev Form : Type := (P.EmbeddingIndex → 𝔾 p) → Iwasawa W (Cl K.toSubgroup T)

def tup (x : ∀ i : P.EmbeddingIndex, P.G i.1) (i : P.EmbeddingIndex) : 𝔾 p := B.dec (P.g i.1) (x i).1

structure IsFrame (fr : Frame (halfSystemType B t) K) (e : P.EmbeddingIndex ≃ Fin fr.n) : Prop where
  base : ∀ i, fr.base (e i) = P.g i.1
  s : ∀ i, fr.s (e i) = P.s i.1 (!t) i.2

structure IsForm (F : P.Form W T) : Prop where
  memCocyclesUpdate : ∀ x i, (fun g _ => F (P.tup (Function.update x i g))) ∈
    (MatRep.ofChar ((universalChar W K.toSubgroup T).comp (P.loc i.1).toMonoidHom)).cocycleFam (Iwasawa W (Cl K.toSubgroup T)) ∅
      (Iwasawa W (Cl K.toSubgroup T))
  alt : ∀ x (i j : P.EmbeddingIndex), i ≠ j → i.1 = j.1 → F (P.tup x ∘ Equiv.swap i j) = -F (P.tup x)

def IsComm (x : ∀ i : P.EmbeddingIndex, P.G i.1) : Prop := ∀ i, x i ∈ commutator (P.G i.1)

variable (W T) in
def den (a b : ∀ v, P.G v) : Iwasawa W (Cl K.toSubgroup T) :=
  ∏ v, (Iwasawa.of W (toCl _ T (P.loc v (a v))) - 1) *
    (Iwasawa.of W (toCl _ T (P.loc v (b v))) - algebraMap W _ (algebraMap ℤ_[p] W (eps p (P.loc v (b v)))))

variable (B T) in
structure _root_.ArtinSoluble.L.CharacterCase.Crit (χ : Z.Twist K) (k : GQ → ℤ) : Prop extends IsPt T χ where
  crit : (halfSystemType B t).Crit k
  alg : ∃ S χ', IsAlgSeq B.toZ T χ k S χ'

variable (B) in
structure _root_.ArtinSoluble.L.CharacterCase.IsFar (g : K.toSubgroup) : Prop where
  eps : eps p g = 1
  inf : ∀ T t (χ : Z.Twist K) k, Crit B T t χ k → ¬ IsOfFinOrder (χ g)

def Van {σ : Type} (d : P.LocalDeterminantGenerators (Iwasawa W (Cl K.toSubgroup T))) (F : σ → P.Form W T)
    (Φ : MvPolynomial σ (Iwasawa W (Cl K.toSubgroup T))) : Prop :=
  ∃ r ∈ nonZeroDivisors (Iwasawa W (Cl K.toSubgroup T)), ∀ χ c, Crit B T t χ ((half B t).indicator 1) →
    P.IsCharacterMultivector z t χ ((half B t).indicator 1) (fun v => Mix.ev T W χ ∘ d v) c → Mix.ev T W χ r ≠ 0 →
    Φ.eval₂ (Mix.ev T W χ).toRingHom (fun j => Gal.app (Mix.ev T W χ ∘ F j) (P.glue c)) = 0

variable (W T) in
def HasForm (ω : K.toSubgroup →ₜ* ℤ_[p]ˣ) (x : Iwasawa W (Cl K.toSubgroup T)) : Prop :=
  ∀ d, P.IsDets d → ∃ F, P.IsForm F ∧ P.Values z t u ω d F x

variable (W) in
def HasForms : Prop :=
  ∀ a b, ∃ N > 0, ∀ ω T, IsBranch ω → Wide (halfSystemType B t) K T → Z.UnrOut T ω → P.HasForm W T z t u ω (P.den W T a b ^ N)

structure Legs : Type 1 where
  𝒢 : P.V → Type
  [group : ∀ v, CommGroup (𝒢 v)] [top : ∀ v, TopologicalSpace (𝒢 v)] [zp : ∀ v, IsFiniteZpModule p (𝒢 v)]
  A : ∀ v, Rec.Ab (P.F v) (𝒢 v)
  U : ∀ v, Rec.Unif p (P.F v)
  G : ∀ v, Rec.Cover p (P.F v) (Fin (P.a v))
  x : ∀ v, (G v).X
  base : ∀ v, (G v).IsBase (Rec.emb (P.F v) ∘ P.s v t) (x v)
  ind : ∀ v, ∃ f r b r₀, (G v).IsInd f r b ∧ ∀ τ, τ ∈ Set.range (Rec.emb (P.F v) ∘ P.s v t) ↔ r τ ≡ r₀ [MOD f]

attribute [instance] Legs.group Legs.top Legs.zp

variable {P t}

abbrev Legs.leg (L : P.Legs t) (v : P.V) : Leg p :=
  { K := P.F v, 𝒢 := L.𝒢 v, A := L.A v, U := L.U v, m := P.a v, G := L.G v, s := P.s v t, v := L.x v, base := L.base v, ind := L.ind v }

def Legs.HasVectors (L : P.Legs t) (E : PField p) : Prop :=
  ∃ n₀, ∀ S, IsLev p (fixedGrp K) S → ∀ (q q' : QPlace) (φ φ' : GQ), n₀ < q.char → q.char < q'.char →
    (∀ w ∈ S, w.char ≠ q.char ∧ w.char ≠ q'.char) → Z.IsFrob (fixedGrp K) q φ → Z.IsFrob (fixedGrp K) q' φ' →
    ∃ μ : (∀ v, Rec.Pole p (Fin (P.a v))) → (GQ → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p],
      (∀ a f, Z.IsFn (fixedGrp K) S f → (∀ r : ℝ, (∀ x ∈ fixedGrp K, ‖f x‖ ≤ r) → ‖μ a f‖ ≤ r) ∧
        ((∀ x ∈ fixedGrp K, f x ∈ Rec.CompletedUnramifiedIntegers p E) → μ a f ∈ Rec.CompletedUnramifiedIntegers p E)) ∧
      ∀ χ k (ψ : ∀ v, Rec.Char p (L.𝒢 v)) (l : ∀ v, Rec.Emb p (P.F v) → ℤ) (j : P.V → ℤ), Z.IsChar (fixedGrp K) S χ →
        (∀ x ∈ fixedGrp K, ‖χ x ^ 2 - 1‖ < 1) → C.IsAlg B.toZ (fixedGrp K) χ k → (halfSystemType B t).Crit k →
        (∀ v s, (ψ v).toC ((L.A v).gal s) = χ (toAbsoluteGalois p (P.loc v s))) → (∀ v, (L.leg v).Crit (ψ v) (l v)) →
        pair (μ · χ) (fun v => (L.leg v).vec z (ψ v) (l v) (j v)) =
          (1 - χ φ) * (1 - χ φ' / algebraMap ℚ_[p] ℂ_[p] (eps p (ofAbsGaloisRat p φ') : ℤ_[p])) * ((u.u k : ℤ) * (halfSystemType B t).val (fixedGrp K) S ∅ χ)

end ArtinSoluble.L.CharacterCase.Places
