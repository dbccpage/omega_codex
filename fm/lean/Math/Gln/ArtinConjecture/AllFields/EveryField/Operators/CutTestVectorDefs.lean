import Gln.ArtinConjecture.AllFields.EveryField.Operators.TestVectorDefs
import Gln.ArtinConjecture.AllFields.EveryField.Operators.BoundedChains.Defs
noncomputable section
open scoped Classical Pointwise
open Matrix Module Topology Function
namespace ArtinAllFields.EF.Op.TestVectors₂
open Ch ArtinAllFields.Cx Lc
open scoped ArtinAllFields.Cx.Tr
open Tr (off mem_off)
open ArtinSoluble.L.Loc (Curve Model Z2)
open ArtinSoluble.L.Op (Quad)
open ArtinSoluble.C.Rec (Pole)
open IsLocalRing (maximalIdeal)
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} {K : IntermediateField ℚ ArtinSoluble.Qb} [NumberField K] [Algebra k K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → ArtinSoluble.L.PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} {N : ℕ} [NeZero N]
  [Fact (7 ≤ p)] {Λ : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [ArtinSoluble.PComplete p Λ] [Algebra (Witt p) Λ]
  {𝔰 : Stage Q K F} {A R B : Type} [CommRing A] [Algebra Λ A] [CommRing R] [Ring B] [Algebra R B] {u : P} (τ : 𝔰.Twist Λ A) (S : Set (Pl K)) (M : ℕ)
  (C : Submodule Λ A) (j : Z2 p →+* R) (J : Subgroup (GL (Fin N) (𝒦 u))) (σ H : GL (Fin N) (𝒦 u) → B) (t : (Af K)ˣ → A → Pole p ((F u).Idx N) → B)

def shift (g h : GL (Fin N) (𝒦 u)) (x : (Af K)ˣ) (a : A) (β : Pole p ((F u).Idx N)) : B :=
  ∑ᶠ α, j (𝔈.mat ((F u).mulMat g⁻¹.1 h⁻¹.1) α β) • t (x * 𝔰.X.inc u (g * h).det⁻¹) (τ.ψ (𝔰.X.inc u (g * h).det⁻¹) * a) α

variable (N 𝔰 u) in
def Cond {Y : Type} (f : (Af K)ˣ → Y) : Prop := ∀ g ∈ cong M K N, ∀ x, f (x * part (wild p K \ {𝔰.X.pl u}) g.det) = f x

structure IsVec : Prop where
  cls : IsClassFn S fun x (a : C) => t x a
  cond : Cond N 𝔰 u M fun x (a : C) => t x a
  add : ∀ x, ∀ a ∈ C, ∀ b ∈ C, t x (a + b) = t x a + t x b
  smul : ∀ x (z : Z2 p), ∀ a ∈ C, t x (algebraMap _ Λ (toW ((z : PadicAlgCl p) : ℂ_[p])) • a) = j z • t x a
  cts : ∀ x, ∃ n : ℕ, ∀ a ∈ maximalIdeal Λ ^ n • C, t x a = 0
  null : ∀ x, ∀ᶠ α in .cofinite, ∀ a ∈ C, t x a α = 0
  act : ∀ g ∈ J, ∀ h ∈ J, ∀ x, ∀ a ∈ C, ∀ α, σ h * shift τ j t g h x a α * σ g = t x a α

def conv (x : (Af K)ˣ) (a : A) (α : Pole p ((F u).Idx N)) : B := ∑ᶠ q : _ ⧸ J, H q.out⁻¹ * shift τ j t 1 q.out⁻¹ x a α

def muTest (la : (Af K)ˣ → A) (ℓ : A →+ R) (x : (Af K)ˣ) (a : A) (α : Pole p ((F u).Idx N)) : B :=
  vectorValuedIntegral₂ (fun U => (τ.𝔟 u).mu (F u) τ.s (τ.ψ ∘ 𝔰.X.inc u) (U.indicator fun _ => (1 : A)) α) fun g =>
    ((smulAddHom R B).flip (Set.indicator J σ g)).comp (ℓ.comp (.mulLeft (la (x / 𝔰.X.inc u g.det) * a)))

structure IsType : Prop where
  test : Kron.IsTest .univ (J : Set (GL (Fin N) (𝒦 u)))
  one : σ 1 = 1
  mul : ∀ g ∈ J, ∀ h ∈ J, σ (g * h) = σ h * σ g
  smooth : IsLocallyConstant (Set.indicator J σ)

variable {J σ} [Algebra ℤ_[p] A] {X : Side p K} {S₀ : Set (Pl K)} {L : At N (GL (Fin N) (𝒦 u)) {𝔰.X.pl u}}

structure IsVecOp (Z : ((Af K)ˣ → A → Pole p ((F u).Idx N) → B) → IndOp R X S₀ L J σ ∅) : Prop where
  congr : ∀ t t', (∀ x, ∀ a ∈ C, t x a = t' x a) → Z t = Z t'
  deg : ∀ t, IsVec τ S M C j J σ t → ∀ I, Deg 0 (Z t I)
  nat : ∀ t, IsVec τ S M C j J σ t → (Z t).Nat
  linear : ∀ t t', IsVec τ S M C j J σ t → IsVec τ S M C j J σ t' → ∀ (a : R) I, Z (a • t + t') I = a • Z t I + Z t' I
  comm : ∀ t, IsVec τ S M C j J σ t → ∀ I, ∀ x ∈ BoundedChains.Bdd X M _, d (Z t I x) = Z t I (d x)
  hecke : ∀ t, IsVec τ S M C j J σ t → ∀ H, An.IsHecke J σ H → ∃ h : IndOp R X S₀ L J σ ∅, h.Nat ∧ ∀ I, Deg 1 (h I) ∧ ∀ T : I.V ⟶ I.V,
    (∀ w, T.hom (I.β 1 w) = ∑ᶠ q : _ ⧸ J, I.V.ρ (L.inc q.out) (I.β (H q.out) w)) →
    ∀ x ∈ BoundedChains.Bdd X M _, Sys.map _ _ id (T.hom ∘ ·) (Z t I x) - Z (conv τ j J H t) I x = d (h I x) + h I (d x)
  coeff : ∀ la, IsClassFn S la → Cond N 𝔰 u M la → ∀ ℓ : A →+ R, ContinuousOnFG Λ ℓ → ∃ h : IndOp R X S₀ L J σ ∅, h.Nat ∧ ∀ I, Deg 1 (h I) ∧
    ∀ x ∈ BoundedChains.Bdd X M _, coeff X S (τ.ker X N) (la * τ.tame) ℓ _ x - Z (muTest τ J σ la ℓ) I x = d (h I x) + h I (d x)

end ArtinAllFields.EF.Op.TestVectors₂
