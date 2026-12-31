import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ThetaFunctionsDefs
noncomputable section
open Matrix NumberField IsDedekindDomain Filter Topology Set
open scoped Real ComplexOrder
namespace ArtinSoluble.Z.K

section
variable {I T R : Type*} [CommRing R]

def ExactAt {A : Type*} [AddCommGroup A] (S N : List I → Set A) (r : ℕ) : Prop :=
  ∀ c : List I → A, (∀ s, s.length = r → c s ∈ S s) → (∀ s, s.length = r + 1 → cob c s ∈ N s) →
    ∃ c' : List I → A, (∀ s, s.length + 1 = r → c' s ∈ S s) ∧ ∀ s, s.length = r → c s - cob c' s ∈ N s

def unaugmented {A : Type*} [Zero A] (S : List I → Set A) : List I → Set A
  | [] => {0}
  | s => S s

def HasSymbol (S : List I → Set (T → R)) (U : List I → Set T) (c : List I → T → R) {d : ℕ} (F : T → R)
    (a : Fin d → T → R) : Prop :=
  ∃ (t : I → Fin d → T → R) (e : List I → T → R), (∀ i j, t i j ∈ S [i]) ∧
    (∀ i, ∀ z ∈ U [i], ∑ j, t i j z * a j z = 1) ∧ (∀ s, s.length + 1 = d → e s ∈ S s) ∧
    ∀ v : Fin d → I, ∀ z ∈ U (.ofFn v), c (.ofFn v) z = F z * (Matrix.of fun i j => t (v i) j z).det + cob e (.ofFn v) z

def conv [AddCommGroup T] {A : Type*} [AddCommGroup A] [Module R A] (ν : T →₀ R) : Module.End R (T → A) :=
  ν.sum fun a c => c • LinearMap.funLeft R A (· - a)

theorem conv_apply [AddCommGroup T] {A : Type*} [AddCommGroup A] [Module R A] (ν : T →₀ R) (F : T → A) (z : T) :
    conv ν F z = ∑ a ∈ ν.support, ν a • F (z - a) := by
  simp [conv, Finsupp.sum]

end

variable {J : Type} [Fintype J] [DecidableEq J] {d : ℕ} (o : Fin d ≃ J)

def Polar (F : (J → ℂ) → ℂ) (a : Fin d → (J → ℂ) → ℂ) (x : J → ℂ) (Q : (J → ℂ) → ℂ) : Prop :=
  ∃ (r : ℕ) (q : (J → Fin (r + 1)) → ℂ) (C : Fin d → Fin d → (J → ℂ) → ℂ) (G : J → (J → ℂ) → ℂ),
    (∀ i j, AnalyticAt ℂ (C i j) x) ∧ (∀ j, AnalyticAt ℂ (G j) x) ∧ (∀ u, Q u = ∑ m, q m * ∏ j, u j ^ (m j).1) ∧
    ∀ᶠ z in 𝓝 x, (∀ i, (z - x) (o i) ^ (r + 1) = ∑ j, C i j z * a j z) ∧
      F z * (Matrix.of fun i j => C i j z).det =
        ∑ m, q m * ∏ j, (-1) ^ (m j).1 * ((m j).1.factorial : ℂ) * (z - x) j ^ (r - m j) + ∑ j, G j z * (z - x) j ^ (r + 1)

structure IsPres (M Z : Set (J → ℂ)) (α : Frac J) (U₀ : Set (J → ℂ)) (F : (J → ℂ) → ℂ) (a : Fin d → (J → ℂ) → ℂ) : Prop where
  reg : ∃ L, tors L = M ∧ IsAff L U₀ ∧ ∀ i, IsReg L U₀ (a i)
  mem : F ∈ natAlg M U₀
  subset : Z ⊆ U₀
  zeros : ∀ z ∈ U₀, (∀ i, a i z = 0) → z ∈ Z
  polar : ∀ x ∈ Z, Polar o F a x (α x)
  support : ∀ x ∉ Z, α x = 0

variable {Γ : Type} [Group Γ] (ρ : Γ →* GL J ℂ) (I : Type) [MulAction Γ I]

structure Atlas where
  L : Submodule ℤ (J → ℂ)
  L_smul : ∀ γ, ∀ a ∈ L, (ρ γ).val *ᵥ a ∈ L
  Z : Set (J → ℂ)
  Z_eq : ∃ s : Finset (J → ℂ), (∀ x ∈ s, x ∈ tors L) ∧ Z = {z | ∃ x ∈ s, z - x ∈ L}
  Z_zero : 0 ∉ Z
  kill : Set ((J → ℂ) →₀ ℂ)
  kill_mem : ∀ ν ∈ kill, ∀ a ∈ ν.support, a ∈ L
  kill_smul : ∀ γ, ∀ ν ∈ kill, ν.mapDomain ((ρ γ).val *ᵥ ·) ∈ kill
  kill_one : ∃ ν ∈ kill, (ν.sum fun _ c => c) = 1
  free : ∀ (γ : Γ) (i : I), γ • i = i → γ = 1
  U : I → Set (J → ℂ)
  aff : ∀ i, IsAff L (U i)
  U_zero : ∀ i, 0 ∈ U i
  U_smul : ∀ γ i, ∀ z ∈ U i, (ρ γ).val *ᵥ z ∈ U (γ • i)
  cover : ⋃ i, U i = Zᶜ

namespace Atlas
variable {ρ I} (A : Atlas ρ I)

def fracs : Submodule ℂ (Frac J) :=
  Submodule.span ℂ {α | ∃ (φ : (J → ℂ) → ℂ) (m : ℕ) (e e' : J → ℕ), m ≠ 0 ∧ (∀ l, ∀ a ∈ A.L, φ (l + m • a) = φ l) ∧
      (∀ l ∉ A.Z, φ l = 0) ∧ α = fun l u => φ l * ∏ j, u j ^ e j * star (l j) ^ e' j} ⊓
    ⨅ ν ∈ A.kill, (conv ν).maxGenEigenspace 0

structure IsCocycle (N : Submodule ℂ (Frac J)) (c : List I → Frac J →ₗ[ℂ] (J → ℂ) → ℂ) : Prop where
  le : N ≤ A.fracs
  stable : ∀ γ, ∀ α ∈ N, push (ρ γ) α ∈ N
  mem : ∀ α ∈ N, ∀ s, s.length = d → c s α ∈ natAlg (tors A.L) (meet A.U s)
  kill : ∀ α ∈ N, ∀ s, s.length = d → ∀ ν ∈ A.kill, ∃ r : ℕ, ∀ z ∈ meet A.U s, (conv (A := ℂ) ν ^ r) (c s α) z = 0
  smul : ∀ α ∈ N, ∀ s, s.length = d → ∀ γ : Γ, ∀ z ∈ meet A.U s,
    c (s.map (γ • ·)) (push (ρ γ) α) ((ρ γ).val *ᵥ z) = c s α z
  cocycle : ∀ α ∈ N, ∀ s, s.length = d + 1 → ∀ z ∈ meet A.U s, cob (fun t => c t α) s z = 0
  polar : ∀ α ∈ N, ∃ U₀ F a, IsPres o (tors A.L) A.Z α U₀ F a ∧
    HasSymbol (fun s => natAlg (tors A.L) (U₀ ∩ meet A.U s)) (fun s => U₀ ∩ meet A.U s) (fun s => c s α) F a

end Atlas
end ArtinSoluble.Z.K
