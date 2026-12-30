import Mathlib
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerSums.Statement

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

def RelComp : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K] (d : AD l ka K)
    (ga ga' : Matrix (Fin 2) (Fin 2) K) (D D' D'' : B.HDiv ka K) (ξ ξ' ξ'' : B.HPlace ka K → K),
    Rel d ga D ξ D' ξ' → Rel d ga' D' ξ' D'' ξ'' → Rel d (ga' * ga) D ξ D'' ξ''

def RelTr : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K] (d : AD l ka K),
    (∀ V, B.IsUnif V (d.pi V : K)) →
    (∀ (b : K) (D : B.HDiv ka K) (ξ : B.HPlace ka K → K),
      Rel d !![1, b; 0, 1] D ξ D (ξ + PadicSections.K.PrincipalRepartition ka b)) ∧
    ∀ (D : B.HDiv ka K) (ξ ξ' : B.HPlace ka K → K), ξ - ξ' ∈ PadicSections.K.RrA D → Rel d 1 D ξ D ξ'

def RelDiag : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K] (d : AD l ka K),
    (∀ V, B.IsUnif V (d.pi V : K)) →
    ∀ (a δ : K) (Da : B.HDiv ka K), a ≠ 0 → δ ≠ 0 → B.IsDivOf ka K (a / δ) Da →
      ∀ (D : B.HDiv ka K) (ξ : B.HPlace ka K → K), Rel d !![a, 0; 0, δ] D ξ (D - Da) ((a / δ) • ξ)

def Bruhat : Prop :=
  ∀ (K : Type) [Field K] (ga : Matrix (Fin 2) (Fin 2) K), ga.det ≠ 0 → ga 1 0 ≠ 0 →
    ∃ b b' : Matrix (Fin 2) (Fin 2) K, b.det ≠ 0 ∧ b 1 0 = 0 ∧ b'.det ≠ 0 ∧ b' 1 0 = 0 ∧
      ga = b * swapMatrix₅ * b'

def IteratedDifferencesVanish {A R : Type} [AddCommGroup A] [CommRing R] (r : ℕ) (f : A → R) : Prop :=
  ∀ (h : Fin r → A) (x : A), iterDiff r h f x = 0

def PolynomialDegreeMul : Prop :=
  ∀ (A R : Type) [AddCommGroup A] [CommRing R] (r s : ℕ) (f g : A → R),
    IteratedDifferencesVanish (r + 1) f → IteratedDifferencesVanish (s + 1) g → IteratedDifferencesVanish (r + s + 1) (fun x => f x * g x)

def InfinitelyManyPlacesOfFunField : Prop :=
  ∀ (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K], B.IsFunField ka K →
    Infinite (B.HPlace ka K)

def RelInv : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K] (d : AD l ka K)
    (ga ga' : Matrix (Fin 2) (Fin 2) K) (c : K) (D D' : B.HDiv ka K) (ξ ξ' : B.HPlace ka K → K),
    c ≠ 0 → ga' * ga = c • (1 : Matrix (Fin 2) (Fin 2) K) → Rel d ga D ξ D' ξ' → Rel d ga' D' ξ' D ξ

def RelScal : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K] (d : AD l ka K)
    (ga : Matrix (Fin 2) (Fin 2) K) (c : K) (D D' : B.HDiv ka K) (ξ ξ' : B.HPlace ka K → K),
    c ≠ 0 → Rel d ga D ξ D' ξ' → Rel d (c • ga) D ξ D' ξ'

def Mem : Prop :=
  ∀ (ka K : Type) [Field ka] [Field K] [Algebra ka K], FunctionFieldBasicProperties ka K →
    (∀ x : Ide ka K, ideleComponentFamily x ∈ PadicSections.K.RepartitionSpace ka K) ∧ (∀ b : K, PadicSections.K.PrincipalRepartition ka b ∈ PadicSections.K.RepartitionSpace ka K) ∧
      ∀ ξ ∈ PadicSections.K.RepartitionSpace ka K, ∃ D : B.HDiv ka K, ξ ∈ PadicSections.K.RrA D

end FunctionFieldLFunctionRoots
end G
end PadicSections
