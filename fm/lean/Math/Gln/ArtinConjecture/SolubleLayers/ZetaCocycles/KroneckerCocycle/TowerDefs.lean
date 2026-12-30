import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ComplexMultiplication
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.PolarPartsDefs
noncomputable section
open Matrix NumberField IsDedekindDomain Filter Topology Set
open scoped Real ComplexOrder
namespace ArtinSoluble.Z.K
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] (X : CMTypeData k p) {n : Type} [Fintype n]

def zeroAt (S : Set (Pl k)) : Set (n → Af k) := {x | ∀ i, ∀ w ∈ S, x i w = 0}

variable (k n) in
structure Smoothing where
  w : Pl k
  Y : Set (n → w.adicCompletion k)
  Λ : Submodule (𝓞 k) (n → w.adicCompletion k)

namespace Smoothing
variable (S : Smoothing k n)

def trans : Set (n → Af k) := {t | t ∈ zeroAt {S.w}ᶜ ∧ (fun i => t i S.w) ∈ S.Λ}

def Kills (ν : (n → Af k) →₀ ℂ) : Prop :=
  (∀ t ∈ ν.support, t ∈ S.trans) ∧ ∀ y : n → Af k, (fun i => y i S.w) ∈ S.Y → ∑ t ∈ ν.support, ν t * psi k (y ⬝ᵥ t) = 0

def Stable (U : Set (n → Af k)) : Prop := ∀ x ∈ U, ∀ t ∈ S.trans, x + t ∈ U

structure Good (X : CMTypeData k p) : Prop where
  mult : S.w ∈ X.mult
  Λ_compact : IsCompact (S.Λ : Set (n → S.w.adicCompletion k))
  Λ_open : IsOpen (S.Λ : Set (n → S.w.adicCompletion k))
  Y_compact : IsCompact S.Y
  Y_zero : 0 ∉ S.Y
  Y_add : ∀ y ∈ S.Y, ∀ u : n → Af k, (∀ t ∈ S.trans, psi k (u ⬝ᵥ t) = 1) → y + (fun i => u i S.w) ∈ S.Y

end Smoothing

structure IsSchwartz (Z : Set (n → Af k)) (φ : (n → Af k) → ℂ) : Prop where
  const : IsLocallyConstant φ
  compact : HasCompactSupport φ
  zero : ∀ x ∉ Z, φ x = 0

def FourierSupp (w : Pl k) (Y : Set (n → w.adicCompletion k)) (φ : (n → Af k) → ℂ) : Prop :=
  ∀ ν, Smoothing.Kills ⟨w, Y, ⊤⟩ ν → conv ν φ = 0

namespace CMTypeData

variable (n) in
def M : Set (n × X.Φ → ℂ) := range (emb X.Φ)

structure IsLevel (L : Submodule ℤ (n × X.Φ → ℂ)) : Prop where
  lat : IsLat L
  tors : tors L = X.M n
  smul : ∀ (a : 𝓞 k) (x : n → k), emb X.Φ x ∈ L → emb X.Φ ((a : k) • x) ∈ L

def IsConn (L : Submodule ℤ (n × X.Φ → ℂ)) (x : n → k) : Prop :=
  ∀ w ∉ X.conn, ∃ a ∉ w.asIdeal, emb X.Φ ((a : k) • x) ∈ L

def IsEtale (L : Submodule ℤ (n × X.Φ → ℂ)) (x : n → k) : Prop :=
  ∀ w ∈ X.conn, ∃ a ∉ w.asIdeal, emb X.Φ ((a : k) • x) ∈ L

def extend (f : (n → k) → ℂ_[p]) (x : n → Af k) : ℂ_[p] := limUnder ((𝓝 x).comap X.co) f

def tube {L : Submodule ℤ (n × X.Φ → ℂ)} (c : Chart X.ι L) : Set (n → Af k) :=
  closure (X.co '' (emb X.Φ ⁻¹' c.tube))

def IsTube (U : Set (n → Af k)) : Prop := ∃ L, tors L = X.M n ∧ ∃ c : Chart X.ι L, U = X.tube c

def IsLimit (U : Set (n → Af k)) (F : (n → Af k) → ℂ_[p]) : Prop :=
  ∀ ε > 0, ∃ L, tors L = X.M n ∧ ∃ (c : Chart X.ι L) (G : _), IsReg L c.gen G ∧ U ⊆ X.tube c ∧
    ∀ x ∈ U, ‖F x - X.extend (fun y => X.ι (G (emb X.Φ y))) x‖ ≤ ε

def core (U : Set (n → Af k)) : Set (n → Af k) := U ∩ zeroAt X.mixed

def sec (R : Subring ℂ_[p]) (U : Set (n → Af k)) : Set ((n → Af k) → ℂ_[p]) :=
  {F | X.IsLimit (X.core U) F ∧ ∀ x ∈ U ∩ zeroAt X.conn, F x ∈ R}

def HasSpec (S : Smoothing k n) (U : Set (n → Af k)) (F : (n → Af k) → ℂ_[p]) : Prop :=
  ∀ ν, S.Kills ν → ∀ x ∈ X.core U, ∑ t ∈ ν.support, X.ι (ν t) * F (x - t) = 0

def padicAvatarAtRational (F : (n × X.Φ → ℂ) → ℂ) (x : n → k) : ℂ_[p] :=
  MvPolynomial.eval₂ X.ι (fun a : n × X.Φ => (X.Ω a.2 / X.ι (2 * π * Complex.I) - 1) * X.ι (star (emb X.Φ x a)))
    (Classical.epsilon fun P : MvPolynomial (n × X.Φ) ℂ => ∃ m : ℕ, m ≠ 0 ∧
      ∀ a ∈ stdLat X.Φ n, F (emb X.Φ x + m • a) = P.eval (star (m • a)))

def padicAvatar₂ (F : (n × X.Φ → ℂ) → ℂ) : (n → Af k) → ℂ_[p] := X.extend (X.padicAvatarAtRational F)

def IsFin (Z : Set (n → Af k)) : Prop :=
  ∃ Z₀ : Set (n → Af k), IsCompact Z₀ ∧ IsOpen Z₀ ∧ Z = {x | ∃ z ∈ Z₀, x - z ∈ zeroAt X.connᶜ}

def Near (Z : Set (n → Af k)) (P : (n → Af k) → Prop) : Prop := ∃ U, X.IsTube U ∧ Z ⊆ U ∧ ∀ x ∈ X.core U, P x

def stalk (R : Subring ℂ_[p]) (Z : Set (n → Af k)) : Set ((n → Af k) → ℂ_[p]) :=
  {F | ∃ U, X.IsTube U ∧ Z ⊆ U ∧ F ∈ X.sec R U}

def IsParam (Z : Set (n → Af k)) (a : Fin (dim k n) → (n → Af k) → ℂ_[p]) : Prop :=
  (∀ i, a i ∈ X.stalk ⊤ Z) ∧ X.Near Z fun x => (∀ i, ‖a i x‖ ≤ 1) ∧ (x ∉ Z → ∃ i, ‖a i x‖ = 1)

structure IsResidue (Z : Set (n → Af k))
    (μ : ((n → Af k) → ℂ_[p]) → (Fin (dim k n) → (n → Af k) → ℂ_[p]) → ℂ_[p]) : Prop where
  linear : ∀ a, X.IsParam Z a → ∀ F ∈ X.stalk ⊤ Z, ∀ F' ∈ X.stalk ⊤ Z, ∀ c : ℂ_[p], μ (c • F + F') a = c * μ F a + μ F' a
  bound : ∀ a, X.IsParam Z a → ∀ F ∈ X.stalk ⊤ Z, ∀ r : ℝ, 0 ≤ r → X.Near Z (‖F ·‖ ≤ r) → ‖μ F a‖ ≤ r
  ideal : ∀ a, X.IsParam Z a → ∀ F ∈ X.stalk ⊤ Z, ∀ i, μ (a i * F) a = 0
  transform : ∀ a a', X.IsParam Z a → X.IsParam Z a' → ∀ F ∈ X.stalk ⊤ Z, ∀ C : Matrix _ _ ((n → Af k) → ℂ_[p]),
    (∀ i j, C i j ∈ X.stalk ⊤ Z) → (X.Near Z fun x => ∀ i, a' i x = (C *ᵥ a) i x) → μ (F * C.det) a' = μ F a
  witt : ∀ a, X.IsParam Z a → (∀ i, a i ∈ X.stalk (Witt p) Z) → ∀ F ∈ X.stalk (Witt p) Z, μ F a ∈ Witt p

def Presents [DecidableEq n] (Z S : Set (n → Af k)) (α : Frac (n × X.Φ)) (F : (n → Af k) → ℂ_[p])
    (a : Fin (dim k n) → (n → Af k) → ℂ_[p]) : Prop :=
  X.IsParam Z a ∧ ∃ L, tors L = X.M n ∧ ∃ (c : Chart X.ι L) (F₀ : _) (a₀ : _), Z ⊆ X.tube c ∧
    IsPres (X.ord n) (X.M n) (emb X.Φ '' (X.co ⁻¹' S)) α c.gen F₀ a₀ ∧ F = X.padicAvatar₂ F₀ ∧ a = fun i => X.padicAvatar₂ (a₀ i)

def HasValues [DecidableEq n] (Z : Set (n → Af k))
    (μ : ((n → Af k) → ℂ_[p]) → (Fin (dim k n) → (n → Af k) → ℂ_[p]) → ℂ_[p]) (t : Frac (n × X.Φ) →ₛₗ[X.ι] ℂ_[p]) : Prop :=
  ∀ S ⊆ Z, IsCompact S → IsOpen S → ∀ α F a, X.Presents Z S α F a → μ F a = t α

structure Same (X' : CMTypeData k p) : Prop where
  j : X'.j = X.j
  conn : X'.conn = X.conn
  mixed : X'.mixed = X.mixed
  tube : ∀ (n : Type) [Fintype n] (U : Set (n → Af k)), X'.IsTube U ↔ X.IsTube U
  sec : ∀ (n : Type) [Fintype n] (U : Set (n → Af k)) R, X.IsTube U → X'.sec R U = X.sec R U

def kron [DecidableEq n] {V : Type} (H : V → Matrix (n × X.Φ) (n × X.Φ) ℂ) (β : List V → Frac (n × X.Φ) →ₛₗ[X.ι] ℂ_[p])
    (v : Fin (dim k n) → V) (α : Frac (n × X.Φ)) : ℂ_[p] :=
  X.ι (gauss (fun a => H (v ((X.ord n).symm a))) α) + cob (fun s => β s α) (.ofFn v)

end CMTypeData
end ArtinSoluble.Z.K
