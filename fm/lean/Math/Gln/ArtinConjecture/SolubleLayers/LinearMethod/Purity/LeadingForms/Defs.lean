import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.SystemDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.CoefficientLists
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Kurihara.LeadingTerm
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Lines.AuxiliaryPrimesDefs
noncomputable section
namespace ArtinSoluble.L.Purity₂
variable {p : ℕ} [Fact p.Prime] {C ι κ σ : Type} [NontriviallyNormedField C]

structure Site (Z : Sys p C) (ι : Type) where
  S : Set (Place p)
  q : ι → Marked p
  level : IsLevel Z.K S
  deep : ∀ i, (q i).IsDeep Z.K
  notMem : ∀ i, (q i).w ∉ S
  inj : ∀ i j, ∀ g ∈ Z.K, g • (q i).w = (q j).w → i = j

namespace Site
variable {Z : Sys p C} (E : Site Z ι) (L N M : Subgroup (𝔾 p)) (χ : 𝔾 p → Cˣ)

def P : Set (Place p) := ⋃ i, (E.q i).w.prime Z.K

def Q : Set (Marked p) := {z | ∃ i, ∃ g ∈ Z.K, g • E.q i = z}

def T : Set (Place p) := E.S ∪ E.P

structure Thru : Prop where
  twist : Z.Twist Z.K E.S χ
  root : ∀ z ∈ E.Q, (Z.H Z.K z.w).eval (χ z.φ : C) = 0

structure Fld : Prop where
  ok : Z.Ok N
  wide : Z.Wide N E.S
  unram : UnramOutside Z.K N E.S
  onto : ∀ L : LimitField p, N ≤ L → L ≤ Z.K → ArtinSoluble.Aux.Onto L.toSubgroup ℤ_[p] (pPlaces p ∪ E.P) E.S

structure Arc (y : 𝔾 p → ℤ_[p]) : Prop where
  hom : IsHom L E.T y
  triv : TrivAt L (pPlaces p) y
  frob : ∀ z ∈ E.Q, ∀ d : ℕ, z.φ ^ d ∈ L → y (z.φ ^ d) = -d

structure Reps (w : κ → Marked p) : Prop where
  mem : ∀ i, w i ∈ E.Q
  reps : IsReps L E.P fun i => (w i).w

structure Aux : Prop extends E.Fld N where
  free : ∀ (g : 𝔾 p) (r : Z.B.X), g • r = r → g = 1
  galois : Galois N Z.K
  galoisM : Galois M Z.K
  le : N ≤ M
  leω : M ≤ Z.Kω
  sep : ∀ v ∈ E.P, ∀ v' ∈ E.P, (∀ g ∈ Z.Kω, g • v ∈ v.prime N ↔ g • v' ∈ v'.prime N) → v' ∈ v.prime Z.Kω
  index : N.relIndex M = p
  nonSplit : ∀ v ∈ pPlaces p, ∀ g ∈ M, g • v ∈ v.prime N
  split : ∀ v ∈ pPlaces p, ∃ g ∈ Z.K, g • v ∉ v.prime N
  top : ∃ (y : 𝔾 p → ℤ_[p]) (n : ℕ), IsHom Z.K E.S y ∧ TrivAt Z.K E.P y ∧ ∀ g ∈ M, g ∈ N ↔ (p : ℤ_[p]) ^ n ∣ y g

structure Full (y : 𝔾 p → σ → ℤ_[p]) : Prop where
  hom : IsHom Z.K E.S y
  triv : TrivAt Z.K E.P y
  full : ∀ ψ, Toral Z.K E.S E.P ψ → ∃ θ : Disc p C σ, ∀ g ∈ Z.K, tw y θ g = ψ g

variable [NormedAlgebra ℚ_[p] C] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def IsLead (w : κ → Marked p) (x : Z.B.Pt) (A : Finset κ → C) : Prop := ∀ y, E.Arc L y →
  Crys.Lead (fun ξ => Z.z L E.T (χ * tw y ξ) x) (Fintype.card κ) (G.ev A fun i => algebraMap ℚ_[p] C (y (w i).τ))

structure Shows (w : κ → Marked p) (x : Bool → Z.B.Pt) (A : Bool → Finset κ → C) : Prop extends E.Reps L w where
  lead : ∀ b, ∃ c : C, c ≠ 0 ∧ E.IsLead L χ w (x b) (c • A b)

def Rows {r : ℕ} (ρ : Fin r → Z.B.X) (x : Bool → Z.B.Pt) : Prop := ∀ a, x true a ≠ x false a → ∃ i, a ∈ orb L (ρ i)

structure Sees (x : Bool → Z.B.Pt) : Prop where
  inv : ∀ b, Inv Z.K.toSubgroup (x b)
  seen : ∃ (r : ℕ) (ρ : Fin r → Z.B.X), Rows Z.K ρ x ∧ (∀ s, ∃ i, s ∈ orb Z.K.toSubgroup (Z.B.slot (ρ i))) ∧
    ∃ (ιω κ : Type) (_ : Fintype ιω) (_ : DecidableEq ιω) (_ : Fintype κ) (_ : DecidableEq κ) (wω : ιω → Marked p) (w : κ → Marked p)
      (π : κ → ι) (πω : κ → ιω) (a : _) (A : _), E.Reps Z.Kω wω ∧ (∀ j, (w j).w ∈ (E.q (π j)).w.prime Z.K) ∧
      (∀ j, (w j).w ∈ (wω (πω j)).w.prime Z.Kω) ∧ E.Shows Z.K χ E.q x a ∧ E.Shows N χ w x A ∧ Seen r π πω a A

def Pairs (x : Bool → Z.B.Pt) : Prop :=
  ∀ L, N ≤ L → Z.Ok L → Galois L Z.K → ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (w : κ → Marked p) (π : κ → ι) (Δ : Set (Equiv.Perm κ)) a A
    (r r' : ℕ) (ρ : Fin r → Z.B.X) (ρ' : Fin r' → Z.B.X), Rows Z.K ρ x → Rows L ρ' x → (∀ j, (w j).w ∈ (E.q (π j)).w.prime Z.K) →
    (∀ δ ∈ Δ, ∃ g ∈ Z.K, ∀ j, g • (w j).w ∈ (w (δ j)).w.prime L) → E.Shows Z.K χ E.q x a → E.Shows L χ w x A → StablePair r r' π Δ a A

def Gauss (w : κ → Marked p) : Prop :=
  ∀ (ρ : Type) [Fintype ρ] [DecidableEq ρ] (s : ρ → Z.B.S) (φ : ρ → Z.B.X → C), (∀ i, Z.B.IsRow L χ (s i) (φ i)) →
    ∃ (c : C) (G₀ : Matrix (κ ⊕ ρ) (κ ⊕ ρ) C) (G₁ : κ → κ ⊕ ρ → C) (G₂ : Z.B.S → Z.B.Pt →ₗ[C] κ ⊕ ρ → C),
      ∀ (e : ρ → Z.B.Pt) A, (∀ i, Z.B.IsCol L χ (s i) (e i)) → E.IsLead L χ w (∑ i, φ i • e i) A → ∀ t : κ → C,
        G.ev A t = c * (G₀ + .of (Sum.elim (fun j => t j • G₁ j) fun i => G₂ (s i) (e i))).det

end Site
end ArtinSoluble.L.Purity₂
