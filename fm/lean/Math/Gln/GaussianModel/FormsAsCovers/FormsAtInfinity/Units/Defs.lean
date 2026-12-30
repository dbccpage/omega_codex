import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Defs
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

noncomputable section

namespace FormsAsCovers.Infinity

open MeasureTheory Real
open scoped ContDiff

abbrev Vec (n : ℕ) := Fin n → ℂ

abbrev Atom (n : ℕ) := Fin n → GaussianInt

variable {n : ℕ}

def atomVec (t : Atom n) : Vec n := fun i => (t i : ℂ)

def address (x : Point n) (t : Atom n) : Vec n := (Matrix.of x.1).mulVec (atomVec t)

def alphaAt (x : Point n) (t : Atom n) : ℂ := x.2.2 ⬝ᵥ atomVec t

def len (p : Vec n) : ℝ := √(∑ i, ‖p i‖ ^ 2)

structure Bump {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (φ : V → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  compact : HasCompactSupport φ

def blur (φ : Vec n → ℝ) (v p : Vec n) : ℝ := ∫ ζ : ℂ, exp (-π * ‖ζ‖ ^ 2) * φ (v + ζ • p)

def atomTerm (φ : Vec n → ℝ) (x : Point n) (t : Atom n) (τ : ℝ) : ℝ :=
  exp (-π * (exp (-2 * τ) * ‖alphaAt x t‖ ^ 2)) * blur φ (address x t) (exp τ • x.2.1)

def cellBall (M : ℕ) (t : Atom n) (φ : Vec n → ℝ) (x : Point n) (τ : ℝ) : ℝ :=
  ∑' s : Atom n, atomTerm φ x (t + M • s) τ

open Classical in
def cellIntegrand (M : ℕ) (t : Atom n) (φ : Vec n → ℝ) (x : Point n) (τ : ℝ) : ℝ :=
  cellBall M t φ x τ - if τ ≤ 0 ∧ ∃ s : Atom n, t + M • s = 0 then φ 0 else 0

def cellGreen (M : ℕ) (t : Atom n) (φ : Vec n → ℝ) (x : Point n) : ℝ := ∫ τ, cellIntegrand M t φ x τ

structure Tame (x : Point n) : Prop where
  p_ne : x.2.1 ≠ 0
  alpha_ne : ∀ t ≠ 0, alphaAt x t ≠ 0
  integrable : ∀ M ≠ 0, ∀ t φ, Bump φ → ∫ v, φ v = 0 → Integrable (cellIntegrand M t φ x)

structure Bumps {X : Type} (φ : X → Vec n → ℝ) : Prop where
  bump : ∀ x, Bump (φ x)
  integral : ∀ x, ∫ v, φ x v = 0
  radius : ∃ R, ∀ x v, φ x v ≠ 0 → ‖v‖ ≤ R
  deriv : ∀ k, ∃ C, ∀ x v, ‖iteratedFDeriv ℝ k (φ x) v‖ ≤ C

inductive LeafUnits (M : ℕ) {X : Type} : (X → Point n → ℝ) → Prop
  | const {c : X → ℝ} : (∃ C, ∀ x, |c x| ≤ C) → LeafUnits M fun x _ => c x
  | cell (t : Atom n) {φ : X → Vec n → ℝ} : Bumps φ → LeafUnits M fun x => cellGreen M t (φ x)
  | add {U U' : X → Point n → ℝ} : LeafUnits M U → LeafUnits M U' → LeafUnits M fun x y => U x y + U' x y

def LeafConvex (M : ℕ) (S : Set (Point n)) (h : Point n → ℝ) : Prop :=
  ∃ U : S → Point n → ℝ, LeafUnits M U ∧ ∀ x : S, U x x = h x ∧ ∀ y ∈ S, U x y ≤ h y

def LeafDominates (M : ℕ) (S : Set (Point n)) (H h : Point n → ℝ) : Prop :=
  LeafConvex M S (fun x => H x + h x) ∧ LeafConvex M S fun x => H x - h x

def BoundedLabel (R : ℝ) (x : Point n) : Prop :=
  ‖x.1‖ ≤ R ∧ ∀ v, ‖v‖ ≤ R * ‖(Matrix.of x.1).mulVec v‖

variable (n) in
def leafPatch (R ρ : ℝ) : Set (Point n) := {x | Tame x ∧ BoundedLabel R x ∧ ‖x.2.2‖ * len x.2.1 ≤ ρ}

def logAtom (t : Atom n) (x : Point n) : ℝ := log (‖alphaAt x t‖ * len x.2.1)

variable (n) in
def probe (j : Fin n × Fin n × Bool) : Atom n :=
  Pi.single j.1 1 + Pi.single j.2.1 (if j.2.2 then 1 else ⟨0, 1⟩)

def polar (K : ℝ) (x : Point n) : ℝ := K * log (len x.2.1) +
  ∑ j, (-logAtom (probe n j) x + exp (logAtom (probe n j) x / 16) + (√(-logAtom (probe n j) x))⁻¹)

def HasWeight (κ : ℝ) (h : Point n → ℝ) : Prop :=
  ∀ c d : ℂ, ‖c * d‖ = 1 → ∀ x : Point n, x.2.1 ≠ 0 → h (rescale c d x) = h x + κ * log ‖c‖

def saturate (N : Set (Point n)) : Set (Point n) := {x | ∃ c d : ℂ, ‖c * d‖ = 1 ∧ rescale c d x ∈ N}

def coords (x : Point n) : (Fin n → Fin n → ℂ) × (Fin n → Fin n → ℂ) × (Fin n → Fin n → ℂ) :=
  (x.1, fun i k => x.2.1 i * star (x.2.1 k) / (len x.2.1 : ℂ) ^ 2,
    fun i k => x.2.2 i * star (x.2.2 k) * (len x.2.1 : ℂ) ^ 2)

variable (n) in
structure Polarises (R ρ K : ℝ) (M₀ : ℕ) : Prop where
  pos : 0 < ρ
  convex : ∀ M ≥ M₀, LeafConvex M (leafPatch n R ρ) (polar K)
  sigma : ∀ M ≥ M₀, LeafDominates M (leafPatch n R ρ) (polar K) fun x => log (len x.2.1)
  smooth : ∀ h, ContDiff ℝ 2 h → ∃ C > 0, ∀ M ≥ M₀,
    LeafDominates M (leafPatch n R ρ) (fun x => C * polar K x) fun x => h (coords x)
  atom : ∀ j (ψ : Vec n → ℝ), ContDiff ℝ 2 ψ → ∃ C > 0, ∀ M ≥ M₀,
    LeafDominates M (leafPatch n R ρ) (fun x => C * polar K x)
      fun x => logAtom (probe n j) x * ψ (address x (probe n j))
  label : ∀ h : (Fin n → Fin n → ℂ) → ℝ, ContDiff ℝ 2 h → ∀ ε > 0, ∃ ρ' > 0, ∀ M ≥ M₀,
    LeafDominates M (leafPatch n R ρ') (fun x => ε * polar K x) fun x => h x.1
  near : ∀ (x : Point n) κ h, x.2.1 ≠ 0 → x.2.2 ≠ 0 → HasWeight κ h → ContDiffAt ℝ 2 h x →
    ∃ C > 0, ∃ N ∈ nhds x, ∀ M ≥ M₀,
      LeafDominates M (leafPatch n R ρ ∩ saturate N) (fun x => C * polar K x) h
  flat : ∀ (x : Point n) κ h, x.2.1 ≠ 0 → x.2.2 ≠ 0 → HasWeight κ h → ContDiffAt ℝ 2 h x →
    hessian (fun y => (h y : ℂ)) x = 0 → ∀ ε > 0, ∃ N ∈ nhds x, ∃ M₁, ∀ M ≥ M₁,
      LeafDominates M (leafPatch n R ρ ∩ saturate N) (fun x => ε * polar K x) h

end FormsAsCovers.Infinity
