import Gln.AnabelianGeometry.TeichmullerForms.Theta.Nilsequences.Defs
import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta.Holomorphic
open Filter Topology Nil Siegel

variable {p : ℕ} [Fact p.Prime] {U m : Type} [NormedAddCommGroup U] [NormedSpace ℚ_[p] U]

def IsNear (N : ℕ) (x : ℚ_[p]) (r : ℚ) : Prop := r / N ∈ awayInt p ∧ ‖(x - r) / N‖ ≤ 1

def approach (ι : U →ₗ[ℚ_[p]] m → ℚ_[p]) (x : m → ℝ) : Filter (U × (m → ℚ)) :=
  comap (fun n i => (n.2 i : ℝ)) (𝓝 x) ⊓ ⨅ N : ℕ, 𝓟 {n | ∀ i, IsNear N (ι n.1 i) (n.2 i)}

def line (n : m → ℂ) : ℂ →L[ℝ] m → ℝ :=
  Complex.reCLM.smulRight (fun i => (n i).re) + Complex.imCLM.smulRight fun i => (n i).im

variable [Fintype m]

def weylReal (a : m ⊕ m → ℝ) (f : (m ⊕ m → ℝ) → ℂ) (x : m ⊕ m → ℝ) : ℂ := e (-pairing x a / 2 : ℝ) * f (x + a)

def Annihilates (n : m ⊕ m → ℂ) (f : (m ⊕ m → ℝ) → ℂ) : Prop :=
  ∀ a, DifferentiableAt ℂ (fun t => weylReal a f (line n t)) 0

def HasLevel (N : ℕ) (f : (m ⊕ m → ℝ) → ℂ) : Prop := ∀ k : m ⊕ m → ℤ, weylReal (fun i => N * k i) f = f

def thetaSpan (τ : Matrix m m ℂ) : Submodule ℂ ((m ⊕ m → ℝ) → ℂ) :=
  .span ℂ (Set.range fun a : m ⊕ m → ℚ => weylReal (fun i => a i) (realTheta τ))

variable (ι : U →ₗ[ℚ_[p]] m ⊕ m → ℚ_[p]) (F : U → ℂ)

structure IsSection : Prop where
  pairing_eq : ∀ y z, pairing (ι y) (ι z) = 0
  independent : LinearIndependent ℚ fun i => LinearMap.proj i ∘ₗ ι
  isNilsequence : IsNilsequence (thetaCurvature ι) F
  hasBase : HasBase (coordSpan ι) (thetaCurvature ι) F

def automorphy (n : U × (m ⊕ m → ℚ)) : ℂ := stdChar p (-pairing (fun i => (n.2 i : ℚ_[p])) (ι n.1) / 2)

def HasRealForm (f : (m ⊕ m → ℝ) → ℂ) : Prop :=
  ∀ x, Tendsto (fun n => automorphy ι n * F n.1) (approach ι x) (𝓝 (f x))

def realForm (x : m ⊕ m → ℝ) : ℂ := limUnder (approach ι x) fun n => automorphy ι n * F n.1

def IsThetaFunction : Prop :=
  ∃ τ ∈ upperHalfSpace m, ∃ f ∈ thetaSpan τ, HasRealForm ι F f ∧ ∃ N > 0, HasLevel N f ∧
    ∀ n : U × (m ⊕ m → ℚ), (∀ i, IsNear N (ι n.1 i) (n.2 i)) → automorphy ι n * F n.1 = f fun i => n.2 i

def RatiosDependent {k : Type} [Field k] (F : U → k) (t : ℕ) : Prop :=
  ∀ a b : Fin (t + 1) → U, ∃ P : MvPolynomial (Fin (t + 1)) k, P ≠ 0 ∧
    ∀ᶠ y in conull U, P.eval (fun i => F (y + a i) / F (y + b i)) = 0

end MainClauses.AnabelianReciprocity.Forms.Theta.Holomorphic
