import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Character

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta.Nil
open Filter Topology Module Siegel ComplexConjugate
open scoped BigOperators TensorProduct

section means
variable {Γ 𝕜 : Type*} [RCLike 𝕜]

structure Sample (Γ : Type*) where
  ι : Type
  [fintype : Fintype ι]
  [nonempty : Nonempty ι]
  pt : ι → Γ

attribute [instance] Sample.fintype Sample.nonempty

def Sample.avg (A : Sample Γ) (f : Γ → 𝕜) : 𝕜 := 𝔼 i, f (A.pt i)

def Bounded (f : Γ → 𝕜) : Prop := ∃ C, ∀ y, ‖f y‖ ≤ C

def supNorm (f : Γ → 𝕜) : ℝ := ⨆ y, ‖f y‖

def IsUniformLimit (P : (Γ → 𝕜) → Prop) (f : Γ → 𝕜) : Prop :=
  ∀ ε > 0, ∃ g, P g ∧ ∀ y, ‖f y - g y‖ ≤ ε

variable [AddCommGroup Γ]

def HasMean (f : Γ → 𝕜) (c : 𝕜) : Prop :=
  ∀ ε > 0, ∃ A : Sample Γ, ∀ y, ‖A.avg (fun a => f (y + a)) - c‖ ≤ ε

def mean (f : Γ → 𝕜) : 𝕜 := Classical.epsilon (HasMean f)

variable (Γ) in
def conull : Filter Γ := generate {s | HasMean (sᶜ.indicator 1) (0 : ℝ)}

end means

variable {p : ℕ} [Fact p.Prime] {U V X : Type*} [NormedAddCommGroup U] [NormedSpace ℚ_[p] U]
  [NormedAddCommGroup V] [NormedSpace ℚ_[p] V]

def character (ξ : Dual ℚ_[p] U) (y : U) : ℂ := stdChar p (ξ y)

variable (p U) in
abbrev Curvature := Dual ℚ_[p] U ⊗[ℚ] Dual ℚ_[p] U

def cross (f g : V →ₗ[ℚ_[p]] U) : Curvature p U →ₗ[ℚ] Curvature p V :=
  TensorProduct.map (f.dualMap.restrictScalars ℚ) (g.dualMap.restrictScalars ℚ)

abbrev pull (f : V →ₗ[ℚ_[p]] U) : Curvature p U →ₗ[ℚ] Curvature p V := cross f f

def contract : Dual ℚ (Dual ℚ_[p] U) →ₗ[ℚ] Curvature p U →ₗ[ℚ] Dual ℚ_[p] U :=
  TensorProduct.uncurry _ _ _ _ ∘ₗ LinearMap.smulRightₗ.flip LinearMap.id

def support (ω : Curvature p U) : Submodule ℚ (Dual ℚ_[p] U) := LinearMap.range (contract.flip ω)

def value (y z : U) : Curvature p U →ₗ[ℚ] ℚ_[p] :=
  TensorProduct.lift ((LinearMap.mul ℚ ℚ_[p]).compl₁₂ (LinearMap.applyₗ' ℚ y) (LinearMap.applyₗ' ℚ z))

structure IsIsotropic (ω : Curvature p U) : Prop where
  comm : TensorProduct.comm ℚ _ _ ω = -ω
  value : ∀ y z, value y z ω = 0

def bohr (Λ : Submodule ℚ (Dual ℚ_[p] U)) : Filter (U × Dual ℚ (Dual ℚ_[p] U)) :=
  ⨅ ξ ∈ Λ, comap (fun n => (n.2 ξ : ℝ)) (𝓝 0) ⊓ 𝓟 {n | n.2 ξ ∈ awayInt p ∧ ‖ξ n.1 - n.2 ξ‖ ≤ 1}

def weyl (ω : Curvature p U) (n : U × Dual ℚ (Dual ℚ_[p] U)) (F : U → ℂ) (y : U) : ℂ :=
  stdChar p (-(contract n.2 ω y + contract n.2 ω n.1 / 2)) * F (y + n.1)

def HasBase (Λ : Submodule ℚ (Dual ℚ_[p] U)) (ω : Curvature p U) (F : U → ℂ) : Prop :=
  TendstoUniformly (fun n => weyl ω n F) F (bohr Λ)

structure IsNilsequence (ω : Curvature p U) (F : U → ℂ) : Prop where
  bounded : Bounded F
  isotropic : F ≠ 0 → IsIsotropic ω
  hasBase : HasBase ⊤ ω F

variable (p) in
def IsNilSum (F : U → ℂ) : Prop :=
  ∃ (s : Finset (Curvature p U)) (G : Curvature p U → U → ℂ),
    (∀ ω, IsNilsequence ω (G ω)) ∧ ∀ y, F y = ∑ ω ∈ s, G ω y

variable (p) in
def IsNil (F : U → ℂ) : Prop := IsUniformLimit (IsNilSum p) F

variable (p) in
def IsAlmostNil (F : U → ℂ) : Prop :=
  Bounded F ∧ ∃ G, IsNil p G ∧ Tendsto (fun y => F y - G y) (conull U) (𝓝 0)

variable (p) in
def nilPart (F : U → ℂ) : U → ℂ :=
  Classical.epsilon fun G => IsNil p G ∧ Tendsto (fun y => F y - G y) (conull U) (𝓝 0)

def IsComponent (ω : Curvature p U) (F G : U → ℂ) : Prop :=
  IsNilsequence ω G ∧ ∀ K, IsNilsequence ω K → HasMean (fun y => (F y - G y) * conj (K y)) 0

open Classical in
def component (ω : Curvature p U) (F : U → ℂ) : U → ℂ :=
  if h : ∃ G, IsComponent ω F G then h.choose else 0

variable (p) in
structure IsNilFamily (G : X → U → ℂ) : Prop where
  nil : ∀ x, ∃ ω : Curvature p U, IsNilsequence ω (G x)
  bounded : ∃ C, ∀ x y, ‖G x y‖ ≤ C
  periodic : ∀ᶠ a in 𝓝 0, ∀ x, Function.Periodic (G x) a

variable (p) in
def AreMixtures (F : X → U → ℂ) : Prop :=
  ∃ K : Set (U → ℂ), IsCompact K ∧ IsNilFamily p ((↑) : K → U → ℂ) ∧
    ∀ x a, (fun y => F x (y + a)) ∈ closure (convexHull ℝ K)

variable (p) in
def IsMixture (F : U → ℂ) : Prop := AreMixtures p fun _ : Unit => F

variable (p) in
def IsMixtureSupport (S : Set U) : Prop :=
  ∃ F, IsMixture p F ∧ (∃ c > 0, ∀ y ∈ S, c ≤ ‖F y‖) ∧ ∀ y ∉ S, F y = 0

variable {n : Type} [Fintype n]

def coordSpan (ι : U →ₗ[ℚ_[p]] n → ℚ_[p]) : Submodule ℚ (Dual ℚ_[p] U) :=
  Submodule.span ℚ (Set.range fun i => LinearMap.proj i ∘ₗ ι)

def thetaCurvature (ι : U →ₗ[ℚ_[p]] n ⊕ n → ℚ_[p]) : Curvature p U :=
  ∑ i, ((LinearMap.proj (.inl i) ∘ₗ ι) ⊗ₜ (LinearMap.proj (.inr i) ∘ₗ ι) -
    (LinearMap.proj (.inr i) ∘ₗ ι) ⊗ₜ (LinearMap.proj (.inl i) ∘ₗ ι))

end MainClauses.AnabelianReciprocity.Forms.Theta.Nil
