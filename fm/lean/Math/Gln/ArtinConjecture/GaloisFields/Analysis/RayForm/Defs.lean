import Gln.ArtinConjecture.GaloisFields.Statements.ZetaCocycle.DifferentialForms
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGalois.RayForm
open ArtinGalois.Z

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

def rayForm₂ (X : Setup K N) (b : X.ι ≃ Fin X.q ⊕ Fin X.q' ⊕ Unit) (φ : Setup.Test (K := K) (N := N)) (z' : X.SimplexChains X.q)
    (x' : X.H) (a' : FiniteAdelicGeneralLinear₂ K N) (u : Fin X.q' → X.H) (v : X.δ → ℂ) : ℂ :=
  z'.sum fun c' v' => ∫ t in Setup.simp X.q, ∫ r in Set.Ioi (0 : ℝ), ∑' l : GL (Fin N) K,
    let x := X.pt c'.2 t; let y := r • x'
    let w : X.ι → X.H × X.H := fun i => Sum.elim (fun j => (c'.2 j.succ - c'.2 0, 0))
      (Sum.elim (fun j => (0, r • u j)) fun _ => (0, x')) (b i)
    φ (c'.1⁻¹ * iK K N l * a').val * cexp (-∑ σ : X.Φ, (X.u x y l σ * l.val.map σ.1).trace) *
      (Matrix.of fun i j : X.ι => X.du x y l (w i) j.1 j.2.1 j.2.2).det * (v' ⬝ᵥ X.Q x y l *ᵥ v)

def RayFormIsClosedForm : Prop := DifferentialFormLemmas → T1a → ThetaDecayAtZero → T2 → PullbackHasSum →
  ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N) b φ (z' : X.SimplexChains X.q), X.IsTest φ → X.Cycle true z' →
    ∃ β : X.ValuedDifferentialForm X.q', X.Closed0 true β ∧ ∀ x' ∈ X.cone, ∀ a' u v, β x' a' u ⬝ᵥ v = rayForm₂ X b φ z' x' a' u v

def RayFormIntegralEqCellSum : Prop := T1a → ThetaDecayAtZero → T2 → PullbackHasSum →
  ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N) b φ (z' : X.SimplexChains X.q) (β : X.ValuedDifferentialForm X.q'), X.IsTest φ →
    X.Cycle true z' → (∀ x' ∈ X.cone, ∀ a' u v, β x' a' u ⬝ᵥ v = rayForm₂ X b φ z' x' a' u v) →
    ∀ z, X.Cycle false z → X.simplexChainIntegral β z = X.productChainIntegral b φ z' z

def OmegaIntegralEqRayFormWedge : Prop := DifferentialFormLemmas → T1a → ThetaDecayAtZero → T2 → PullbackHasSum → Quo → QuotientUnfoldingLintegral → StY → S1 →
  ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X₀ : Setup K N) b₀', ∃ ε : ℤˣ,
    ∀ (X : Setup K N) b, Fix X X₀ → HEq b (b₀' : X₀.ι ≃ Fin X₀.q ⊕ Fin X₀.q' ⊕ Unit) →
    ∀ D η om φ, X.IsStrictFundamentalDomain D → X.Closed false η → X.IsTest φ → IsKernelIntegralForm X D φ η om → X.Closed0 false om →
    ∀ z', X.Cycle true z' → ∀ β : X.ValuedDifferentialForm X.q', X.Closed0 true β →
      (∀ x' ∈ X.cone, ∀ a' u v, β x' a' u ⬝ᵥ v = rayForm₂ X b φ z' x' a' u v) →
      X.simplexChainIntegral om z' = ((ε : ℤ) : ℂ) * X.pair D β η

theorem closed0_smul (X : Setup K N) {dual : Bool} {n : ℕ} (β : X.ValuedDifferentialForm n) (c : ℝ) (h : X.Closed0 dual β) :
    X.Closed0 dual (fun x a => c • β x a) where
  smooth a := (h.smooth a).const_smul c
  eqv g x hx a v := by
    simp only [ContinuousAlternatingMap.smul_apply, h.eqv g x hx a v]
    rw [Matrix.mulVec_smul]
  lev u hu x hx a := by simp only [h.lev u hu x hx a]
  scale r hr x hx a v := by simp only [ContinuousAlternatingMap.smul_apply, h.scale r hr x hx a v]
  basic x hx a v i hi := by simp only [ContinuousAlternatingMap.smul_apply, h.basic x hx a v i hi, smul_zero]
  closed a x hx := by
    have := extDeriv_fun_smul (𝕜 := ℝ) c (fun y => β y a) (x := x)
    have e : (fun y => c • β y a) = c • fun y => β y a := rfl
    rw [e, this, h.closed a x hx, smul_zero]

theorem top_smul (X : Setup K N) (x : X.H) (α : X.H [⋀^Fin X.q']→L[ℝ] (X.δ → ℂ))
    (β : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ)) (c : ℝ) : X.top x (c • α) β = (c : ℂ) * X.top x α β := by
  unfold Setup.top
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp only [ContinuousAlternatingMap.smul_apply]
  have : ∀ (p q : X.δ → ℂ), (c • p) ⬝ᵥ q = (c : ℂ) * (p ⬝ᵥ q) := by
    intro p q
    rw [show (c • p) = (c : ℂ) • p from by ext; simp [Complex.real_smul]]
    rw [smul_dotProduct, smul_eq_mul]
  rw [this]
  ring

theorem pair_smul (X : Setup K N) (D : Set X.Z) (β : X.ValuedDifferentialForm X.q') (η : X.ValuedDifferentialForm X.q) (c : ℝ) :
    X.pair D (fun x a => c • β x a) η = (c : ℂ) * X.pair D β η := by
  unfold Setup.pair
  simp only [top_smul]
  exact integral_const_mul _ _

theorem intZ_smul (X : Setup K N) {n : ℕ} (β : X.ValuedDifferentialForm n) (z : X.SimplexChains n) (c : ℝ) :
    X.simplexChainIntegral (fun x a => c • β x a) z = (c : ℂ) * X.simplexChainIntegral β z := by
  unfold Setup.simplexChainIntegral
  rw [Finsupp.mul_sum]
  refine Finsupp.sum_congr fun p _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only [ContinuousAlternatingMap.smul_apply]
  rw [show (c • (β (X.pt p.2 t) p.1 fun i => p.2 i.succ - p.2 0)) = (c : ℂ) • (β (X.pt p.2 t) p.1 fun i => p.2 i.succ - p.2 0)
    from by ext; simp [Complex.real_smul]]
  rw [smul_dotProduct, smul_eq_mul]

theorem beN_of_closedForm_cellSum_wedge (h1 : RayFormIsClosedForm) (h2 : RayFormIntegralEqCellSum) (h3 : OmegaIntegralEqRayFormWedge) : ArtinGalois.Z.BeN := by
  unfold ArtinGalois.Z.BeN
  intro hT h1a h1b h2' hPS hQ hQL hStY hS1 K _ _ N X₀ b₀'
  obtain ⟨ε, hε⟩ := h3 hT h1a h1b h2' hPS hQ hQL hStY hS1 K N X₀ b₀'
  refine ⟨ε, ?_⟩
  intro X b hfix hb D η om φ hD hη hφ hIs hom z' hz'
  obtain ⟨β, hβ, hβv⟩ := h1 hT h1a h1b h2' hPS K N X b φ z' hφ hz'
  have hc := h2 h1a h1b h2' hPS K N X b φ z' β hφ hz' hβv
  have ho := hε X b hfix hb D η om φ hD hη hφ hIs hom z' hz' β hβ hβv
  refine ⟨fun x a => (((ε : ℤ) : ℝ)) • β x a, closed0_smul X β _ hβ, ?_, ?_⟩
  · rw [ho, pair_smul]
    push_cast
    ring
  · intro z hz
    rw [intZ_smul, hc z hz]
    push_cast
    ring

end ArtinGalois.RayForm
