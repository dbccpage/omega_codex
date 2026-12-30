import Gln.ArtinConjecture.GaloisFields.Analysis.RayForm.Assembly
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.RayFormEdgeVectors
open ArtinGalois.Z ArtinGalois.QuotientStokesForms ArtinGalois.RayForm
set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

def edge₄ (X : Setup K N) (c : Fin (X.q + 1) → X.H) : Fin X.q → X.H := fun i => c i.succ - c 0

def SimplexIntegratedIntegrand (X : Setup K N) (φ : Setup.Test (K := K) (N := N)) (η : X.ValuedDifferentialForm X.q)
    (c' : FiniteAdelicGeneralLinear₂ K N × (Fin (X.q + 1) → X.H)) (v' : X.δ → ℂ) (z : X.Z) : ℂ :=
  ∫ t in Setup.simp X.q, omI X φ η (X.pt c'.2 t) c'.1 (edge₄ X c'.2) z ⬝ᵥ v'

def rad (X : Setup K N) (F : X.Z → ℂ) (z : X.Z) : ℂ :=
  ∫ r in Set.Ioi (0 : ℝ), ((r ^ (X.q' + X.q) : ℝ) : ℂ) * F (r • z.1, z.2)

def kk (X : Setup K N) : ℂ := ((N * Fintype.card X.Φ : ℕ) : ℂ)

def simplexRayForm (X : Setup K N) (b : X.ι ≃ Fin X.q ⊕ Fin X.q' ⊕ Unit) (φ : Setup.Test (K := K) (N := N))
    (c' : FiniteAdelicGeneralLinear₂ K N × (Fin (X.q + 1) → X.H)) (v' : X.δ → ℂ) (x' : X.H) (a' : FiniteAdelicGeneralLinear₂ K N) (u : Fin X.q' → X.H)
    (v : X.δ → ℂ) : ℂ :=
  ∫ t in Setup.simp X.q, ∫ r in Set.Ioi (0 : ℝ), rayIntegrand X b φ c'.1 a' (edge₄ X c'.2) (X.pt c'.2 t) x' u v' v r

def topDegreeRayForm (X : Setup K N) (b : X.ι ≃ Fin X.q ⊕ Fin X.q' ⊕ Unit) (φ : Setup.Test (K := K) (N := N))
    (η : X.ValuedDifferentialForm X.q) (c' : FiniteAdelicGeneralLinear₂ K N × (Fin (X.q + 1) → X.H)) (v' : X.δ → ℂ) (z : X.Z) : ℂ :=
  ((X.q'.factorial * X.q.factorial : ℕ) : ℂ)⁻¹ * ∑ τ : Equiv.Perm (Unit ⊕ Fin X.q' ⊕ Fin X.q),
    let v := fun j => X.e (X.b₀ (τ j))
    ((Equiv.Perm.sign τ : ℤ) : ℂ) * X.dlog z.1 (v (.inl ())) *
      simplexRayForm X b φ c' v' z.1 z.2.out (fun i => v (.inr (.inl i))) (η z.1 z.2.out fun i => v (.inr (.inr i)))

def FubiniSimplexDomain : Prop := ArtinGalois.OmegaClosedThetaDecay.ThD → Hyp → ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N) D φ
    (η : X.ValuedDifferentialForm X.q), X.IsStrictFundamentalDomain D → X.Closed false η → X.IsTest φ → ∀ c' : FiniteAdelicGeneralLinear₂ K N × (Fin (X.q + 1) → X.H),
    (∀ i, c'.2 i ∈ X.cone) → ∀ v', IntegrableOn (SimplexIntegratedIntegrand X φ η c' v') D X.μ ∧
      ∫ t in Setup.simp X.q, (∫ z in D, omI X φ η (X.pt c'.2 t) c'.1 (edge₄ X c'.2) z ∂X.μ) ⬝ᵥ v' =
        ∫ z in D, SimplexIntegratedIntegrand X φ η c' v' z ∂X.μ

def RadialDecomposition : Prop := ArtinGalois.OmegaClosedThetaDecay.ThD → Hyp → ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N) D φ
    (η : X.ValuedDifferentialForm X.q), X.IsStrictFundamentalDomain D → X.Closed false η → X.IsTest φ → ∀ c' : FiniteAdelicGeneralLinear₂ K N × (Fin (X.q + 1) → X.H),
    (∀ i, c'.2 i ∈ X.cone) → ∀ v', IntegrableOn (rad X (SimplexIntegratedIntegrand X φ η c' v')) (X.slab D) X.μ ∧
      ∫ z in D, SimplexIntegratedIntegrand X φ η c' v' z ∂X.μ = kk X * ∫ z in X.slab D, rad X (SimplexIntegratedIntegrand X φ η c' v') z ∂X.μ

def RayFormRadialIntegral : Prop := ArtinGalois.OmegaClosedThetaDecay.ThD → Hyp → ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X₀ : Setup K N)
    (b₀' : X₀.ι ≃ Fin X₀.q ⊕ Fin X₀.q' ⊕ Unit), ∃ ε : ℤˣ, ∀ (X : Setup K N) b, Fix X X₀ → HEq b b₀' →
    ∀ φ (η : X.ValuedDifferentialForm X.q), X.Closed false η → X.IsTest φ → ∀ c' : FiniteAdelicGeneralLinear₂ K N × (Fin (X.q + 1) → X.H),
    (∀ i, c'.2 i ∈ X.cone) → ∀ v' (z : X.Z), z.1 ∈ X.cone →
      topDegreeRayForm X b φ η c' v' z = ((ε : ℤ) : ℂ) * (kk X * rad X (SimplexIntegratedIntegrand X φ η c' v') z)

lemma top_eq (X : Setup K N) (b : X.ι ≃ Fin X.q ⊕ Fin X.q' ⊕ Unit) (φ : Setup.Test (K := K) (N := N))
    (η : X.ValuedDifferentialForm X.q) (z' : X.SimplexChains X.q) (β : X.ValuedDifferentialForm X.q')
    (hβv : ∀ x' ∈ X.cone, ∀ a' u v, β x' a' u ⬝ᵥ v = rayForm₂ X b φ z' x' a' u v) (z : X.Z) (hz : z.1 ∈ X.cone) :
    X.top z.1 (β z.1 z.2.out) (η z.1 z.2.out) = z'.sum fun c' v' => topDegreeRayForm X b φ η c' v' z := by
  unfold Setup.top topDegreeRayForm
  simp only [hβv z.1 hz, rayForm_eq]
  unfold Finsupp.sum
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  rfl

end ArtinGaloisProofs.RayFormEdgeVectors
