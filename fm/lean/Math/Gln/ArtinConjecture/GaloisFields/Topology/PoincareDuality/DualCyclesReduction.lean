import Gln.ArtinConjecture.GaloisFields.Statements.DeRhamDuality.PoincareDuality
import Gln.ArtinConjecture.GaloisFields.Statements.DeRhamDuality.DeRhamOnLists
import Gln.ArtinConjecture.GaloisFields.Topology.CupProduct.ConeFormula
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical ContDiff
noncomputable section
namespace ArtinGaloisProofs.PoincareDualCycleSplit
open ArtinGalois.Z ArtinSoluble

def CycStokes : Prop := ∀ (K : IntermediateField ℚ Qb) [NumberField K] [IsTotallyComplex K] (N : ℕ) (X : Setup K N)
  (z' : X.SimplexChains X.q), X.Cycle true z' → ∀ β₁ β₂ : X.ValuedDifferentialForm X.q, X.Closed0 false β₁ → X.Closed0 false β₂ →
    ArtinGalois.StraightSimplexDeRham.AreCohomologousForms X false β₁ β₂ → X.simplexChainIntegral β₁ z' = X.simplexChainIntegral β₂ z'

def PoincareDualitySurjective : Prop := ∀ (K : IntermediateField ℚ Qb) [NumberField K] [IsTotallyComplex K] (N : ℕ) (X : Setup K N),
  X.Std → ∀ D : Set X.Z, X.IsStrictFundamentalDomain D → ∀ ℓ : X.ValuedDifferentialForm X.q → ℂ,
    (∀ β₁ β₂, X.Closed0 false β₁ → X.Closed0 false β₂ → ℓ (β₁ + β₂) = ℓ β₁ + ℓ β₂) →
    (∀ (c : ℂ) β, X.Closed0 false β → ℓ (c • β) = c * ℓ β) →
    (∀ β₁ β₂, X.Closed0 false β₁ → X.Closed0 false β₂ → ArtinGalois.StraightSimplexDeRham.AreCohomologousForms X false β₁ β₂ → ℓ β₁ = ℓ β₂) →
    ∃ η' : X.ValuedDifferentialForm X.q', X.Closed true η' ∧ ∀ β, X.Closed0 false β → X.pair D η' β = ℓ β

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

lemma integ (X : Setup K N) {n : ℕ} (β : X.ValuedDifferentialForm n) (hs : ∀ a, ContDiffOn ℝ ∞ (β · a) X.cone) (a : FiniteAdelicGeneralLinear₂ K N)
    (x : Fin (n + 1) → X.H) (hx : ∀ i, x i ∈ X.cone) (w : Fin n → X.H) (v : X.δ → ℂ) :
    IntegrableOn (fun t => β (X.pt x t) a w ⬝ᵥ v) (Setup.simp n) := by
  refine ContinuousOn.integrableOn_compact (ArtinGaloisProofs.CupConeFormula.simp_compact n) ?_
  have hpt : Continuous (fun t : Fin n → ℝ => X.pt x t) := by
    unfold Setup.pt; fun_prop
  have h1 : ContinuousOn (fun t => β (X.pt x t) a) (Setup.simp n) :=
    (hs a).continuousOn.comp hpt.continuousOn (fun t ht => ArtinGaloisProofs.CupConeFormula.pt_mem X x hx t ht)
  have h2 : ContinuousOn (fun t => β (X.pt x t) a w) (Setup.simp n) :=
    (continuous_eval_const w).comp_continuousOn h1
  simp only [dotProduct]
  exact continuousOn_finsetSum _ fun i _ => ((continuous_apply i).comp_continuousOn h2).mul continuousOn_const

lemma chainIntegral_add_form (X : Setup K N) {n : ℕ} (β₁ β₂ : X.ValuedDifferentialForm n) (h₁ : ∀ a, ContDiffOn ℝ ∞ (β₁ · a) X.cone)
    (h₂ : ∀ a, ContDiffOn ℝ ∞ (β₂ · a) X.cone) (z : X.SimplexChains n) (hz : ∀ c ∈ z.support, ∀ i, c.2 i ∈ X.cone) :
    X.simplexChainIntegral (β₁ + β₂) z = X.simplexChainIntegral β₁ z + X.simplexChainIntegral β₂ z := by
  unfold Setup.simplexChainIntegral
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun c hc => ?_
  simp only [Pi.add_apply, ContinuousAlternatingMap.add_apply, add_dotProduct]
  exact integral_add (integ X β₁ h₁ c.1 c.2 (hz c hc) _ _) (integ X β₂ h₂ c.1 c.2 (hz c hc) _ _)

lemma chainIntegral_smul_form (X : Setup K N) {n : ℕ} (c : ℂ) (β : X.ValuedDifferentialForm n) (z : X.SimplexChains n) :
    X.simplexChainIntegral (c • β) z = c * X.simplexChainIntegral β z := by
  unfold Setup.simplexChainIntegral
  rw [Finsupp.mul_sum]
  refine Finsupp.sum_congr fun p _ => ?_
  simp only [Pi.smul_apply, ContinuousAlternatingMap.smul_apply, smul_dotProduct, smul_eq_mul]
  exact integral_const_mul c _

theorem cyclePoincareDuality_of_stokes_of_surjective (h1 : CycStokes) (h2 : PoincareDualitySurjective) : ArtinGalois.PoincareDualCycles.CyclePoincareDuality := by
  unfold ArtinGalois.PoincareDualCycles.CyclePoincareDuality
  intro K _ _ N X hS D hD z' hz
  obtain ⟨η', hη', hp⟩ := h2 K N X hS D hD (fun β => X.simplexChainIntegral β z')
    (fun β₁ β₂ hb₁ hb₂ => chainIntegral_add_form X β₁ β₂ hb₁.smooth hb₂.smooth z' hz.1)
    (fun c β _ => chainIntegral_smul_form X c β z')
    (fun β₁ β₂ hb₁ hb₂ hc => h1 K N X z' hz β₁ β₂ hb₁ hb₂ hc)
  exact ⟨η', hη', hz, fun β hβ => hp β hβ⟩

end ArtinGaloisProofs.PoincareDualCycleSplit
