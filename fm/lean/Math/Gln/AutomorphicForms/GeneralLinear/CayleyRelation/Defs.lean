import Gln.AutomorphicForms.GeneralLinear.DeterminantOperators.FourierSupportCommutation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.CayleyRelation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels GeneralLinearForms.DeterminantOperators

def CayleyShiftRelation (H H' : ℂ → ℂ) (m : Multiset ℂ) : Prop := ∃ (U V : ℂ → ℂ) (C : ℂ) (σ₀ : ℝ), Differentiable ℂ U ∧ Differentiable ℂ V ∧ C ≠ 0 ∧ (∃ s, V s ≠ 0) ∧
  (∀ s : ℂ, σ₀ < s.re → U s * H (s - 2) = (m.map fun z => (s - 1 + z) * (s - 2 + z)).prod * H s * V s) ∧ ∀ s : ℂ, σ₀ < s.re → U (1 - s) * H' (s + 2) = C * H' s * V (1 - s)

section
variable {k : Type} [Field k] [NumberField k] {n : ℕ}
def sP (t : (k →+* ℂ) → ℕ) (x : EE k) : ℂ := ∏ σ, sS σ x ^ t σ
def ProductSquaredCayleyOperator (b : (Fin (n * n) → EE k) → ℂ) : (Fin (n * n) → EE k) → ℂ := (Finset.univ : Finset (k →+* ℂ)).toList.foldr (fun σ h => Dsg σ (Dsg σ h)) b
def EulerProductCayleyRelation (T : Finset (Pl k)) (a : Sys k) (e : Pl k → ℂ) (m : Multiset ℂ) : Prop := ∀ (H H' : ℂ → ℂ) (σ₁ : ℝ), (∀ s : ℂ, σ₁ < s.re → GammaMultiplicativity.LR T a e s (H s)) →
  (∀ s : ℂ, σ₁ < s.re → GammaMultiplicativity.LR T (GammaMultiplicativity.iv a) (fun u => (e u)⁻¹) s (H' s)) → CayleyShiftRelation H H' m
variable [AdeleTopologyProperties k]
def A1 (M : (Ad k)ˣ) (b : (Fin (n * n) → EE k) → ℂ) (Φ : G k n → ℂ) (w : ℂ) (t : (k →+* ℂ) → ℕ) : ℂ :=
  ∫ y in LocalZetaFunction.AdelicPrincipalCongruenceSet n M, b (MatrixZetaIntegrals.vec (glInfiniteComponent y).val) * Φ y * exp (w * lnd y) / sP t (glInfiniteComponent y).val.det ∂Measure.haar
def HasVectorWithParameters (T : Finset (Pl k)) (a : Sys k) (l : (k →+* ℂ) → Multiset ℂ) : Prop := ∃ (n : ℕ) (M : (Ad k)ˣ) (φ : G k n → ℂ), 0 < n ∧ MatrixZetaIntegrals.Vec T M a φ ∧ HasWeakInfinitesimalCharacter φ l
end

end GeneralLinearForms.CayleyRelation
