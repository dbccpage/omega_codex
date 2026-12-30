import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.PoleOrders.ReflectedOrders
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.FunctionalEquationSteps

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.PoleOrderIdentity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.Proofs₂.LocalFunctionalEquationCore GeneralLinearForms.Proofs₂.LocalZetaRootMultiplicities

theorem eulerPolynomial_cons₂ (a : ℂ) (A : Multiset ℂ) : eulerPolynomial₃ (a ::ₘ A) = (1 - Polynomial.C a * Polynomial.X) * eulerPolynomial₃ A := by simp [eulerPolynomial₃]

theorem eulerPolynomial_add₃ (A B : Multiset ℂ) : eulerPolynomial₃ (A + B) = eulerPolynomial₃ A * eulerPolynomial₃ B := by simp [eulerPolynomial₃]

theorem eulerPolynomial_eval_zero (A : Multiset ℂ) : (eulerPolynomial₃ A).eval 0 = 1 := by
  induction A using Multiset.induction with
  | empty => simp [eulerPolynomial₃]
  | cons a A ih => rw [eulerPolynomial_cons₂, Polynomial.eval_mul, ih]; simp

theorem eulerPolynomial_ne_zero₃ (A : Multiset ℂ) : eulerPolynomial₃ A ≠ 0 := by
  intro h; have := eulerPolynomial_eval_zero A; rw [h] at this; simp at this

theorem natDegree_eulerPolynomial_le (A : Multiset ℂ) : (eulerPolynomial₃ A).natDegree ≤ A.card := by
  induction A using Multiset.induction with
  | empty => simp [eulerPolynomial₃]
  | cons a A ih =>
    rw [eulerPolynomial_cons₂, Multiset.card_cons]
    have h1 : (1 - Polynomial.C a * Polynomial.X : ℂ[X]).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_sub_le _ _).trans ?_
      simp only [Polynomial.natDegree_one]
      exact max_le (by norm_num) ((Polynomial.natDegree_C_mul_le a _).trans Polynomial.natDegree_X_le)
    have := Polynomial.natDegree_mul_le (p := (1 - Polynomial.C a * Polynomial.X : ℂ[X])) (q := eulerPolynomial₃ A)
    omega

theorem count_le_rootMultiplicity_eulerPolynomial (A : Multiset ℂ) (z : ℂ) (hz : z ≠ 0) : A.count z ≤ (eulerPolynomial₃ A).rootMultiplicity z⁻¹ := by
  obtain ⟨B, hB⟩ := Multiset.le_iff_exists_add.1 (Multiset.le_count_iff_replicate_le.1 (le_refl (A.count z)))
  rw [Polynomial.le_rootMultiplicity_iff (eulerPolynomial_ne_zero₃ A)]
  have h1 : eulerPolynomial₃ (Multiset.replicate (A.count z) z) = (1 - Polynomial.C z * Polynomial.X) ^ A.count z := by simp [eulerPolynomial₃]
  have h2 : (1 - Polynomial.C z * Polynomial.X : ℂ[X]) = Polynomial.C (-z) * (Polynomial.X - Polynomial.C z⁻¹) := by
    rw [mul_sub, ← Polynomial.C_mul]; simp [hz]; ring
  conv_rhs => rw [hB, eulerPolynomial_add₃, h1, h2, mul_pow]
  exact Dvd.intro_left _ rfl |>.mul_right _

variable {k : Type} [Field k] [NumberField k]

theorem io0 {v : Pl k} {n : ℕ} {H : Type} [Group H] (μ : Measure (v.adicCompletion k)) (j : GL (Fin n) (v.adicCompletion k) →* H) (Φ : H → ℂ) : LocalMatrixIntegral μ j (0 : Mx n (v.adicCompletion k) → ℂ) Φ = 0 := by
  funext g; simp [LocalMatrixIntegral]

theorem pairing_zero_left₂ [AdeleTopologyProperties k] {n : ℕ} (ψ : G k n → ℂ) : TranslatedInnerProduct (0 : G k n → ℂ) ψ 1 = 0 := by simp [TranslatedInnerProduct, per]

theorem piSum [AdeleTopologyProperties k] (hpi : St_pi) {n : ℕ} (hn : 0 < n) (ω : (Ad k)ˣ → ℂ) (hω : ∀ z, ‖ω z‖ = 1) (W : Submodule ℂ (G k n → ℂ)) (hW : ∀ a ∈ W, Au ω a) (ψ : G k n → ℂ) (hψ : ψ ∈ W)
    {ι : Type} (s : Finset ι) (c : ι → ℂ) (F : ι → G k n → ℂ) (hF : ∀ i, F i ∈ W) : TranslatedInnerProduct (∑ i ∈ s, c i • F i) ψ 1 = ∑ i ∈ s, c i * TranslatedInnerProduct (F i) ψ 1 := by
  induction s using Finset.induction_on with
  | empty => simp [pairing_zero_left₂]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
    have hs : ∑ x ∈ s, c x • F x ∈ W := W.sum_mem fun x _ => W.smul_mem _ (hF x)
    have := (hpi k n ω (F i) (∑ x ∈ s, c x • F x) ψ hn hω (hW _ (hF i)) (hW _ hs) (hW _ hψ)).2.1 (c i)
    have h1 := congrFun this 1
    simpa using h1

end GeneralLinearForms.Proofs₂.PoleOrderIdentity
