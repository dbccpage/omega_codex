import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.SphericalHeckeAlgebra.BalancedWeights

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SphericalHeckeTranslates
open GeneralLinearForms.WhittakerRays

variable {H : Type} [Group H]

def cv (μ μ' : H →₀ ℂ) : H →₀ ℂ := μ.sum fun y c => μ'.sum fun y' c' => Finsupp.single (y * y') (c * c')

theorem act_lc (ν : H →₀ ℂ) (θ : H → ℂ) (g : H) : act ν θ g = Finsupp.linearCombination ℂ (fun y => θ (g * y)) ν := by
  simp [act, Finsupp.linearCombination_apply]

theorem act_add (μ μ' : H →₀ ℂ) (θ : H → ℂ) : act (μ + μ') θ = act μ θ + act μ' θ := by
  funext g; simp only [act_lc, map_add, Pi.add_apply]

theorem act_single (y : H) (c : ℂ) (θ : H → ℂ) (g : H) : act (Finsupp.single y c) θ g = c * θ (g * y) := by
  simp [act_lc]

theorem linearCombination_convolution₂ (μ μ' : H →₀ ℂ) (φ : H → ℂ) : Finsupp.linearCombination ℂ φ (cv μ μ') = ∑ y ∈ μ.support, ∑ y' ∈ μ'.support, μ y * μ' y' * φ (y * y') := by
  simp only [cv, Finsupp.sum, map_sum, Finsupp.linearCombination_single, smul_eq_mul]

theorem act_convolution₄ (μ μ' : H →₀ ℂ) (θ : H → ℂ) : act (cv μ μ') θ = act μ (act μ' θ) := by
  funext g
  rw [act_lc, linearCombination_convolution₂]
  simp only [act, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
  rw [mul_assoc g, mul_assoc]

theorem act_mapDomain_inv_cv (μ μ' : H →₀ ℂ) (θ : H → ℂ) : act ((cv μ μ').mapDomain (·⁻¹)) θ = act (μ'.mapDomain (·⁻¹)) (act (μ.mapDomain (·⁻¹)) θ) := by
  funext g
  have e : ∀ (ν : H →₀ ℂ) (θ : H → ℂ) (g : H), act (ν.mapDomain (·⁻¹)) θ g = Finsupp.linearCombination ℂ (fun y => θ (g * y⁻¹)) ν := by
    intro ν θ g; rw [act_mapDomain₃]; simp [Finsupp.linearCombination_apply]
  rw [e, linearCombination_convolution₂, act_mapDomain₃]
  simp only [act_mapDomain₃, Finsupp.sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
  rw [_root_.mul_inv_rev, mul_assoc g]
  ring

def aL (μ : H →₀ ℂ) : (H → ℂ) →ₗ[ℂ] (H → ℂ) where
  toFun := act μ
  map_add' θ θ' := by funext g; simp [act, mul_add, Finsupp.sum_add]
  map_smul' c θ := by funext g; simp [act, Finsupp.mul_sum, mul_left_comm]

variable {V : Submodule ℂ (H → ℂ)} {w : ℕ → H →₀ ℂ}

structure Dat (V : Submodule ℂ (H → ℂ)) (w : ℕ → H →₀ ℂ) : Prop where
  st : ∀ j, ∀ θ ∈ V, act (w j) θ ∈ V
  cm : ∀ i j, ∀ θ ∈ V, act (w i) (act (w j) θ) = act (w j) (act (w i) θ)

def RestrictedTranslateOperator (d : Dat V w) (j : ℕ) : Module.End ℂ V := (aL (w j)).restrict (d.st j)

theorem Wo_val_eq_act (d : Dat V w) (j : ℕ) (θ : V) : (RestrictedTranslateOperator d j θ).1 = act (w j) θ.1 := rfl

theorem commute_of_mem_range_Wo (d : Dat V w) : ∀ a ∈ Set.range (RestrictedTranslateOperator d), ∀ b ∈ Set.range (RestrictedTranslateOperator d), a * b = b * a := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  exact LinearMap.ext fun θ => Subtype.ext (d.cm i j θ.1 θ.2)

def TranslateOperatorPolynomialHom (d : Dat V w) : MvPolynomial ℕ ℂ →ₐ[ℂ] Algebra.adjoin ℂ (Set.range (RestrictedTranslateOperator d)) :=
  letI := Algebra.adjoinCommRingOfComm ℂ (fun a ha b hb _ => commute_of_mem_range_Wo d a ha b hb)
  MvPolynomial.aeval fun j => ⟨RestrictedTranslateOperator d j, Algebra.subset_adjoin ⟨j, rfl⟩⟩

def PolynomialOperator (d : Dat V w) (F : MvPolynomial ℕ ℂ) : Module.End ℂ V := (TranslateOperatorPolynomialHom d F).1

theorem Op_mul (d : Dat V w) (F F' : MvPolynomial ℕ ℂ) : PolynomialOperator d (F * F') = PolynomialOperator d F * PolynomialOperator d F' := by
  unfold PolynomialOperator; rw [map_mul]; rfl
theorem Op_add (d : Dat V w) (F F' : MvPolynomial ℕ ℂ) : PolynomialOperator d (F + F') = PolynomialOperator d F + PolynomialOperator d F' := by
  unfold PolynomialOperator; rw [map_add]; rfl
theorem Op_C (d : Dat V w) (a : ℂ) : PolynomialOperator d (MvPolynomial.C a) = algebraMap ℂ _ a := by
  unfold PolynomialOperator; rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]; rfl
theorem Op_X (d : Dat V w) (j : ℕ) : PolynomialOperator d (MvPolynomial.X j) = RestrictedTranslateOperator d j := by
  unfold PolynomialOperator TranslateOperatorPolynomialHom
  letI := Algebra.adjoinCommRingOfComm ℂ (fun a ha b hb _ => commute_of_mem_range_Wo d a ha b hb)
  erw [MvPolynomial.aeval_X]

end GeneralLinearForms.Proofs₂.SphericalHeckeTranslates
