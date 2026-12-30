import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.SphericalHeckeAlgebra.CommutingOperators

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SphericalHeckeTranslates
open GeneralLinearForms.WhittakerRays

variable {H : Type} [Group H] {V : Submodule ℂ (H → ℂ)} {w : ℕ → H →₀ ℂ}

theorem ex_h (d : Dat V w) (δ : MvPolynomial ℕ ℂ →ₐ[ℂ] MvPolynomial ℕ ℂ)
    (hadj : ∀ j (θ : V), act ((w j).mapDomain (·⁻¹)) θ.1 = (PolynomialOperator d (δ (MvPolynomial.X j)) θ).1) (F : MvPolynomial ℕ ℂ) :
    ∃ μ : H →₀ ℂ, (∀ θ : V, act μ θ.1 = (PolynomialOperator d F θ).1) ∧ ∀ θ : V, act (μ.mapDomain (·⁻¹)) θ.1 = (PolynomialOperator d (δ F) θ).1 := by
  induction F using MvPolynomial.induction_on with
  | C a =>
    have e : ∀ θ : V, act (Finsupp.single 1 a) θ.1 = (PolynomialOperator d (MvPolynomial.C a) θ).1 := by
      intro θ
      rw [Op_C]
      funext g
      rw [act_single, mul_one]
      rfl
    refine ⟨Finsupp.single 1 a, e, fun θ => ?_⟩
    rw [Finsupp.mapDomain_single, inv_one, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq]
    exact e θ
  | add F F' h h' =>
    obtain ⟨μ, h1, h2⟩ := h
    obtain ⟨μ', h1', h2'⟩ := h'
    refine ⟨μ + μ', fun θ => ?_, fun θ => ?_⟩
    · rw [act_add, h1, h1', Op_add]; rfl
    · rw [Finsupp.mapDomain_add, act_add, h2, h2', map_add, Op_add]; rfl
  | mul_X F j h =>
    obtain ⟨μ, h1, h2⟩ := h
    refine ⟨cv μ (w j), fun θ => ?_, fun θ => ?_⟩
    · rw [act_convolution₄, ← Wo_val_eq_act d, h1, Op_mul, Op_X]; rfl
    · rw [act_mapDomain_inv_cv, h2, hadj, map_mul, mul_comm, Op_mul]; rfl

theorem du (d : Dat V w) (δ : MvPolynomial ℕ ℂ →ₐ[ℂ] MvPolynomial ℕ ℂ) (D : Module.End ℂ V) (hD : D * D = 1)
    (hg : ∀ j, D * RestrictedTranslateOperator d j * D = PolynomialOperator d (δ (MvPolynomial.X j))) (F : MvPolynomial ℕ ℂ) : D * PolynomialOperator d F * D = PolynomialOperator d (δ F) := by
  induction F using MvPolynomial.induction_on with
  | C a =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq, Op_C, ← Algebra.commutes, mul_assoc, hD, mul_one]
  | add F F' h h' => rw [Op_add, mul_add, add_mul, h, h', map_add, Op_add]
  | mul_X F j h =>
    rw [map_mul, Op_mul, Op_mul, ← h, ← hg, Op_X]
    calc D * (PolynomialOperator d F * RestrictedTranslateOperator d j) * D = D * PolynomialOperator d F * 1 * RestrictedTranslateOperator d j * D := by simp only [mul_assoc, one_mul]
      _ = _ := by rw [← hD]; simp only [mul_assoc]

def hh (d : Dat V w) (δ : MvPolynomial ℕ ℂ →ₐ[ℂ] MvPolynomial ℕ ℂ)
    (hadj : ∀ j (θ : V), act ((w j).mapDomain (·⁻¹)) θ.1 = (PolynomialOperator d (δ (MvPolynomial.X j)) θ).1) (F : MvPolynomial ℕ ℂ) : H →₀ ℂ := (ex_h d δ hadj F).choose

theorem hh1 (d : Dat V w) (δ : MvPolynomial ℕ ℂ →ₐ[ℂ] MvPolynomial ℕ ℂ)
    (hadj : ∀ j (θ : V), act ((w j).mapDomain (·⁻¹)) θ.1 = (PolynomialOperator d (δ (MvPolynomial.X j)) θ).1) (F : MvPolynomial ℕ ℂ) (θ : V) :
    act (hh d δ hadj F) θ.1 = (PolynomialOperator d F θ).1 := (ex_h d δ hadj F).choose_spec.1 θ

theorem hh2 (d : Dat V w) (δ : MvPolynomial ℕ ℂ →ₐ[ℂ] MvPolynomial ℕ ℂ)
    (hadj : ∀ j (θ : V), act ((w j).mapDomain (·⁻¹)) θ.1 = (PolynomialOperator d (δ (MvPolynomial.X j)) θ).1) (F : MvPolynomial ℕ ℂ) (θ : V) :
    act ((hh d δ hadj F).mapDomain (·⁻¹)) θ.1 = (PolynomialOperator d (δ F) θ).1 := (ex_h d δ hadj F).choose_spec.2 θ

end GeneralLinearForms.Proofs₂.SphericalHeckeTranslates
