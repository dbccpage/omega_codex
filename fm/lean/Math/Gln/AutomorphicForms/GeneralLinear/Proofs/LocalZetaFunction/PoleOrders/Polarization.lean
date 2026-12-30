import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.PoleOrders.MatrixCoefficientLinearity
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.LevelFunctionalEquation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalZetaSesquilinearForm
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals

theorem sesquilinear_eq_zero_of_polarization {V : Type} [AddCommGroup V] [Module ℂ V] (W : Submodule ℂ V) (S : V → V → ℂ)
    (a1 : ∀ x x' y, x ∈ W → x' ∈ W → y ∈ W → S (x + x') y = S x y + S x' y) (a2 : ∀ (c : ℂ) x y, x ∈ W → y ∈ W → S (c • x) y = c * S x y)
    (a3 : ∀ x y y', x ∈ W → y ∈ W → y' ∈ W → S x (y + y') = S x y + S x y') (a4 : ∀ (c : ℂ) x y, x ∈ W → y ∈ W → S x (c • y) = conj c * S x y)
    (s : Set V) (hs : Submodule.span ℂ s = W) (h : ∀ x ∈ s, ∀ y ∈ s, ∀ a ∈ ({1, I, -1, -I} : Set ℂ), S (x + a • y) (x + a • y) = 0) : ∀ x ∈ W, ∀ y ∈ W, S x y = 0 := by
  have hsW : ∀ x ∈ s, x ∈ W := fun x hx => hs ▸ Submodule.subset_span hx
  have ex : ∀ x ∈ s, ∀ y ∈ s, ∀ a : ℂ, S (x + a • y) (x + a • y) = S x x + conj a * S x y + a * S y x + a * conj a * S y y := by
    intro x hx y hy a
    have X := hsW x hx
    have Y := hsW y hy
    have aY := W.smul_mem a Y
    rw [a1 _ _ _ X aY (W.add_mem X aY), a3 _ _ _ X X aY, a3 _ _ _ aY X aY, a4 _ _ _ X Y, a2 _ _ _ Y X, a2 _ _ _ Y aY, a4 _ _ _ Y Y]; ring
  have g0 : ∀ x ∈ s, ∀ y ∈ s, S x y = 0 := by
    intro x hx y hy
    have e0 := h x hx y hy 1 (by simp)
    have e1 := h x hx y hy I (by simp)
    have e2 := h x hx y hy (-1) (by simp)
    have e3 := h x hx y hy (-I) (by simp)
    rw [ex x hx y hy] at e0 e1 e2 e3
    simp only [map_one, map_neg, Complex.conj_I] at e0 e1 e2 e3
    have hI : I * I = -1 := Complex.I_mul_I
    have : 4 * S x y = 0 := by
      linear_combination e0 + I * e1 - e2 - I * e3 + (2 * S x y - 2 * S y x) * hI
    simpa using this
  have z1 : ∀ y ∈ W, S 0 y = 0 := fun y hy => by have := a2 0 0 y W.zero_mem hy; simpa using this
  have z2 : ∀ x ∈ W, S x 0 = 0 := fun x hx => by have := a4 0 x 0 hx W.zero_mem; simpa using this
  have g1 : ∀ x ∈ s, ∀ y ∈ W, S x y = 0 := by
    intro x hx y hy
    rw [← hs] at hy
    refine Submodule.span_induction (p := fun y _ => S x y = 0) (fun y hy => g0 x hx y hy) (z2 x (hsW x hx)) ?_ ?_ hy
    · intro y y' hy hy' e e'
      rw [a3 _ _ _ (hsW x hx) (hs ▸ hy) (hs ▸ hy'), e, e', add_zero]
    · intro c y hy e
      rw [a4 _ _ _ (hsW x hx) (hs ▸ hy), e, mul_zero]
  intro x hx y hy
  rw [← hs] at hx
  refine Submodule.span_induction (p := fun x _ => S x y = 0) (fun x hx => g1 x hx y hy) (z1 y hy) ?_ ?_ hx
  · intro x x' hx hx' e e'
    rw [a1 _ _ _ (hs ▸ hx) (hs ▸ hx') hy, e, e', add_zero]
  · intro c x hx e
    rw [a2 _ _ _ (hs ▸ hx) hy, e, mul_zero]

end GeneralLinearForms.Proofs₂.LocalZetaSesquilinearForm
