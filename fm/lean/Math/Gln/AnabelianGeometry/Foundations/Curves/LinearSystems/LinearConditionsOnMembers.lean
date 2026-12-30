import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.Statement
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.KernelOfReduction.RiemannRochSpaces

noncomputable section

namespace PadicSections
namespace G

open MvPolynomial PadicSections.B

def LinearFormPolynomial {k σ : Type} [Field k] {r : ℕ} (f : Fin r → σ) (φ : Module.Dual k (Fin r → k)) :
    MvPolynomial σ k :=
  ∑ j, C (φ (fun j' => if j = j' then 1 else 0)) * X (f j)

theorem eval_linearFormPolynomial {k σ : Type} [Field k] {r : ℕ} (f : Fin r → σ) (φ : Module.Dual k (Fin r → k))
    (x : σ → k) : eval x (LinearFormPolynomial f φ) = φ (x ∘ f) := by
  rw [LinearMap.pi_apply_eq_sum_univ φ (x ∘ f)]
  simp only [LinearFormPolynomial, map_sum, map_mul, eval_C, eval_X, Function.comp_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem linearFormPolynomial_isWeightedHomogeneous {k σ : Type} [Field k] {r : ℕ} (f : Fin r → σ) (φ : Module.Dual k (Fin r → k))
    (w : σ → ℕ) (d : ℕ) (hw : ∀ j, w (f j) = d) : (LinearFormPolynomial f φ).IsWeightedHomogeneous w d := by
  apply IsWeightedHomogeneous.sum
  intro j _
  have h := (isWeightedHomogeneous_X (R := k) w (f j)).C_mul (φ (fun j' => if j = j' then 1 else 0))
  rwa [hw j] at h

def VanishingLinearPolynomials {k σ : Type} [Field k] {r : ℕ} (W : Submodule k (Fin r → k)) (f : Fin r → σ) :
    Set (MvPolynomial σ k) :=
  {h | ∃ φ ∈ W.dualAnnihilator, h = LinearFormPolynomial f φ}

theorem forall_eval_eq_zero_iff_comp_mem {k σ : Type} [Field k] {r : ℕ} (W : Submodule k (Fin r → k)) (f : Fin r → σ)
    (x : σ → k) : (∀ h ∈ VanishingLinearPolynomials W f, eval x h = 0) ↔ x ∘ f ∈ W := by
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W (x ∘ f)]
  constructor
  · intro h φ hφ
    rw [← eval_linearFormPolynomial]
    exact h _ ⟨φ, hφ, rfl⟩
  · rintro h _ ⟨φ, hφ, rfl⟩
    rw [eval_linearFormPolynomial]
    exact h φ hφ

theorem bihomogeneous_vanishingLinearPolynomials_inl {k : Type} [Field k] {r r' : ℕ} (W : Submodule k (Fin r → k)) :
    ∀ h ∈ VanishingLinearPolynomials W (Sum.inl : Fin r → Fin r ⊕ Fin r'), JBiHom h := by
  rintro _ ⟨φ, -, rfl⟩
  exact ⟨1, 0, linearFormPolynomial_isWeightedHomogeneous _ _ _ _ fun _ => rfl, linearFormPolynomial_isWeightedHomogeneous _ _ _ _ fun _ => rfl⟩

theorem bihomogeneous_vanishingLinearPolynomials_inr {k : Type} [Field k] {r r' : ℕ} (W : Submodule k (Fin r' → k)) :
    ∀ h ∈ VanishingLinearPolynomials W (Sum.inr : Fin r' → Fin r ⊕ Fin r'), JBiHom h := by
  rintro _ ⟨φ, -, rfl⟩
  exact ⟨0, 1, linearFormPolynomial_isWeightedHomogeneous _ _ _ _ fun _ => rfl, linearFormPolynomial_isWeightedHomogeneous _ _ _ _ fun _ => rfl⟩

def LinearCombinationLinearMap {k F : Type} [Field k] [Field F] [Algebra k F] {r : ℕ} (a : Fin r → F) :
    (Fin r → k) →ₗ[k] F where
  toFun := LinearSystemMember a
  map_add' s t := by simp [LinearSystemMember, add_mul, Finset.sum_add_distrib]
  map_smul' c s := by simp [LinearSystemMember, Finset.mul_sum, Algebra.smul_def, mul_assoc]

theorem linearCombinationLinearMap_apply {k F : Type} [Field k] [Field F] [Algebra k F] {r : ℕ} (a : Fin r → F)
    (s : Fin r → k) : LinearCombinationLinearMap a s = LinearSystemMember a s := rfl

theorem add_apply_ne_zero_iff_mem_riemannRochSpace {k F : Type} [Field k] [Field F] [Algebra k F]
    (hu : ∀ V : HPlace k F, ∃ t : F, IsUnif V t) {f : F} {D G : HDiv k F} (hD : IsDivOf k F f D)
    (h0 : 0 ≤ D + G) (V : HPlace k F) :
    (D + G) V ≠ 0 ↔ f ∈ LSp (G - Finsupp.single V 1) := by
  classical
  constructor
  · intro hV
    refine PadicSections.V.mem_of_InL (PadicSections.V.InL_of_le hD ?_)
    intro W
    have hW := h0 W
    by_cases hWV : W = V
    · subst hWV
      simp only [Finsupp.coe_add, Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply,
        Finsupp.single_eq_same, Finsupp.coe_zero, Pi.zero_apply] at hW hV ⊢
      omega
    · have hs : (Finsupp.single V (1 : ℤ)) W = 0 := by
        rw [Finsupp.single_apply, if_neg (Ne.symm hWV)]
      simp only [Finsupp.coe_add, Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply, hs,
        Finsupp.coe_zero, Pi.zero_apply] at hW ⊢
      omega
  · intro hf
    have h1 := PadicSections.V.le_of_InL hu hD (PadicSections.V.inL_of_mem_LSp₂ hf) V
    simp only [Finsupp.coe_add, Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply,
      Finsupp.single_eq_same, Finsupp.coe_zero, Pi.zero_apply] at h1 ⊢
    omega

end G
end PadicSections

end
