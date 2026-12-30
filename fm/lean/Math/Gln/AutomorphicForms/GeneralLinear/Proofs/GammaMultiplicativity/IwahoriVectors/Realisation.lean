import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.JointEigenvector

open Complex
open scoped ComplexConjugate
open GeneralLinearForms.GammaMultiplicativity

namespace GeneralLinearForms.Proofs₂.IwahoriVectorRealisation

theorem main : GeneralLinearForms.IwahoriForms.JointEigenvalueAnisotropicForm → EigenvectorOfJointEigenfunctional := by
  intro hrz E _ _ _ ι T c l hcomm hl hev
  let B := Module.finBasis ℂ E
  let b : Module.Dual ℂ E →ₗ[ℂ] Module.Dual ℂ E →ₗ⋆[ℂ] ℂ := LinearMap.mk₂'ₛₗ (RingHom.id ℂ) (starRingEnd ℂ) (fun φ ψ => ∑ j, φ (B j) * conj (ψ (B j)))
    (fun φ φ' ψ => by simp [add_mul, Finset.sum_add_distrib])
    (fun a φ ψ => by simp [Finset.mul_sum, mul_assoc])
    (fun φ ψ ψ' => by simp [mul_add, Finset.sum_add_distrib])
    (fun a φ ψ => by simp [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring)
  have hb : ∀ φ ψ : Module.Dual ℂ E, b φ ψ = ∑ j, φ (B j) * conj (ψ (B j)) := fun φ ψ => rfl
  have hdef : ∀ y : Module.Dual ℂ E, b y y = 0 → y = 0 := by
    intro y hy
    rw [hb] at hy
    have h1 : ∑ j, Complex.normSq (y (B j)) = 0 := by
      have : ((∑ j, Complex.normSq (y (B j)) : ℝ) : ℂ) = 0 := by
        rw [← hy]; push_cast
        exact Finset.sum_congr rfl fun j _ => (Complex.mul_conj _).symm
      exact_mod_cast this
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => Complex.normSq_nonneg _).mp h1
    apply B.ext
    intro j
    simpa using Complex.normSq_eq_zero.mp (h2 j (Finset.mem_univ j))
  obtain ⟨ξ, hξ, hξe⟩ := hrz (Module.Dual ℂ E) b ι (fun i => (T i).dualMap) c l hdef
    (fun i j => by
      show (T i).dualMap * (T j).dualMap = (T j).dualMap * (T i).dualMap
      ext φ x
      have := congrArg (fun S : Module.End ℂ E => φ (S x)) (hcomm j i).eq
      simpa using this)
    hl (fun i => by
      ext y
      simpa using hev i y)
  refine ⟨∑ j, conj (ξ (B j)) • B j, ?_, ?_⟩
  · intro h0
    apply hξ
    apply hdef
    rw [hb]
    have := congrArg ξ h0
    simp only [map_sum, map_smul, smul_eq_mul, map_zero] at this
    rw [← this]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  · intro i
    have hx : ∀ y : Module.Dual ℂ E, y (∑ j, conj (ξ (B j)) • B j) = b y ξ := by
      intro y
      rw [hb]
      simp only [map_sum, map_smul, smul_eq_mul]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [← sub_eq_zero]
    apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
    intro y
    rw [map_sub, map_smul, smul_eq_mul, hx, sub_eq_zero, ← hξe i y, ← hx]
    rfl

end GeneralLinearForms.Proofs₂.IwahoriVectorRealisation
