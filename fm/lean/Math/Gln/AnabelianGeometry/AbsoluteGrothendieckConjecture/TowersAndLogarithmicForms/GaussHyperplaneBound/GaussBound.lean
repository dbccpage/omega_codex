import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.GaussHyperplaneBound.Basic
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.CrossedProductTowers.GaussHyperplaneBound
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.GaussFields.HyodoTheorem

noncomputable section
variable {p : ℕ} [Fact p.Prime] {g : ℕ}

def padicComplexToConstants (G : GaussField₂ p g) : ℂ_[p] →+* G.C' :=
  G.io.codRestrict G.C' fun a => (G.memIffMemRangeEmbedding _).2 ⟨a, rfl⟩

theorem aeval_theta_eq_eval_map_constants (G : GaussField₂ p g) (Q : MvPolynomial (Fin g) ℂ_[p]) :
    MvPolynomial.aeval G.θ Q = MvPolynomial.eval₂ G.C'.subtype G.θ (MvPolynomial.map (padicComplexToConstants G) Q) := by
  rw [MvPolynomial.eval₂_map, MvPolynomial.aeval_def]; rfl

theorem norm_coeff_le_gaussNorm_map (G : GaussField₂ p g) (Q : MvPolynomial (Fin g) ℂ_[p]) {m : Fin g →₀ ℕ} (hm : m ∈ Q.support) :
    ‖Q.coeff m‖ ≤ mvPolynomialGaussNorm (MvPolynomial.map (padicComplexToConstants G) Q) := by
  have hm' : m ∈ (MvPolynomial.map (padicComplexToConstants G) Q).support := by
    rw [MvPolynomial.support_map_of_injective _ (padicComplexToConstants G).injective]; exact hm
  have h1 := Finset.le_sup (f := fun m => ‖(((MvPolynomial.map (padicComplexToConstants G) Q).coeff m : G.C') : G.CC)‖₊) hm'
  unfold mvPolynomialGaussNorm
  have h2 : ‖(((MvPolynomial.map (padicComplexToConstants G) Q).coeff m : G.C') : G.CC)‖ = ‖Q.coeff m‖ := by
    rw [CompatibilityTheory.MvPolynomial.coeff_map]; exact G.io_norm _
  rw [← h2]
  exact_mod_cast h1

theorem gaussNorm_map_nonneg (G : GaussField₂ p g) (Q : MvPolynomial (Fin g) ℂ_[p]) :
    0 ≤ mvPolynomialGaussNorm (MvPolynomial.map (padicComplexToConstants G) Q) := by
  unfold mvPolynomialGaussNorm; exact NNReal.coe_nonneg _

theorem norm_aeval_theta_eq_gaussNorm (G : GaussField₂ p g) (Q : MvPolynomial (Fin g) ℂ_[p]) :
    ‖MvPolynomial.aeval G.θ Q‖ = mvPolynomialGaussNorm (MvPolynomial.map (padicComplexToConstants G) Q) := by
  rw [aeval_theta_eq_eval_map_constants]; exact G.gauss _

theorem norm_aeval_le_norm_aeval_gaussPoint (G : GaussField₂ p g) (Q : MvPolynomial (Fin g) ℂ_[p]) (x : Fin g → G.CC)
    (hx : ∀ k, ‖x k‖ ≤ 1) : ‖MvPolynomial.aeval x Q‖ ≤ ‖MvPolynomial.aeval G.θ Q‖ := by
  rw [norm_aeval_theta_eq_gaussNorm, MvPolynomial.aeval_def, CompatibilityTheory.MvPolynomial.eval₂_eq']
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (gaussNorm_map_nonneg G Q) fun m hm => ?_
  rw [norm_mul]
  have h1 : ‖algebraMap ℂ_[p] G.CC (Q.coeff m)‖ = ‖Q.coeff m‖ := G.io_norm _
  have h2 : ‖∏ i, x i ^ m i‖ ≤ 1 := by
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ => by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hx i)
  rw [h1]
  calc ‖Q.coeff m‖ * ‖∏ i, x i ^ m i‖ ≤ ‖Q.coeff m‖ * 1 := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ ≤ _ := by rw [mul_one]; exact norm_coeff_le_gaussNorm_map G Q hm

theorem norm_theta_eq_one (G : GaussField₂ p g) (k : Fin g) : ‖G.θ k‖ = 1 := by
  have h := norm_aeval_theta_eq_gaussNorm G (MvPolynomial.X k)
  rw [MvPolynomial.aeval_X] at h
  rw [h]
  unfold mvPolynomialGaussNorm
  rw [MvPolynomial.map_X, MvPolynomial.support_X, Finset.sup_singleton, MvPolynomial.coeff_X]
  simp

theorem algebraicIndependent_theta (G : GaussField₂ p g) : AlgebraicIndependent ℂ_[p] G.θ := by
  rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero]
  intro Q hQ
  by_contra h0
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp h0
  have hm' : m ∈ Q.support := MvPolynomial.mem_support_iff.mpr hm
  have h1 := norm_coeff_le_gaussNorm_map G Q hm'
  rw [← norm_aeval_theta_eq_gaussNorm, hQ, norm_zero] at h1
  exact hm (norm_le_zero_iff.mp h1)

end
end AbsoluteGrothendieck.CrossedProductTowers.GaussHyperplaneBound
