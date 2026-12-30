import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.FamilyToConnection.FaceSeries

namespace AbsoluteGrothendieck.DifferentialModuleFamily
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.T0 AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] {μ0 : ℝ} {k r : ℕ} (y : Point CC μ0 0)

theorem map_D_matrix_mul {α β γ : Type} [Fintype β] (b : Matrix α β y.Ψ) (c : Matrix β γ y.Ψ) :
    (b * c).map y.D = b.map y.D * c + b * c.map y.D := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum, Derivation.leibniz, smul_eq_mul,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem D_mulVec_eq_add (b : Matrix (Fin k) (Fin r) y.Ψ) (u : Fin r → y.Ψ) :
    (fun i => y.D (b.mulVec u i)) = (b.map y.D).mulVec u + b.mulVec fun i => y.D (u i) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.add_apply, map_sum, Derivation.leibniz, smul_eq_mul,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem connection_in_frame_key (b : Matrix (Fin k) (Fin r) y.Ψ) (c : Matrix (Fin r) (Fin k) y.Ψ) (M : Matrix (Fin k) (Fin k) y.Ψ)
    (hcb : c * b = 1) (hX : b * c * ((b * c).map y.D + M * (b * c)) = (b * c).map y.D + M * (b * c)) :
    b * (c * (b.map y.D + M * b)) = b.map y.D + M * b := by
  have h1 : ((b * c).map y.D + M * (b * c)) * b = b.map y.D + M * b + b * (c.map y.D * b) := by
    rw [map_D_matrix_mul]
    simp only [Matrix.add_mul, Matrix.mul_assoc, hcb, Matrix.mul_one]
    abel
  have h2 := congrArg (· * b) hX
  beta_reduce at h2
  rw [Matrix.mul_assoc (b * c), h1, Matrix.mul_add (b * c), Matrix.mul_assoc b c (b * _), ← Matrix.mul_assoc c b, hcb,
    Matrix.one_mul, Matrix.mul_assoc b c] at h2
  exact add_right_cancel h2

theorem D_add_mulVec_eq_mulVec_na_frame (b : Matrix (Fin k) (Fin r) y.Ψ) (c : Matrix (Fin r) (Fin k) y.Ψ)
    (M : Matrix (Fin k) (Fin k) y.Ψ) (h : b * (c * (b.map y.D + M * b)) = b.map y.D + M * b) (u : Fin r → y.Ψ) :
    (fun i => y.D (b.mulVec u i)) + M.mulVec (b.mulVec u) =
      b.mulVec ((y.wi (c * (b.map y.D + M * b))).na u) := by
  change _ = b.mulVec ((fun i => y.D (u i)) + (c * (b.map y.D + M * b)).mulVec u)
  rw [D_mulVec_eq_add, Matrix.mulVec_add, Matrix.mulVec_mulVec u b, h, Matrix.add_mulVec, Matrix.mulVec_mulVec]
  abel

theorem aeval_na_eq_sum (y : Point CC μ0 r) (P : Polynomial CC) (u : Fin r → y.Ψ) :
    Polynomial.aeval y.na P u = ∑ j ∈ P.support, (algebraMap CC y.Ψ (P.coeff j)) • (y.na ^ j) u := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Algebra.smul_def, LinearMap.smul_apply, algebraMap_smul]

theorem eq_zero_of_acts_empty (y : Point CC μ0 r) (μ : ℝ) (h : y.Acts ∅ μ) (v : Fin r → y.Ψ) : v = 0 := by
  obtain ⟨K, hK⟩ := h
  have h1 := hK 1 1 v (fun _ h => absurd h (Finset.notMem_empty _))
  have h2 := hK 1 (-1) v (fun _ h => absurd h (Finset.notMem_empty _))
  rw [map_one, Module.End.one_apply] at h1 h2
  exact norm_le_zero_iff.1 (by linarith)

end
end AbsoluteGrothendieck.DifferentialModuleFamily
