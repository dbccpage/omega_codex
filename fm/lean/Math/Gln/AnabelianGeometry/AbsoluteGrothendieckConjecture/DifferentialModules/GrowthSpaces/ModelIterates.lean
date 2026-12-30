import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.GrowthSpaces.Main

namespace AbsoluteGrothendieck.DifferentialModuleFamily
open Polynomial
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] {μ0 : ℝ} {r : ℕ}

theorem gr_mulVec_le {F : Type} [NormedField F] (M : Matrix (Fin r) (Fin r) F) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ v : Fin r → F, ‖M.mulVec v‖ ≤ c * ‖v‖ := by
  refine ⟨∑ i, ∑ j, ‖M i j‖, by positivity, fun v => ?_⟩
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  calc ‖M.mulVec v i‖ ≤ ∑ j, ‖M i j * v j‖ :=
        norm_sum_le Finset.univ (fun j => M i j * v j)
    _ ≤ ∑ j, ‖M i j‖ * ‖v‖ := Finset.sum_le_sum fun j _ => by
        rw [norm_mul]; gcongr; exact norm_le_pi_norm v j
    _ = (∑ j, ‖M i j‖) * ‖v‖ := by rw [Finset.sum_mul]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        exact Finset.single_le_sum (f := fun i => ∑ j, ‖M i j‖) (fun _ _ => by positivity)
          (Finset.mem_univ i)

theorem nabla_mulVec_of_gauge (y : Point CC μ0 r) {B A' : Matrix (Fin r) (Fin r) y.Ψ} (h : y.Gauge B A')
    (u : Fin r → y.Ψ) : y.na (B.mulVec u) = B.mulVec ((fun i => y.D (u i)) + A'.mulVec u) := by
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, ← h.2, Matrix.add_mulVec, Point.nabla_eq_derivation_add_mulVec,
    Matrix.mulVec_mulVec, ← add_assoc]
  congr 1
  funext i
  simp only [Matrix.mulVec, dotProduct, map_sum, Derivation.leibniz, smul_eq_mul, Pi.add_apply,
    Matrix.map_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

def gr_nR {R : Type} [CommRing R] (D : R → R) (A : Matrix (Fin r) (Fin r) R) (w : Fin r → R) :
    Fin r → R := (fun i => D (w i)) + A.mulVec w

theorem gr_aeval_model (y : Point CC μ0 r) {R : Type} [CommRing R] (ι : R →+* y.Ψ) (al : CC →+* R)
    (D : R → R) (A : Matrix (Fin r) (Fin r) R) (B : Matrix (Fin r) (Fin r) y.Ψ)
    (hal : ∀ c, ι (al c) = algebraMap CC y.Ψ c) (hD : ∀ f, ι (D f) = y.D (ι f))
    (hB : y.Gauge B (A.map ι)) (P : CC[X]) (w : Fin r → R) :
    aeval y.na P (B.mulVec fun i => ι (w i)) = B.mulVec fun i =>
      ι ((∑ n ∈ Finset.range (P.natDegree + 1), al (P.coeff n) • (gr_nR D A)^[n] w) i) := by
  have h1 : ∀ u : Fin r → R,
      y.na (B.mulVec fun i => ι (u i)) = B.mulVec fun i => ι (gr_nR D A u i) := by
    intro u
    rw [nabla_mulVec_of_gauge y hB]
    congr 1
    funext i
    simp [gr_nR, hD, Matrix.mulVec, dotProduct]
  have h2 : ∀ n : ℕ, (y.na ^ n) (B.mulVec fun i => ι (w i)) =
      B.mulVec fun i => ι ((gr_nR D A)^[n] w i) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Module.End.mul_apply, ih, h1, Function.iterate_succ_apply']
  have h3 : (fun i => ι ((∑ n ∈ Finset.range (P.natDegree + 1),
      al (P.coeff n) • (gr_nR D A)^[n] w) i)) = ∑ n ∈ Finset.range (P.natDegree + 1),
      P.coeff n • fun i => ι ((gr_nR D A)^[n] w i) := by
    funext i
    simp [Finset.sum_apply, hal, Algebra.smul_def]
  rw [h3, aeval_eq_sum_range, LinearMap.sum_apply, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [LinearMap.smul_apply, h2, Matrix.mulVec_smul]

theorem gr_model_le (y y' : Point CC μ0 r) {R : Type} [CommRing R] (ι : R →+* y.Ψ) (φ : R →+* y'.Ψ)
    (al : CC →+* R) (D : R → R) (A : Matrix (Fin r) (Fin r) R) (B : Matrix (Fin r) (Fin r) y.Ψ)
    (B' : Matrix (Fin r) (Fin r) y'.Ψ) (hle : ∀ f, ‖φ f‖ ≤ ‖ι f‖)
    (hal : ∀ c, ι (al c) = algebraMap CC y.Ψ c) (hal' : ∀ c, φ (al c) = algebraMap CC y'.Ψ c)
    (hD : ∀ f, ι (D f) = y.D (ι f)) (hD' : ∀ f, φ (D f) = y'.D (φ f))
    (hB : y.Gauge B (A.map ι)) (hB' : y'.Gauge B' (A.map φ)) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (P : CC[X]) (w : Fin r → R),
      ‖aeval y'.na P (B'.mulVec fun i => φ (w i))‖ ≤ c * ‖aeval y.na P (B.mulVec fun i => ι (w i))‖ := by
  obtain ⟨c, hc, h1⟩ := gr_mulVec_le B'
  obtain ⟨d, hd, h2⟩ := gr_mulVec_le B⁻¹
  refine ⟨c * d, by positivity, fun P w => ?_⟩
  rw [gr_aeval_model y ι al D A B hal hD hB, gr_aeval_model y' φ al D A B' hal' hD' hB']
  generalize (∑ n ∈ Finset.range (P.natDegree + 1), al (P.coeff n) • (gr_nR D A)^[n] w) = u
  have h3 := h2 (B.mulVec fun i => ι (u i))
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hB.1, Matrix.one_mulVec] at h3
  have h4 : ‖fun i => φ (u i)‖ ≤ ‖fun i => ι (u i)‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i =>
      (hle _).trans (norm_le_pi_norm (fun i => ι (u i)) i)
  rw [mul_assoc]
  exact (h1 _).trans (mul_le_mul_of_nonneg_left (h4.trans h3) hc)

end
end AbsoluteGrothendieck.DifferentialModuleFamily
