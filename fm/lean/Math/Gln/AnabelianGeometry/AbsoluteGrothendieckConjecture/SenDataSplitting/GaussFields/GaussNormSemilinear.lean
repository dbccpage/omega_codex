import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.GaussFields.GaussNormLinearChange
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section

namespace AbsoluteGrothendieck.W71.GaussFieldEmbeddings

open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal MvPolynomial

variable {p : ℕ} [Fact p.Prime]

def matrixColumnLinearForm {n m : ℕ} (c : Matrix (Fin m) (Fin n) ℂ_[p]) (k : Fin n) : MvPolynomial (Fin m) ℂ_[p] :=
  ∑ l, C (c l k) * X l

theorem L_eval {CC : Type} [CommRing CC] {n m : ℕ} (f : ℂ_[p] →+* CC) (z : Fin m → CC)
    (c : Matrix (Fin m) (Fin n) ℂ_[p]) (k : Fin n) :
    eval₂ f z (matrixColumnLinearForm c k) = ∑ l, z l * f (c l k) := by
  change eval₂Hom f z (matrixColumnLinearForm c k) = _
  rw [matrixColumnLinearForm, map_sum]
  exact Finset.sum_congr rfl fun l _ => by simp [mul_comm]

theorem norm_eval2_matrixColumnLinearForm_le_one {CC : Type} [NormedField CC] [IsUltrametricDist CC] {n m : ℕ} (f : ℂ_[p] →+* CC)
    (hf : ∀ a, ‖f a‖ = ‖a‖) (z : Fin m → CC) (hz : ∀ i, ‖z i‖ ≤ 1)
    (c : Matrix (Fin m) (Fin n) ℂ_[p]) (hc : ∀ l k, ‖c l k‖ ≤ 1) (k : Fin n) :
    ‖eval₂ f z (matrixColumnLinearForm c k)‖ ≤ 1 := by
  rw [L_eval]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun l _ => ?_
  rw [norm_mul, hf]
  exact mul_le_one₀ (hz l) (norm_nonneg _) (hc l k)

theorem bind1_matrixColumnLinearForm_left_inverse {n m : ℕ} (N : Matrix (Fin m) (Fin n) ℂ_[p]) (N' : Matrix (Fin n) (Fin m) ℂ_[p])
    (h : N' * N = 1) (Q : MvPolynomial (Fin n) ℂ_[p]) : bind₁ (matrixColumnLinearForm N') (bind₁ (matrixColumnLinearForm N) Q) = Q := by
  rw [bind₁_bind₁]
  have e : ∀ k, bind₁ (matrixColumnLinearForm N') (matrixColumnLinearForm N k) = X k := by
    intro k
    simp only [matrixColumnLinearForm, map_sum, map_mul, bind₁_C_right, bind₁_X_right, Finset.mul_sum]
    rw [Finset.sum_comm]
    have e1 : ∀ k', ∑ l, C (N l k) * (C (N' k' l) * X k') = C ((N' * N) k' k) * X k' := fun k' => by
      rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ => by rw [map_mul]; ring
    simp only [e1, h, Matrix.one_apply]
    rw [Finset.sum_eq_single k] <;> simp +contextual [eq_comm]
  rw [show (fun k => bind₁ (matrixColumnLinearForm N') (matrixColumnLinearForm N k)) = X from funext e, bind₁_X_left]
  rfl

theorem eval2_bind1_eq_eval2_eval2 {CC : Type} [CommRing CC] {n m : ℕ} (f : ℂ_[p] →+* CC) (z : Fin m → CC)
    (L : Fin n → MvPolynomial (Fin m) ℂ_[p]) (Q : MvPolynomial (Fin n) ℂ_[p]) :
    eval₂ f z (bind₁ L Q) = eval₂ f (fun i => eval₂ f z (L i)) Q :=
  eval₂Hom_bind₁ f z L Q

variable {g g' : ℕ} (G : GaussField₂ p g) (G' : GaussField₂ p g')

def thetaLinearCombination (N : Matrix (Fin g') (Fin g) ℂ_[p]) (k : Fin g) : G'.CC := ∑ l, G'.θ l * G'.io (N l k)

include G in
theorem norm_eval2_twist_thetaLinearCombination (σ : padicAbsGaloisGroup p) (N : Matrix (Fin g') (Fin g) ℂ_[p])
    (N' : Matrix (Fin g) (Fin g') ℂ_[p]) (hN : ∀ l k, ‖N l k‖ ≤ 1) (hN' : ∀ k l, ‖N' k l‖ ≤ 1)
    (h : N' * N = 1) (P : MvPolynomial (Fin g) ℂ_[p]) :
    ‖eval₂ (G'.io.comp (galoisExtendCompletion σ)) (thetaLinearCombination G' N) P‖ = coeffSupNormCp P := by
  set Pσ := map (galoisExtendCompletion σ) P
  have hS : coeffSupNormCp Pσ = coeffSupNormCp P := iSup_congr fun m => by rw [CompatibilityTheory.MvPolynomial.coeff_map]; exact galoisExtendCompletion_norm σ _
  have h1 : eval₂ (G'.io.comp (galoisExtendCompletion σ)) (thetaLinearCombination G' N) P = eval₂ G'.io (thetaLinearCombination G' N) Pσ :=
    (eval₂_map _ _ _ _).symm
  have h2 : thetaLinearCombination G' N = fun k => eval₂ G'.io G'.θ (matrixColumnLinearForm N k) := funext fun k => by
    rw [L_eval]; rfl
  have h3 : eval₂ G'.io (thetaLinearCombination G' N) Pσ = eval₂ G'.io G'.θ (bind₁ (matrixColumnLinearForm N) Pσ) := by
    rw [eval2_bind1_eq_eval2_eval2, h2]
  have hth : ∀ k, ‖thetaLinearCombination G' N k‖ ≤ 1 := fun k => by
    rw [h2]; exact norm_eval2_matrixColumnLinearForm_le_one G'.io G'.io_norm G'.θ (norm_gaussField_theta_le_one G') N hN k
  rw [h1, h3, norm_eval2_theta_eq_coeffSupNormCp G']
  refine le_antisymm ?_ ?_
  · rw [← norm_eval2_theta_eq_coeffSupNormCp G', ← h3, ← hS]
    exact norm_eval2_le_coeffSupNormCp G'.io G'.io_norm _ hth Pσ
  · rw [← hS]
    conv_lhs => rw [← bind1_matrixColumnLinearForm_left_inverse N N' h Pσ]
    rw [← norm_eval2_theta_eq_coeffSupNormCp G, eval2_bind1_eq_eval2_eval2]
    exact norm_eval2_le_coeffSupNormCp G.io G.io_norm _
      (fun l => norm_eval2_matrixColumnLinearForm_le_one G.io G.io_norm G.θ (norm_gaussField_theta_le_one G) N' hN' l) _

end AbsoluteGrothendieck.W71.GaussFieldEmbeddings
