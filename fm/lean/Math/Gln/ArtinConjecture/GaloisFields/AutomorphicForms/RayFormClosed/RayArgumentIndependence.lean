import Gln.ArtinConjecture.GaloisFields.Analysis.RayForm.Assembly
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.RayFormClosedness
open ArtinGalois.Z ArtinGalois.RayForm

section th
variable {J : Type} [Fintype J] [DecidableEq J]

lemma term_summable (h1a : T1a) [Nonempty J] {α : Frac J} (hα : Good α) {G : J → J → ℂ} (hG : G ∈ Dom J)
    (A : J → J → J → ℂ) : Summable (fun l => ArtinGaloisProofs.ThetaSmoothness.term α l G A) := by
  obtain ⟨⟨b, hbs, hb⟩, -⟩ := (h1a J α hα).2 {G} (Set.singleton_subset_iff.2 hG) isCompact_singleton
  set D : ℝ := (Fintype.card J).factorial * (Fintype.card J * ‖A‖) ^ Fintype.card J
  refine Summable.of_norm_bounded (hbs.mul_right D) fun l => ?_
  have h1 := hb G (Set.mem_singleton G) l
  have h2 := ArtinGaloisProofs.ThetaSmoothness.det_R_bound l A
  unfold ArtinGaloisProofs.ThetaSmoothness.term
  rw [norm_mul]
  have hD : 0 ≤ D := by positivity
  calc ‖α l (Matrix.of G *ᵥ star l) * cexp (-herm (Matrix.of G) l l)‖ *
        ‖(Matrix.of fun i => Matrix.of (A i) *ᵥ star l).det‖
      ≤ ‖α l (Matrix.of G *ᵥ star l) * cexp (-herm (Matrix.of G) l l)‖ * (D * (1 + ‖l‖) ^ Fintype.card J) := by
        gcongr; exact h2
    _ = (‖α l (Matrix.of G *ᵥ star l) * cexp (-herm (Matrix.of G) l l)‖ * (1 + ‖l‖) ^ Fintype.card J) * D := by ring
    _ ≤ b l * D := by gcongr

lemma theta_row_add (h1a : T1a) [Nonempty J] {α : Frac J} (hα : Good α) {G : J → J → ℂ} (hG : G ∈ Dom J)
    (B : J → J → J → ℂ) (j : J) (w1 w2 : J → J → ℂ) :
    theta α G (Function.update B j (w1 + w2)) =
      theta α G (Function.update B j w1) + theta α G (Function.update B j w2) := by
  rw [ArtinGaloisProofs.ThetaSmoothness.theta_eq, ArtinGaloisProofs.ThetaSmoothness.theta_eq, ArtinGaloisProofs.ThetaSmoothness.theta_eq,
    ← (term_summable h1a hα hG _).tsum_add (term_summable h1a hα hG _)]
  congr 1
  funext l
  simp only [ArtinGaloisProofs.ThetaSmoothness.term]
  rw [rows_update, rows_update, rows_update, show Matrix.of (w1 + w2) = Matrix.of w1 + Matrix.of w2 from rfl,
    Matrix.add_mulVec, Matrix.det_updateRow_add]
  ring

lemma update_smul_update (A : J → J → J → ℂ) (j j0 : J) (hj : j ≠ j0) (r : ℝ) (w H : J → J → ℂ) :
    Function.update (r • Function.update A j w) j0 H =
      Function.update (Function.update (r • A) j0 H) j (r • w) := by
  funext i
  by_cases h1 : i = j
  · subst h1; simp [Function.update_of_ne hj]
  · by_cases h2 : i = j0
    · subst h2; rw [Function.update_of_ne h1]; simp
    · simp [Function.update_of_ne h1, Function.update_of_ne h2]

lemma ray_row_add (h1a : T1a) (h1b : ThetaDecayAtZero) [Nonempty J] {α : Frac J} (hα : Good α) (j0 : J) {H : J → J → ℂ}
    (hH : H ∈ Dom J) (A : J → J → J → ℂ) {j : J} (hj : j ≠ j0) (w1 w2 : J → J → ℂ) :
    ray j0 α H (Function.update A j (w1 + w2)) =
      ray j0 α H (Function.update A j w1) + ray j0 α H (Function.update A j w2) := by
  unfold ray
  rw [← integral_add (ray_int h1a h1b hα j0 hH _) (ray_int h1a h1b hα j0 hH _)]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  simp only [update_smul_update A j j0 hj, smul_add]
  exact theta_row_add h1a hα (ArtinGaloisProofs.ThetaSmoothness.dom_smul hH hr) _ _ _ _

lemma ray_row_smul (j0 : J) (α : Frac J) (H : J → J → ℂ) (A : J → J → J → ℂ) {j : J} (hj : j ≠ j0) (c : ℂ)
    (w : J → J → ℂ) :
    ray j0 α H (Function.update A j (c • w)) = c * ray j0 α H (Function.update A j w) := by
  unfold ray
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
  simp only [update_smul_update A j j0 hj]
  rw [smul_comm, theta_row_smul]

lemma ray_eq_zero (j0 : J) (α : Frac J) (H : J → J → ℂ) (A : J → J → J → ℂ) {i k : J} (hik : i ≠ k)
    (hi : i ≠ j0) (hk : k ≠ j0) (h : A i = A k) : ray j0 α H A = 0 := by
  unfold ray
  have e : ∀ r : ℝ, theta α (r • H) (Function.update (r • A) j0 H) = 0 := by
    intro r
    refine theta_zero α _ _ hik 1 ?_
    rw [Function.update_of_ne hi, Function.update_of_ne hk, one_smul, Pi.smul_apply, Pi.smul_apply, h]
  simp only [e]
  exact integral_zero _ _

lemma ray_update_self (j0 : J) (α : Frac J) (H : J → J → ℂ) (A : J → J → J → ℂ) (w : J → J → ℂ) :
    ray j0 α H (Function.update A j0 w) = ray j0 α H A := by
  unfold ray
  congr 1; funext r
  congr 1
  funext i
  by_cases h : i = j0
  · subst h; simp
  · simp [Function.update_of_ne h]

end th
end ArtinGaloisProofs.RayFormClosedness
