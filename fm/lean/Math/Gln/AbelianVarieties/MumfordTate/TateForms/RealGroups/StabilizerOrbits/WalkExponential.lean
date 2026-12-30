import Gln.AbelianVarieties.MumfordTate.TateForms.Analysis.ComplexEstimates.PropagationOfSmallness
import Gln.AbelianVarieties.MumfordTate.TateForms.LieTheory.MatrixSubalgebras.GramVolume

open Complex Matrix MeasureTheory
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ} {J : Type} [Fintype J] [DecidableEq J] {d : ℕ}

set_option backward.isDefEq.respectTransparency false in
theorem continuous_matrix_exp {F : Type} [RCLike F] :
    Continuous (fun A : Mat F n => NormedSpace.exp A) := by
  letI : NormedAlgebra ℚ F := NormedAlgebra.restrictScalars ℚ ℝ F
  open scoped Norms.Operator in exact NormedSpace.exp_continuous

theorem symplecticLie_smul_of_commRing {S : Type} [CommRing S] {X : Mat S (g + g)} (h : IsInSymplecticLieAlgebra X) (z : S) :
    IsInSymplecticLieAlgebra (z • X) := by
  unfold IsInSymplecticLieAlgebra at *
  rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, h, smul_zero]

theorem tensorDerivation_smul_left {S : Type} [CommRing S] (z : S) (X : Mat S n) (w : Ten S J n) :
    der (z • X) w = z • der X w := by
  funext I
  simp only [der, Matrix.smul_apply, smul_eq_mul, Pi.smul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem smul_mem_stabilizerLie {S : Type} [CommRing S] {W : Submodule S (Ten S J (g + g))}
    {X : Mat S (g + g)} (h : X ∈ stabL W) (z : S) : z • X ∈ stabL W :=
  ⟨symplecticLie_smul_of_commRing h.1 z, fun w hw => by rw [tensorDerivation_smul_left]; exact W.smul_mem z (h.2 w hw)⟩

theorem symplectic_exp_of_symplecticLie {F : Type} [RCLike F] {X : Mat F (g + g)} (h : IsInSymplecticLieAlgebra X) :
    IsSymplecticMatrix (NormedSpace.exp X) :=
  (exp_mem_stabiliser_of_mem_stabiliserLie (J := Unit) (W := ⊤) (X := X) ⟨h, fun _ _ => Submodule.mem_top⟩).1

theorem symplectic_complexify {k : Mat ℝ (g + g)} (hk : IsSymplecticMatrix k) : IsSymplecticMatrix (cx k) :=
  hk.map (algebraMap ℝ ℂ)

theorem symplecticLie_complexify {X : Mat ℝ (g + g)} (hX : IsInSymplecticLieAlgebra X) : IsInSymplecticLieAlgebra (cx X) :=
  hX.map (algebraMap ℝ ℂ)

theorem complexify_mem_stabilizerLie_baseChange {W : Submodule ℝ (Ten ℝ J (g + g))} {X : Mat ℝ (g + g)}
    (h : X ∈ stabL W) : cx X ∈ stabL (bc ℂ W) :=
  map_mem_stabilizerLie_baseChange_iff.2 h

theorem continuous_complexify_matrix : Continuous (cx : Mat ℝ n → Mat ℂ n) :=
  Continuous.matrix_map continuous_id Complex.continuous_ofReal

theorem continuous_basisExp (b : Fin d → Mat ℝ n) : Continuous (eb b) :=
  continuous_matrix_exp.comp (continuous_finset_sum _ fun i _ => (continuous_apply i).smul continuous_const)

theorem symplectic_basisExp {W : Submodule ℝ (Ten ℝ J (g + g))} {b : Fin d → Mat ℝ (g + g)}
    (hW : (lin b : Set _) = stabL W) (y : Fin d → ℝ) : IsSymplecticMatrix (eb b y) := by
  have h : (∑ i, y i • b i) ∈ (lin b : Set _) :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  rw [hW] at h
  exact symplectic_exp_of_symplecticLie h.1

theorem continuousAt_of_holomorphic {Φ : Mat ℂ (g + g) → ℂ} (hΦ : Hol Φ) {T : Mat ℂ (g + g)} (hT : InU T) :
    ContinuousAt Φ T :=
  (hΦ.1 T hT).continuousAt

theorem continuous_comp_of_holomorphic {X : Type} [TopologicalSpace X] {Φ : Mat ℂ (g + g) → ℂ} (hΦ : Hol Φ)
    {F : X → Mat ℂ (g + g)} (hF : Continuous F) (hin : ∀ x, InU (F x)) :
    Continuous fun x => Φ (F x) :=
  continuous_iff_continuousAt.2 fun x => (continuousAt_of_holomorphic hΦ (hin x)).comp hF.continuousAt

theorem complexify_mem_domain_of_symplectic {s : Mat ℝ (g + g)} (hs : IsSymplecticMatrix s) : InU (cx s) := ⟨s, hs, Sim.refl _⟩

theorem differentiableAt_mul_exp_smul_mul (A B Y : Mat ℂ n) (z : ℂ) :
    DifferentiableAt ℂ (fun w : ℂ => (of.symm (A * NormedSpace.exp (w • Y) * B) :
      Fin n → Fin n → ℂ)) z := by
  have hE : ∀ c a, DifferentiableAt ℂ (fun w : ℂ => NormedSpace.exp (w • Y) c a) z :=
    fun c a => (hasDerivAt_exp_entry Y z c a).differentiableAt
  refine differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun j => ?_
  simp only [of_symm_apply, Matrix.mul_apply]
  exact DifferentiableAt.fun_sum fun a _ =>
    (DifferentiableAt.fun_sum fun c _ => (hE c a).const_mul _).mul_const _

set_option backward.isDefEq.respectTransparency false in
theorem differentiableAt_holomorphic_comp_exp_smul {Φ : Mat ℂ (g + g) → ℂ} (hΦ : Hol Φ) (A B Y : Mat ℂ (g + g)) (z : ℂ)
    (hin : InU (A * NormedSpace.exp (z • Y) * B)) :
    DifferentiableAt ℂ (fun w : ℂ => Φ (A * NormedSpace.exp (w • Y) * B)) z := by
  refine (hΦ.1 _ hin).comp (f := fun w : ℂ => (of.symm (A * NormedSpace.exp (w • Y) * B) :
      Fin (g + g) → Fin (g + g) → ℂ)) z ?_
  have hE : ∀ c a, DifferentiableAt ℂ (fun w : ℂ => NormedSpace.exp (w • Y) c a) z :=
    fun c a => (hasDerivAt_exp_entry Y z c a).differentiableAt
  refine differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun j => ?_
  simp only [of_symm_apply, Matrix.mul_apply]
  exact DifferentiableAt.fun_sum fun a _ =>
    (DifferentiableAt.fun_sum fun c _ => (hE c a).const_mul _).mul_const _

theorem exists_real_point_near_mul_exp (g : ℕ) : ∃ ρ₀ Cn : ℝ, 0 < ρ₀ ∧ 0 < Cn ∧ ∀ (k X : Mat ℝ (g + g)) (z : ℂ),
    IsSymplecticMatrix k → IsInSymplecticLieAlgebra X → nm (k * X * k⁻¹) ≤ 1 → ‖z‖ ≤ ρ₀ → ∃ k' : Mat ℝ (g + g), IsSymplecticMatrix k' ∧
      Sim (cx k * NormedSpace.exp (z • cx X)) (cx k') ∧ nm (k' * k⁻¹ - 1) ≤ Cn * ‖z‖ ∧
      nm (cx k * NormedSpace.exp (z • cx X) * (cx k)⁻¹ - 1) ≤ 2 * ‖z‖ := by
  obtain ⟨r₀, C, hr₀, hC, hnear⟩ := exists_near g
  refine ⟨min 1 (r₀ / 2), 2 * C, by positivity, by positivity, ?_⟩
  intro k X z hk hX hn hz
  have hkd : IsUnit k.det := (Matrix.isUnit_iff_isUnit_det k).1 hk.isUnit
  have hku : IsUnit (cx k) := (symplectic_complexify hk).isUnit
  have hkud : IsUnit (cx k).det := (Matrix.isUnit_iff_isUnit_det _).1 hku
  have hz1 : ‖z‖ ≤ 1 := hz.trans (min_le_left _ _)
  have hz2 : ‖z‖ ≤ r₀ / 2 := hz.trans (min_le_right _ _)
  have hE1 : cx k * NormedSpace.exp (z • cx X) * (cx k)⁻¹
      = NormedSpace.exp (z • cx (k * X * k⁻¹)) := by
    rw [← Matrix.exp_conj _ _ hku, complexifyMatrix_mul₂, complexifyMatrix_mul₂, complexifyMatrix_inv, Matrix.mul_smul, Matrix.smul_mul]
  have hY : nm (z • cx (k * X * k⁻¹)) ≤ ‖z‖ := by
    calc nm (z • cx (k * X * k⁻¹)) ≤ ‖z‖ * nm (cx (k * X * k⁻¹)) := nm_smul _ _
      _ ≤ ‖z‖ * 1 := by rw [matrixNorm_complexify]; exact mul_le_mul_of_nonneg_left hn (norm_nonneg _)
      _ = ‖z‖ := mul_one _
  have hEn : nm (cx k * NormedSpace.exp (z • cx X) * (cx k)⁻¹ - 1) ≤ 2 * ‖z‖ := by
    rw [hE1]
    exact (entryNorm_exp_sub_one_le (hY.trans hz1)).trans (by linarith)
  have hEsp : IsSymplecticMatrix (cx k * NormedSpace.exp (z • cx X) * (cx k)⁻¹) :=
    ((symplectic_complexify hk).mul (symplectic_exp_of_symplecticLie (symplecticLie_smul_of_commRing (symplecticLie_complexify hX) z))).mul
      (symplectic_complexify hk).inv
  obtain ⟨s, hs, hsim, hsn⟩ := hnear _ hEsp (hEn.trans (by linarith))
  refine ⟨s * k, hs.mul hk, ?_, ?_, hEn⟩
  · have : cx k * NormedSpace.exp (z • cx X)
        = cx k * NormedSpace.exp (z • cx X) * (cx k)⁻¹ * cx k := by
      rw [mul_assoc _ (cx k)⁻¹, Matrix.nonsing_inv_mul _ hkud, mul_one]
    rw [this, complexifyMatrix_mul₂]
    exact hsim.mul_right _
  · rw [mul_assoc, Matrix.mul_nonsing_inv _ hkd, mul_one]
    calc nm (s - 1) ≤ C * nm (cx k * NormedSpace.exp (z • cx X) * (cx k)⁻¹ - 1) := hsn
      _ ≤ C * (2 * ‖z‖) := mul_le_mul_of_nonneg_left hEn (by linarith)
      _ = 2 * C * ‖z‖ := by ring

end MumfordTateTateForms
