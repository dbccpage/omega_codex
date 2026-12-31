import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.InvariantFrame.FormalTrivialisation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.InvariantFrame.BoundedCoboundary

namespace AbsoluteGrothendieck.ConstantClassPlane.InvariantFrame
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.ConstantClassPlane.BoundedCocycles Matrix PowerSeries
noncomputable section

theorem norm_matrix_mul_apply_le₂ {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] {m : ℕ}
    {A B : Matrix (Fin m) (Fin m) K} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : ∀ i k, ‖A i k‖ ≤ a)
    (hB : ∀ i k, ‖B i k‖ ≤ b) (i k : Fin m) : ‖(A * B) i k‖ ≤ a * b := by
  rw [Matrix.mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun l _ => ?_
  rw [norm_mul]; exact mul_le_mul (hA _ _) (hB _ _) (norm_nonneg _) ha

theorem map_coeff_C_mul_mul_C {K : Type} [CommRing K] {m : ℕ} (A B : Matrix (Fin m) (Fin m) K)
    (E : Matrix (Fin m) (Fin m) (PowerSeries K)) (j : ℕ) :
    (A.map C * E * B.map C).map (coeff j) = A * E.map (coeff j) * B := by
  ext i k
  simp [Matrix.mul_apply, Finset.sum_mul, coeff_mul_C, coeff_C_mul]

theorem seriesMatrixAction_map_constantCoeff {K Γ : Type} [Field K] [Group Γ] [MulSemiringAction Γ K] {m : ℕ} (σ : Γ)
    (E : Matrix (Fin m) (Fin m) (PowerSeries K)) :
    (ccS σ E).map constantCoeff = (E.map constantCoeff).map (fun a => σ • a) := by
  simpa only [coeff_zero_eq_constantCoeff] using seriesMatrixAction_map_coeff σ E 0

variable {p : ℕ} [Fact p.Prime] {h R : ℕ} (D : PlaneClassData p h R)

theorem exists_frame_bounded_cocycle_constantCoeff_eq_one (hO : Orth_Cut) (hL : TateAlgebraModuleAlmostOrthonormalBasisLattice) (hJ : CocycleTrivialModPow p) : ∃ M : ℝ, 1 ≤ M ∧
    ∀ (n n' : ℕ) (CE : ℝ) (e : Fin D.m → Fin R → IteratedPowerSeries D.K)
    (g : Matrix (Fin D.m) (Fin D.m) (TT D.K (D.ρ n))), D.Frame n n' ⊤ CE e g →
    (∀ w, D.IsHorizontalCycle₃ n ⊤ w → ∃ f : Fin D.m → TT D.K (D.ρ n), w = ∑ i, (C (f i : PowerSeries D.K) : IteratedPowerSeries D.K) • e i) →
    ∃ e1 g1 c, D.Frame n n' ⊤ CE e1 g1 ∧ IsCocycleOfFrame D e1 c ∧ (∀ σ, (c σ).map constantCoeff = 1) ∧
      ∀ σ i k j, ‖coeff j (c σ i k)‖ * D.ρ n ^ j ≤ M := by
  obtain ⟨C0, hC0, hL⟩ := exists_frame_bounded_cocycle₃ D hL
  obtain ⟨M, hM, hO⟩ := exists_bounded_matrix_coboundary hO p D.m (Fact.out : p.Prime).one_lt ((p : ℝ) ^ 3) C0 hC0.le
  refine ⟨max 1 (M * C0), le_max_left _ _, fun n n' CE e g hF hsp => ?_⟩
  obtain ⟨e1, g1, c, hF1, hc, hb⟩ := hL n n' CE e g hF hsp
  obtain ⟨hc1, hcm⟩ := frameCocycle_one_and_mul D hF1 hc
  obtain ⟨H, gh, -, hH, hdet, hg⟩ := exists_finiteIndex_matrixModXPow_twisted D hJ (fun i => (hF1.1 i).1.2.1) hF1.2.1 hc 1
  obtain rfl := hH rfl
  obtain ⟨B, B', hBB, hB, hB', hfix⟩ := hO D.K D.Γ (fun σ => (c σ).map constantCoeff) (gh.map constantCoeff)
    D.norm_p D.ax D.isom (fun σ i k => by simpa using hb σ i k 0)
    (by simp only [hc1]; exact Matrix.map_one _ (map_zero _) (map_one _))
    (fun σ τ => by simp only [hcm]; rw [Matrix.map_mul, seriesMatrixAction_map_constantCoeff]) hdet
    (fun σ => by
      have := matrixModXPow_one_iff.mp (hg σ (Subgroup.mem_top σ))
      rwa [Matrix.map_mul, map_constantCoeff_es_smul, seriesMatrixAction_map_constantCoeff] at this)
  have hu : IsUnit (B.map (tateAlgebraConstants D.K (D.ρ n))).det := by
    have := (Matrix.isUnit_det_of_right_inverse hBB).map (tateAlgebraConstants D.K (D.ρ n))
    rwa [RingHom.map_det] at this
  have hF2 := frame_change_of_isUnit_det₃ D hF1 _ hu
  have e1 : tateMatrixToSeries (B.map (tateAlgebraConstants D.K (D.ρ n))) = B.map C := rfl
  have e2 : ∀ σ : D.Γ, ccS σ (B.map C) = (B.map fun a => σ • a).map C := by
    intro σ; ext1 i k; simp [ccS]
  rw [e1] at hF2
  have hρ := D.toPB.ρ_pos n
  refine ⟨_, _, _, hF2, isFrameCocycle_change_of_frame D hc (G' := B'.map C)
    (by rw [← Matrix.map_mul, hBB, Matrix.map_one _ (map_zero _) (map_one _)]), fun σ => ?_, fun σ i k j => ?_⟩
  · have := map_coeff_C_mul_mul_C B' (B.map fun a => σ • a) (c σ) 0
    simp only [coeff_zero_eq_constantCoeff] at this
    rw [e2, this, Matrix.mul_assoc, hfix σ, mul_eq_one_comm.mp hBB]
  · have h1 := congrFun (congrFun (map_coeff_C_mul_mul_C B' (B.map fun a => σ • a) (c σ) j) i) k
    rw [Matrix.map_apply] at h1
    rw [e2, h1]
    have h2 := norm_matrix_mul_apply_le₂ (a := M * (C0 / D.ρ n ^ j)) (B := B.map fun a => σ • a) (by positivity) zero_le_one
      (norm_matrix_mul_apply_le₂ (B := (c σ).map (coeff j)) (by positivity) (by positivity) hB'
        (fun i k => (le_div_iff₀ (by positivity)).mpr (hb σ i k j)))
      (fun i k => by rw [Matrix.map_apply, D.isom]; exact hB i k) i k
    refine le_trans ?_ (le_max_right _ _)
    rw [← le_div_iff₀ (by positivity), mul_div_assoc]
    simpa using h2

end
end AbsoluteGrothendieck.ConstantClassPlane.InvariantFrame
