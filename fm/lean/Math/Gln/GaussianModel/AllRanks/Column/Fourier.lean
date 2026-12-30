import Gln.GaussianModel.AllRanks.Column.Defs

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Grand.Test
open Matrix 𝔸 Column
open RamanujanBound.Cusp (GA)
open Cusp (detNorm dual)

variable {n j : ℕ} [HasField n] {κ E : Type} [Fintype κ] [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem _root_.Grand.Column.adeleMulMatrix_swap (a i l) : adeleMulMatrix n a l i = restrictionCoordinateSign n i * adeleMulMatrix n a i l * restrictionCoordinateSign n l := by
  simpa [scal_eq, val_twistIn] using congrFun₂ ((Restriction.adele n).transpose_scal a) i l

omit [HasField n] in
theorem mat_real_smul (c : ℝ) (Ψ : Test (Fin n × κ) E) (X) : (c • Ψ).mat X = c • Ψ.mat X := rfl

theorem fieldFourierTransform_turn (γ : GA j (Fld n)) (Ψ : Test (Fin n × Fin j) E) :
    fieldFourierTransform (turn γ Ψ) = (detNorm γ ^ frank n)⁻¹ • turn (dual γ) (fieldFourierTransform Ψ) := mat_ext fun X => by
  rw [mat_real_smul, mat_turn, mat_fieldFourierTransform, mat_fieldFourierTransform, turn_eq, mat, transform_act, absDet_adelicColumnGL, mat]
  congr 2; funext p
  simp only [mulVec, dotProduct, Fintype.sum_prod_type_right, transpose_apply, adelicColumnGL_apply, val_twist, diagonal_mul, rmul_apply, Finset.mul_sum, Cusp.coe_dual]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => ?_
  rw [adeleMulMatrix_swap, mul_assoc, ← mul_assoc _ _ (X l a), restrictionCoordinateSign_mul_self, one_mul, mul_assoc]

theorem fieldFourierTransform_slide [CompleteSpace E] [DecidableEq κ] (g : GL (Fin n) 𝔸) (h : GL κ 𝔸) (Ψ : Test (Fin n × κ) E) :
    fieldFourierTransform (slide g h Ψ) = (absDet g ^ Fintype.card κ * absDet h ^ n)⁻¹ • slide (inverseTransposeOverField g) (dualGL h) (fieldFourierTransform Ψ) := mat_ext fun X => by
  rw [mat_fieldFourierTransform, transform_slide, Fintype.card_fin]
  simp only [mat_real_smul, mat_slide, mat_fieldFourierTransform, inverseTransposeOverField_eq, Units.val_mul, ← Matrix.mul_assoc, val_twistIn_mul_self, Matrix.one_mul]

theorem fieldFourierTransform_apply (Ψ : Test (Fin n × κ) E) (x) : fieldFourierTransform Ψ x = transform Ψ fun p => restrictionCoordinateSign n p.1 * x p := by
  simpa [mat, val_twist] using mat_fieldFourierTransform Ψ (of fun i c => x (i, c))

theorem fieldFourierTransform_apply_zero (Ψ : Test (Fin n × κ) E) : fieldFourierTransform Ψ 0 = ∫ x, Ψ x := by
  simpa [fieldFourierTransform_apply] using! transform_apply_zero Ψ

variable (n κ) in
theorem levelSeminormBound_signs : LevelSeminormBound (fun (x : Fin n × κ → 𝔸) p => restrictionCoordinateSign n p.1 * x p) 1 1 := by
  classical
  let P : Matrix (Fin n × κ) (Fin n × κ) 𝔸 := diagonal fun p => restrictionCoordinateSign n p.1
  have e (x) : P *ᵥ x = fun p => restrictionCoordinateSign n p.1 * x p := funext (mulVec_diagonal _ _)
  have m (p q) : (P p q).2 ∈ multiples ((1 : ℕ) : ℚ)⁻¹ := by by_cases h : p = q <;> simp [P, h]
  have b (u) : ‖realMap P u‖ ≤ 1 * ‖u‖ := by
    simp only [realMap_apply, P, diagonal_map Prod.fst_zero, EuclideanSpace.norm_eq, mulVec_diagonal]; simp [mul_pow]
  simpa only [e, mul_one] using LevelSeminormBound.of_matrix (P := P) (Q := P) (by simp [e, ← mul_assoc, -mulVec_mulVec]) one_ne_zero m m le_rfl le_rfl b b

theorem level_fieldFourierTransform_dvd (Ψ : Test (Fin n × κ) E) : (fieldFourierTransform Ψ).level ∣ Ψ.level :=
  ((levelSeminormBound_signs n κ).dvd (fieldFourierTransform_apply Ψ)).trans (by simpa using level_transform_dvd Ψ)

theorem seminorm_fieldFourierTransform_le (Ψ : Test (Fin n × κ) E) (k) : (fieldFourierTransform Ψ).seminorm k ≤ (transform Ψ).seminorm k := by
  simpa using (levelSeminormBound_signs n κ).le (fieldFourierTransform_apply Ψ) k

variable (n κ E) in
theorem gauge_fieldFourierTransform_le (k : ℕ) : ∃ l, ∃ C > 0, ∀ Ψ : Test (Fin n × κ) E, (fieldFourierTransform Ψ).gauge k ≤ C * Ψ.gauge l :=
  have ⟨l, C, p, h⟩ := gauge_transform_le (Fin n × κ) E k
  ⟨l, C, p, fun Ψ => ((levelSeminormBound_signs n κ).gauge_le (fieldFourierTransform_apply Ψ) k).trans (by simpa using h Ψ)⟩

variable [CompleteSpace E]

theorem fieldFourierTransform_fieldFourierTransform (Ψ : Test (Fin n × κ) E) (x) : fieldFourierTransform (fieldFourierTransform Ψ) x = Ψ (-x) := by
  classical
  suffices fieldFourierTransform (fieldFourierTransform Ψ) = transform (transform Ψ) by rw [this, transform_transform]
  refine mat_ext fun X => ?_
  rw [mat_fieldFourierTransform, fieldFourierTransform_eq, transform_slide]
  simp [← Matrix.mul_assoc]

theorem fieldFourierTransform_map {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℂ E'] [CompleteSpace E'] (L : E →L[ℂ] E') (Ψ : Test (Fin n × κ) E) :
    fieldFourierTransform (map (L.restrictScalars ℝ) Ψ) = map (L.restrictScalars ℝ) (fieldFourierTransform Ψ) := by
  ext; simp only [fieldFourierTransform_apply, transform_map, Test.map_apply]

theorem tsum_fieldFourierTransform (Ψ : Test (Fin n × κ) E) :
    ∑' t : Matrix (Fin n) κ ℚ, (fieldFourierTransform Ψ).mat (t.map (algebraMap ℚ 𝔸)) = ∑' t : Matrix (Fin n) κ ℚ, Ψ.mat (t.map (algebraMap ℚ 𝔸)) := by
  have e (Ψ : Test (Fin n × κ) E) : ∑' t, Ψ (rat t) = ∑' t : Matrix (Fin n) κ ℚ, Ψ.mat (t.map (algebraMap ℚ 𝔸)) :=
    ((Equiv.curry _ _ _).trans of).tsum_eq fun t : Matrix (Fin n) κ ℚ => Ψ.mat (t.map (algebraMap ℚ 𝔸))
  have i : Function.Involutive fun (t : Fin n × κ → ℚ) p => restrictionCoordinateSign n p.1 * t p := fun t => by simp [← mul_assoc]
  rw [← e, ← e, ← poisson Ψ, ← i.toPerm.tsum_eq fun t => transform Ψ (rat t)]
  exact tsum_congr fun t => (fieldFourierTransform_apply ..).trans (congrArg _ (funext fun p => by simp only [Function.Involutive.coe_toPerm, rat_apply, map_mul, map_intCast]))

theorem poisson_turn (Ψ : Test (Fin n × Fin j) E) (γ : GA j (Fld n)) : ∑' t : Matrix (Fin n) (Fin j) ℚ, Ψ.mat (t.map (algebraMap ℚ 𝔸) *ᶠ γ.1) =
    (detNorm γ ^ frank n)⁻¹ • ∑' t : Matrix (Fin n) (Fin j) ℚ, (fieldFourierTransform Ψ).mat (t.map (algebraMap ℚ 𝔸) *ᶠ (dual γ).1) := by
  refine (tsum_fieldFourierTransform (turn γ Ψ)).symm.trans ?_
  rw [fieldFourierTransform_turn]; exact tsum_const_smul'' _

end Grand.Test
