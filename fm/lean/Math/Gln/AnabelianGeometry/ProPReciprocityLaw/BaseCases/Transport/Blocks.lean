import Gln.AnabelianGeometry.ProPReciprocityLaw.BaseCases.CurveSteps

set_option autoImplicit false

open scoped MatrixGroups
open Matrix MumfordTateTateForms MumfordTateTateForms.LG MumfordTateTateForms.LG.LevelRing
open MumfordTateTateForms.AH (blk)

noncomputable section

namespace MainClauses.AnabelianReciprocity.ProP.Seeds.Transport

variable {g : ℕ} {F F' : Type} [Field F] [Field F']

theorem blk_mul_blk (a b c d a' b' c' d' : Mat F g) : blk a b c d * blk a' b' c' d' =
    blk (a * a' + b * c') (a * b' + b * d') (c * a' + d * c') (c * b' + d * d') := by
  simp [blk, fromBlocks_multiply]

theorem one_eq_blk : (1 : Mx g F) = blk 1 0 0 1 := by simp [blk]

omit [Field F] in
theorem exists_eq_blk (V : Mx g F) : ∃ a b c d, V = blk a b c d := by
  obtain ⟨V, rfl⟩ := (reindex finSumFinEquiv finSumFinEquiv).surjective V
  exact ⟨_, _, _, _, congrArg _ (fromBlocks_toBlocks V).symm⟩

omit [Field F] [Field F'] in
theorem map_blk (f : F → F') (a b c d : Mat F g) :
    (blk a b c d).map f = blk (a.map f) (b.map f) (c.map f) (d.map f) := by
  simp only [blk, ← fromBlocks_map]
  rfl

theorem det_blk (a d : Mat F g) : (blk a 0 0 d).det = a.det * d.det := by simp [blk]

theorem kronecker_eq_block (m : M2 F) : kr g m = blk (m 0 0 • 1) (m 0 1 • 1) (m 1 0 • 1) (m 1 1 • 1) := by
  simp [kr, smul_one_eq_diagonal]

def dualAction (g : ℕ) : SL(2, F) →* Mx g F where
  toFun m := kr g (m⁻¹).1ᵀ
  map_one' := by simp [kronecker_eq_block, one_eq_blk]
  map_mul' m m' := by
    rw [_root_.mul_inv_rev, Matrix.SpecialLinearGroup.coe_mul, transpose_mul]
    simp only [kronecker_eq_block, blk_mul_blk, mul_apply, Fin.sum_univ_two, add_smul, smul_mul_smul_comm, mul_one]

theorem dualAction_eq (m : SL(2, F)) :
    dualAction g m = blk (m 1 1 • 1) (-m 1 0 • 1) (-m 0 1 • 1) (m 0 0 • 1) := by
  simp [dualAction, kronecker_eq_block, adjugate_fin_two]

theorem map_dualAction (f : F →+* F') (m : SL(2, F)) :
    (dualAction g m).map f = dualAction g (Matrix.SpecialLinearGroup.map f m) := by
  simp only [dualAction_eq, map_blk, smul_one_eq_diagonal, diagonal_map (map_zero f), map_neg]
  rfl

theorem isUnit_dualAction (m : SL(2, F)) : IsUnit (dualAction g m) := (Group.isUnit m).map _

def HasSlope (V : Mx g F) (τ : F) : Prop := ∀ a b, V (zi a) (zi b) = τ * V (zi a) (wi b)

theorem hasSlope_blk {a b c d : Mat F g} {τ : F} : HasSlope (blk a b c d) τ ↔ a = τ • b := by
  simp only [HasSlope, blk, reindex_apply, submatrix_apply, finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd, fromBlocks_apply₁₁, fromBlocks_apply₁₂, ← Matrix.ext_iff,
    Matrix.smul_apply, smul_eq_mul]

theorem HasSlope.mul_dualAction {V : Mx g F} {τ τ' : F} (h : HasSlope V τ') (m : SL(2, F))
    (hm : τ' * (m 1 0 * τ + m 1 1) = m 0 0 * τ + m 0 1) : HasSlope (V * dualAction g m) τ := by
  obtain ⟨a, b, c, d, rfl⟩ := exists_eq_blk V
  rw [dualAction_eq, blk_mul_blk, hasSlope_blk, hasSlope_blk.1 h]
  simp only [Matrix.mul_smul, mul_one]
  match_scalars
  linear_combination hm

theorem eq_blk_of_infinite {X : Mx g F}
    (h : {τ | ∃ V : Mx g F, IsUnit V ∧ HasSlope V τ ∧ HasSlope (V * X) τ}.Infinite) :
    ∃ o, X = blk o 0 0 o := by
  obtain ⟨a, b, c, d, rfl⟩ := exists_eq_blk X
  have key (i k) : Polynomial.C (b i k) * .X ^ 2 + .C (d i k - a i k) * .X - .C (c i k) = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _ (h.mono ?_)
    rintro τ ⟨V, hV, h₁, h₂⟩
    obtain ⟨V', hV⟩ := hV.exists_right_inv
    obtain ⟨r, s, _, _, rfl⟩ := exists_eq_blk V
    obtain ⟨r', _, s', _, rfl⟩ := exists_eq_blk V'
    obtain rfl := hasSlope_blk.1 h₁
    rw [blk_mul_blk, one_eq_blk] at hV
    have hs : s * (τ • r' + s') = 1 := by
      simpa [mul_add] using (fromBlocks_inj.1 ((reindex _ _).injective hV)).1
    rw [blk_mul_blk, hasSlope_blk] at h₂
    have e : τ • a + c = τ • (τ • b + d) :=
      (IsUnit.of_mul_eq_one _ hs).mul_left_cancel (by simpa [mul_add] using h₂)
    have e : τ * a i k + c i k = τ * (τ * b i k + d i k) := congr_fun₂ e i k
    simp only [Set.mem_setOf_eq, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
    linear_combination -e
  refine ⟨a, ?_⟩
  congr 1 <;> ext i k
  · simpa using congrArg (·.coeff 2) (key i k)
  · simpa using congrArg (·.coeff 0) (key i k)
  · simpa [sub_eq_zero] using congrArg (·.coeff 1) (key i k)

variable [CharZero F] {A : Mat ℚ g}

theorem map_ratCast_mul {k : ℕ} (X Y : Mat ℚ k) :
    (X * Y).map ((↑) : ℚ → F) = X.map ((↑) : ℚ → F) * Y.map ((↑) : ℚ → F) :=
  Matrix.map_mul (f := Rat.castHom F)

theorem curveBasis_mul_blk (hA : A.det ≠ 0) : curveBasis A * blk A⁻¹ 0 0 Aᵀ = 1 := by
  simp [curveBasis, blk_mul_blk, one_eq_blk, ← transpose_mul, hA]

theorem curveBasis_mul_inv (hA : A.det ≠ 0) :
    (curveBasis A).map ((↑) : ℚ → F) * (curveBasis A)⁻¹.map ((↑) : ℚ → F) = 1 := by
  rw [← map_ratCast_mul, inv_eq_right_inv (curveBasis_mul_blk hA), curveBasis_mul_blk hA]
  simp

def frame (A : Mat ℚ g) (m : SL(2, F)) : Mx g F := (curveBasis A)⁻¹.map ((↑) : ℚ → F) * dualAction g m

omit [CharZero F] in
theorem frame_mul (m m' : SL(2, F)) : frame A (m * m') = frame A m * dualAction g m' := by
  rw [frame, frame, map_mul, mul_assoc]

theorem isUnit_frame (hA : A.det ≠ 0) (m : SL(2, F)) : IsUnit (frame A m) :=
  (IsUnit.of_mul_eq_one_right _ (curveBasis_mul_inv hA)).mul (isUnit_dualAction m)

theorem map_frame (m : SL(2, ℚ)) :
    (frame A m).map ((↑) : ℚ → F) = frame A (Matrix.SpecialLinearGroup.map (Rat.castHom F) m) := by
  rw [frame, frame, ← map_dualAction, map_ratCast_mul]
  rfl

omit [CharZero F] in
theorem curveAction_eq_frame (m : SL(2, F)) :
    curveAction A m = frame A m * (curveBasis A).map ((↑) : ℚ → F) := rfl

theorem curveAction_mul_basis_inv (hA : A.det ≠ 0) (m : SL(2, F)) :
    curveAction A m * (curveBasis A)⁻¹.map ((↑) : ℚ → F) = frame A m := by
  rw [curveAction_eq_frame, mul_assoc, curveBasis_mul_inv hA, mul_one]

theorem curveAction_mul_curveAction (hA : A.det ≠ 0) (m m' : SL(2, F)) :
    curveAction A m * curveAction A m' = curveAction A (m * m') := by
  rw [curveAction_eq_frame m', frame, ← mul_assoc, ← mul_assoc, curveAction_mul_basis_inv hA, ← frame_mul]
  rfl

theorem ratCast_curveAction (m : SL(2, ℚ)) : (curveAction A m).map ((↑) : ℚ → F) =
    curveAction A (Matrix.SpecialLinearGroup.map (Rat.castHom F) m) := by
  rw [curveAction_eq_frame, map_ratCast_mul, map_frame]
  rfl

omit [CharZero F] in
theorem continuous_curveAction [TopologicalSpace F] [IsTopologicalRing F] :
    Continuous (curveAction (F := F) A) := by
  refine (continuous_const.matrix_mul (B := dualAction g) ?_).matrix_mul continuous_const
  have h (a b) : Continuous fun m : SL(2, F) => m a b := Continuous.matrix_elem continuous_subtype_val a b
  refine Continuous.congr ?_ fun m => (dualAction_eq m).symm
  exact (((h 1 1).smul continuous_const).matrix_fromBlocks ((h 1 0).neg.smul continuous_const)
    ((h 0 1).neg.smul continuous_const) ((h 0 0).smul continuous_const)).matrix_reindex _ _

theorem hasSlope_of_curvePeriod (hA : A.det ≠ 0) {V : Mx g ℂ} {a : Mat ℂ g} {τ : ℂ}
    (h : ∀ i k, V (zi i) k = (a * NormalizedPeriodMatrix (curvePeriod A τ)) i k) :
    HasSlope (V * (curveBasis A)⁻¹.map ((↑) : ℚ → ℂ)) τ := by
  obtain ⟨r, s, _, _, rfl⟩ := exists_eq_blk V
  have hr : r = a * curvePeriod A τ := Matrix.ext fun i k => by
    simpa [blk, mul_apply, NormalizedPeriodMatrix] using h i (zi k)
  have hs : s = a := Matrix.ext fun i k => by
    simpa [blk, mul_apply, NormalizedPeriodMatrix, Pi.single_apply, -Fin.natAdd_eq_addNat] using h i (wi k)
  rw [inv_eq_right_inv (curveBasis_mul_blk hA), map_blk, blk_mul_blk, hasSlope_blk, hr, hs]
  simp [curvePeriod, mul_assoc, ← map_ratCast_mul, hA]

end MainClauses.AnabelianReciprocity.ProP.Seeds.Transport
