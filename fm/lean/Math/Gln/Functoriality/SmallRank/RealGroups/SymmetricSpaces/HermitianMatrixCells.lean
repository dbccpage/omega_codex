import Mathlib
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.StarRingDefs
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.Defs
import Gln.Functoriality.SmallRank.RealGroups.SymmetricSpaces.GroupActions
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalDensity.Statement
import Gln.Functoriality.SmallRank.Adeles.UnitaryGroups.SiegelSets
import Gln.Functoriality.SmallRank.AutomorphicForms.CohomologyU22.BlockTriangularMatrices
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.EvenMatrixIdentities
import Gln.Functoriality.SmallRank.Heights.UnitaryU22.ProductFormula
import Gln.Functoriality.SmallRank.GroupTheory.ArithmeticGroups.ReductionTheoryPGL2
section
open Matrix
open scoped ComplexOrder
noncomputable section
namespace ArithmeticGroupCohomology.HermitianCellCoordinates

abbrev ComplexMatrixTwo : Type := Matrix (Fin 2) (Fin 2) ℂ

def mkTwo (a : ℝ) (b : ℂ) (d : ℝ) : ComplexMatrixTwo :=
  !![(a : ℂ), b; star b, (((d + Complex.normSq b) / a : ℝ) : ℂ)]

theorem mkTwo_zero_zero (a : ℝ) (b : ℂ) (d : ℝ) : mkTwo a b d 0 0 = (a : ℂ) := rfl
theorem mkTwo_zero_one (a : ℝ) (b : ℂ) (d : ℝ) : mkTwo a b d 0 1 = b := rfl

theorem cont_mkTwo {Y : Type} [TopologicalSpace Y] {f h : Y → ℝ} {g : Y → ℂ} (hf : Continuous f)
    (hg : Continuous g) (hh : Continuous h) (h0 : ∀ y, f y ≠ 0) :
    Continuous fun y => mkTwo (f y) (g y) (h y) := by
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j
  · exact Complex.continuous_ofReal.comp hf
  · exact hg
  · exact continuous_star.comp hg
  · exact Complex.continuous_ofReal.comp
      ((hh.add (Complex.continuous_normSq.comp hg)).div hf h0)

theorem re_cast {z : ℂ} (h : 0 = z.im) : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [← h])

theorem det_mkTwo {a : ℝ} (ha : a ≠ 0) (b : ℂ) (d : ℝ) : (mkTwo a b d).det = d := by
  have h : b * star b = (Complex.normSq b : ℂ) := Complex.mul_conj b
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  rw [mkTwo, det_fin_two_of, h]
  push_cast
  field_simp
  ring

theorem posDef_mkTwo {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (b : ℂ) : (mkTwo a b d).PosDef := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hD : (diagonal ![(a : ℂ), ((d / a : ℝ) : ℂ)]).PosDef := by
    refine posDef_diagonal_iff.2 fun i => ?_
    fin_cases i
    · exact Complex.zero_lt_real.2 ha
    · exact Complex.zero_lt_real.2 (div_pos hd ha)
  have hL : Function.Injective (!![1, b / a; 0, 1] : ComplexMatrixTwo).mulVec :=
    mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 (by simp [det_fin_two_of]))
  have := hD.conjTranspose_mul_mul_same hL
  convert this using 1
  have h : star b * b = (Complex.normSq b : ℂ) := Complex.normSq_eq_conj_mul_self.symm
  ext i j
  fin_cases i <;> fin_cases j
  · simp [mkTwo, mul_apply, Fin.sum_univ_two]
  · simp [mkTwo, mul_apply, Fin.sum_univ_two]
    field_simp
  · simp [mkTwo, mul_apply, Fin.sum_univ_two]
    field_simp
  · simp [mkTwo, mul_apply, Fin.sum_univ_two]
    rw [← h]
    simp only [Complex.star_def]
    field_simp
    ring

theorem posDef_shape {A : ComplexMatrixTwo} (h : A.PosDef) :
    ∃ (a c : ℝ) (b : ℂ), 0 < a ∧ A = !![(a : ℂ), b; star b, (c : ℂ)] := by
  have h0 := h.diag_pos (i := 0)
  have h1 := h.diag_pos (i := 1)
  have e0 := (Complex.pos_iff.1 h0).2
  have e1 := (Complex.pos_iff.1 h1).2
  refine ⟨(A 0 0).re, (A 1 1).re, A 0 1, (Complex.pos_iff.1 h0).1, ?_⟩
  have e := congrFun (congrFun h.isHermitian 1) 0
  simp only [conjTranspose_apply] at e
  ext i j
  fin_cases i <;> fin_cases j
  · simpa using re_cast e0
  · simp
  · simpa using e.symm
  · simpa using re_cast e1

theorem mkTwo_eq {A : ComplexMatrixTwo} (h : A.PosDef) : mkTwo (A 0 0).re (A 0 1) (A.det).re = A := by
  obtain ⟨a, c, b, ha, rfl⟩ := posDef_shape h
  have e : b * star b = (Complex.normSq b : ℂ) := Complex.mul_conj b
  have : (det !![(a : ℂ), b; star b, (c : ℂ)]).re = a * c - Complex.normSq b := by
    rw [det_fin_two_of, e]
    norm_cast
  have hc : (a * c - Complex.normSq b + Complex.normSq b) / a = c := by field_simp; ring
  have h0 : (!![(a : ℂ), b; star b, (c : ℂ)] : ComplexMatrixTwo) 0 0 = a := rfl
  have h1 : (!![(a : ℂ), b; star b, (c : ℂ)] : ComplexMatrixTwo) 0 1 = b := rfl
  rw [h0, h1, this, Complex.ofReal_re, mkTwo, hc]

theorem re_pos_det {A : ComplexMatrixTwo} (h : A.PosDef) : 0 < (A.det).re := (Complex.pos_iff.1 h.det_pos).1
theorem re_pos_corner {A : ComplexMatrixTwo} (h : A.PosDef) : 0 < (A 0 0).re :=
  (Complex.pos_iff.1 (h.diag_pos (i := 0))).1

def cellPos : {A : ComplexMatrixTwo // A.PosDef} ≃ₜ ℝ × ℂ × ℝ where
  toFun A := (Real.log (A.1 0 0).re, A.1 0 1, Real.log (A.1.det).re)
  invFun v := ⟨mkTwo (Real.exp v.1) v.2.1 (Real.exp v.2.2), posDef_mkTwo (Real.exp_pos _) (Real.exp_pos _) _⟩
  left_inv A := Subtype.ext (by
    simp only [Real.exp_log (re_pos_corner A.2), Real.exp_log (re_pos_det A.2)]
    exact mkTwo_eq A.2)
  right_inv v := by
    obtain ⟨s, b, t⟩ := v
    show (Real.log (mkTwo _ _ _ 0 0).re, mkTwo _ _ _ 0 1, Real.log (mkTwo _ _ _).det.re) = _
    rw [mkTwo_zero_zero, mkTwo_zero_one, det_mkTwo (Real.exp_pos s).ne', Complex.ofReal_re, Complex.ofReal_re,
      Real.log_exp, Real.log_exp]
  continuous_toFun := by
    refine Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_)
    · exact Continuous.log (Complex.continuous_re.comp (continuous_subtype_val.matrix_elem 0 0))
        fun A => (re_pos_corner A.2).ne'
    · exact continuous_subtype_val.matrix_elem 0 1
    · exact Continuous.log (Complex.continuous_re.comp (continuous_subtype_val.matrix_det))
        fun A => (re_pos_det A.2).ne'
  continuous_invFun := (cont_mkTwo (Real.continuous_exp.comp continuous_fst)
    (continuous_fst.comp continuous_snd) (Real.continuous_exp.comp (continuous_snd.comp continuous_snd))
    fun _ => (Real.exp_pos _).ne').subtype_mk _

def cellDet : {A : ComplexMatrixTwo // A.PosDef ∧ A.det = 1} ≃ₜ ℝ × ℂ where
  toFun A := (Real.log (A.1 0 0).re, A.1 0 1)
  invFun v := ⟨mkTwo (Real.exp v.1) v.2 1, posDef_mkTwo (Real.exp_pos _) one_pos _, by
    simp [det_mkTwo (Real.exp_pos v.1).ne']⟩
  left_inv A := Subtype.ext (by
    have := mkTwo_eq A.2.1
    simp only [A.2.2, Complex.one_re] at this
    simp only [Real.exp_log (re_pos_corner A.2.1)]
    exact this)
  right_inv v := by
    obtain ⟨s, b⟩ := v
    show (Real.log (mkTwo _ _ _ 0 0).re, mkTwo _ _ _ 0 1) = _
    rw [mkTwo_zero_zero, mkTwo_zero_one, Complex.ofReal_re, Real.log_exp]
  continuous_toFun := by
    refine Continuous.prodMk ?_ ?_
    · exact Continuous.log (Complex.continuous_re.comp (continuous_subtype_val.matrix_elem 0 0))
        fun A => (re_pos_corner A.2.1).ne'
    · exact continuous_subtype_val.matrix_elem 0 1
  continuous_invFun := (cont_mkTwo (Real.continuous_exp.comp continuous_fst) continuous_snd
    continuous_const fun _ => (Real.exp_pos _).ne').subtype_mk _

def mkSkew (p : ℝ) (q : ℂ) (r : ℝ) : ComplexMatrixTwo :=
  !![(p : ℂ) * Complex.I, q; -star q, (r : ℂ) * Complex.I]

theorem skew_mkSkew (p : ℝ) (q : ℂ) (r : ℝ) : (mkSkew p q r)ᴴ = -mkSkew p q r := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mkSkew]

theorem mkSkew_eq {X : ComplexMatrixTwo} (h : Xᴴ = -X) : mkSkew (X 0 0).im (X 0 1) (X 1 1).im = X := by
  have e : ∀ i j, star (X j i) = -X i j := fun i j => congrFun (congrFun h i) j
  have d : ∀ i, ((X i i).im : ℂ) * Complex.I = X i i := fun i => by
    have := congrArg Complex.re (e i i)
    simp at this
    have h0 : (X i i).re = 0 := by linarith
    apply Complex.ext <;> simp [h0]
  ext i j
  fin_cases i <;> fin_cases j
  · simpa [mkSkew] using d 0
  · simp [mkSkew]
  · have e' : (starRingEnd ℂ) (X 0 1) = -X 1 0 := e 1 0
    simp [mkSkew, e']
  · simpa [mkSkew] using d 1

def cellSkew : {X : ComplexMatrixTwo // Xᴴ = -X} ≃ₜ ℝ × ℂ × ℝ where
  toFun X := ((X.1 0 0).im, X.1 0 1, (X.1 1 1).im)
  invFun v := ⟨mkSkew v.1 v.2.1 v.2.2, skew_mkSkew _ _ _⟩
  left_inv X := Subtype.ext (mkSkew_eq X.2)
  right_inv v := by
    obtain ⟨p, q, r⟩ := v
    simp [mkSkew]
  continuous_toFun := (Complex.continuous_im.comp (continuous_subtype_val.matrix_elem 0 0)).prodMk
    ((continuous_subtype_val.matrix_elem 0 1).prodMk
      (Complex.continuous_im.comp (continuous_subtype_val.matrix_elem 1 1)))
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_matrix fun i j => ?_) _
    fin_cases i <;> fin_cases j
    · exact (Complex.continuous_ofReal.comp continuous_fst).mul continuous_const
    · exact continuous_fst.comp continuous_snd
    · exact (continuous_star.comp (continuous_fst.comp continuous_snd)).neg
    · exact (Complex.continuous_ofReal.comp (continuous_snd.comp continuous_snd)).mul continuous_const

end ArithmeticGroupCohomology.HermitianCellCoordinates
end
end
section
open Matrix
open scoped ComplexOrder
noncomputable section
namespace ArithmeticGroupCohomology.HermitianCellCoordinates

abbrev ComplexMatrixFour : Type := Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) ℂ

def mkBlk (A X : ComplexMatrixTwo) : ComplexMatrixFour := fromBlocks A (A * X) (Xᴴ * A) (A⁻¹ + Xᴴ * A * X)

theorem cont_inv {Y : Type} [TopologicalSpace Y] {f : Y → ComplexMatrixTwo} (hf : Continuous f)
    (h : ∀ y, (f y).det ≠ 0) : Continuous fun y => (f y)⁻¹ := by
  simp only [inv_def, Ring.inverse_eq_inv']
  exact (hf.matrix_det.inv₀ h).smul hf.matrix_adjugate

theorem posDef_diagBlk {A D : ComplexMatrixTwo} (hA : A.PosDef) (hD : D.PosDef) :
    (fromBlocks A 0 0 D : ComplexMatrixFour).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · refine IsHermitian.fromBlocks hA.isHermitian (by simp) hD.isHermitian
  · have key : star x ⬝ᵥ ((fromBlocks A 0 0 D : ComplexMatrixFour) *ᵥ x) =
        star (x ∘ Sum.inl) ⬝ᵥ (A *ᵥ (x ∘ Sum.inl)) + star (x ∘ Sum.inr) ⬝ᵥ (D *ᵥ (x ∘ Sum.inr)) := by
      rw [fromBlocks_mulVec]
      simp [dotProduct, Fintype.sum_sum_type]
    rw [key]
    by_cases h1 : x ∘ Sum.inl = (0 : Fin 2 → ℂ)
    · have h2 : x ∘ Sum.inr ≠ (0 : Fin 2 → ℂ) := fun h2 => hx (by
        funext i
        rcases i with i | i
        · exact congrFun h1 i
        · exact congrFun h2 i)
      rw [h1]
      simpa using hD.dotProduct_mulVec_pos h2
    · by_cases h2 : x ∘ Sum.inr = (0 : Fin 2 → ℂ)
      · rw [h2]
        simpa using hA.dotProduct_mulVec_pos h1
      · exact add_pos (hA.dotProduct_mulVec_pos h1) (hD.dotProduct_mulVec_pos h2)

theorem posDef_mkBlk {A X : ComplexMatrixTwo} (hA : A.PosDef) : (mkBlk A X).PosDef := by
  have hD := posDef_diagBlk hA hA.inv
  have hL : Function.Injective (fromBlocks 1 X 0 1 : ComplexMatrixFour).mulVec :=
    mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 (by simp))
  have := hD.conjTranspose_mul_mul_same hL
  convert this using 1
  simp [mkBlk, fromBlocks_multiply, fromBlocks_conjTranspose, add_comm]

theorem blk_sq {A Ai X : ComplexMatrixTwo} (hi : A * Ai = 1) (hj : Ai * A = 1) (hX : Xᴴ = -X) :
    (fromBlocks A (A * X) (Xᴴ * A) (Ai + Xᴴ * A * X) : ComplexMatrixFour) * UnitaryLift.EvenFormMatrix 2 ℂ *
      fromBlocks A (A * X) (Xᴴ * A) (Ai + Xᴴ * A * X) = UnitaryLift.EvenFormMatrix 2 ℂ := by
  rw [hX]
  simp only [UnitaryLift.EvenFormMatrix, fromBlocks_multiply, Matrix.mul_zero, Matrix.mul_one, zero_add, add_zero]
  rw [fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩
  · noncomm_ring
  · linear_combination (norm := noncomm_ring) hi
  · linear_combination (norm := noncomm_ring) hj
  · linear_combination (norm := noncomm_ring) hj * X - X * hi

theorem mkBlk_sq {A X : ComplexMatrixTwo} (hA : A.PosDef) (hX : Xᴴ = -X) :
    mkBlk A X * UnitaryLift.EvenFormMatrix 2 ℂ * mkBlk A X = UnitaryLift.EvenFormMatrix 2 ℂ := by
  have hu : IsUnit A.det := (isUnit_iff_isUnit_det _).1 hA.isUnit
  exact blk_sq (mul_nonsing_inv A hu) (nonsing_inv_mul A hu) hX

theorem blk_rel {A B C : ComplexMatrixTwo}
    (h : (fromBlocks A B Bᴴ C : ComplexMatrixFour) * UnitaryLift.EvenFormMatrix 2 ℂ * fromBlocks A B Bᴴ C = UnitaryLift.EvenFormMatrix 2 ℂ) :
    B * A + A * Bᴴ = 0 ∧ B * B + A * C = 1 := by
  simp only [UnitaryLift.EvenFormMatrix, fromBlocks_multiply, Matrix.mul_zero, Matrix.mul_one, zero_add, add_zero] at h
  rw [fromBlocks_inj] at h
  exact ⟨h.1, h.2.1⟩

theorem blk_core {A B C Ai : ComplexMatrixTwo} (hi : A * Ai = 1) (hj : Ai * A = 1) (hs : Aiᴴ = Ai)
    (h1 : B * A + A * Bᴴ = 0) (h2 : B * B + A * C = 1) :
    (Ai * B)ᴴ = -(Ai * B) ∧
      (fromBlocks A (A * (Ai * B)) ((Ai * B)ᴴ * A) (Ai + (Ai * B)ᴴ * A * (Ai * B)) : ComplexMatrixFour) =
        fromBlocks A B Bᴴ C := by
  have sk : Bᴴ * Ai = -(Ai * B) := by
    linear_combination (norm := noncomm_ring) Ai * h1 * Ai - (Ai * B) * hi - hj * (Bᴴ * Ai)
  have e1 : A * (Ai * B) = B := by rw [← Matrix.mul_assoc, hi, Matrix.one_mul]
  have e2 : (Ai * B)ᴴ * A = Bᴴ := by
    rw [conjTranspose_mul, hs, Matrix.mul_assoc, hj, Matrix.mul_one]
  have e3 : Ai + Bᴴ * (Ai * B) = C := by
    rw [← Matrix.mul_assoc, sk]
    linear_combination (norm := noncomm_ring) -(Ai * h2) + hj * C
  refine ⟨by rw [conjTranspose_mul, hs, sk], ?_⟩
  rw [e1, e2, e3]

theorem blk_facts {Q : ComplexMatrixFour} (hQ : Q.PosDef) (h : Q * UnitaryLift.EvenFormMatrix 2 ℂ * Q = UnitaryLift.EvenFormMatrix 2 ℂ) :
    Q.toBlocks₁₁.PosDef ∧ (Q.toBlocks₁₁⁻¹ * Q.toBlocks₁₂)ᴴ = -(Q.toBlocks₁₁⁻¹ * Q.toBlocks₁₂) ∧
      mkBlk Q.toBlocks₁₁ (Q.toBlocks₁₁⁻¹ * Q.toBlocks₁₂) = Q := by
  have hA : Q.toBlocks₁₁.PosDef := hQ.submatrix Sum.inl_injective
  have e21 : Q.toBlocks₁₂ᴴ = Q.toBlocks₂₁ := by
    ext i j
    exact hQ.isHermitian.apply _ _
  have e : (fromBlocks Q.toBlocks₁₁ Q.toBlocks₁₂ Q.toBlocks₁₂ᴴ Q.toBlocks₂₂ : ComplexMatrixFour) = Q := by
    rw [e21, fromBlocks_toBlocks]
  have hu : IsUnit Q.toBlocks₁₁.det := (isUnit_iff_isUnit_det _).1 hA.isUnit
  obtain ⟨h1, h2⟩ := blk_rel (A := Q.toBlocks₁₁) (B := Q.toBlocks₁₂) (C := Q.toBlocks₂₂) (by rw [e]; exact h)
  have hs : (Q.toBlocks₁₁⁻¹)ᴴ = Q.toBlocks₁₁⁻¹ := by
    rw [conjTranspose_nonsing_inv, hA.isHermitian.eq]
  obtain ⟨c1, c2⟩ := blk_core (mul_nonsing_inv _ hu) (nonsing_inv_mul _ hu) hs h1 h2
  exact ⟨hA, c1, c2.trans e⟩

def cellBlk : {Q : ComplexMatrixFour // Q.PosDef ∧ Q * UnitaryLift.EvenFormMatrix 2 ℂ * Q = UnitaryLift.EvenFormMatrix 2 ℂ} ≃ₜ
    {A : ComplexMatrixTwo // A.PosDef} × {X : ComplexMatrixTwo // Xᴴ = -X} where
  toFun Q := (⟨Q.1.toBlocks₁₁, (blk_facts Q.2.1 Q.2.2).1⟩,
    ⟨Q.1.toBlocks₁₁⁻¹ * Q.1.toBlocks₁₂, (blk_facts Q.2.1 Q.2.2).2.1⟩)
  invFun v := ⟨mkBlk v.1.1 v.2.1, posDef_mkBlk v.1.2, mkBlk_sq v.1.2 v.2.2⟩
  left_inv Q := Subtype.ext (blk_facts Q.2.1 Q.2.2).2.2
  right_inv v := by
    obtain ⟨⟨A, hA⟩, ⟨X, hX⟩⟩ := v
    have hj := nonsing_inv_mul A ((isUnit_iff_isUnit_det _).1 hA.isUnit)
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · show (mkBlk A X).toBlocks₁₁ = A
      simp only [mkBlk, toBlocks_fromBlocks₁₁]
    · show (mkBlk A X).toBlocks₁₁⁻¹ * (mkBlk A X).toBlocks₁₂ = X
      simp only [mkBlk, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂]
      rw [← Matrix.mul_assoc, hj, Matrix.one_mul]
  continuous_toFun := by
    have c1 : Continuous fun Q : {Q : ComplexMatrixFour // Q.PosDef ∧ Q * UnitaryLift.EvenFormMatrix 2 ℂ * Q = UnitaryLift.EvenFormMatrix 2 ℂ} =>
        Q.1.toBlocks₁₁ := continuous_matrix fun i j => continuous_subtype_val.matrix_elem _ _
    have c2 : Continuous fun Q : {Q : ComplexMatrixFour // Q.PosDef ∧ Q * UnitaryLift.EvenFormMatrix 2 ℂ * Q = UnitaryLift.EvenFormMatrix 2 ℂ} =>
        Q.1.toBlocks₁₂ := continuous_matrix fun i j => continuous_subtype_val.matrix_elem _ _
    exact (c1.subtype_mk _).prodMk
      (((cont_inv c1 fun Q => (blk_facts Q.2.1 Q.2.2).1.det_pos.ne').matrix_mul c2).subtype_mk _)
  continuous_invFun := by
    have a : Continuous fun v : {A : ComplexMatrixTwo // A.PosDef} × {X : ComplexMatrixTwo // Xᴴ = -X} => v.1.1 :=
      continuous_subtype_val.comp continuous_fst
    have x : Continuous fun v : {A : ComplexMatrixTwo // A.PosDef} × {X : ComplexMatrixTwo // Xᴴ = -X} => v.2.1 :=
      continuous_subtype_val.comp continuous_snd
    exact Continuous.subtype_mk (Continuous.matrix_fromBlocks a (a.matrix_mul x)
      (x.matrix_conjTranspose.matrix_mul a) ((cont_inv a fun v => v.1.2.det_pos.ne').add
        ((x.matrix_conjTranspose.matrix_mul a).matrix_mul x))) _

end ArithmeticGroupCohomology.HermitianCellCoordinates
end
end
section
open Matrix
open scoped ComplexOrder
noncomputable section
namespace ArithmeticGroupCohomology
namespace HermitianCellCoordinates

def cellPi {ι Y V : Type} [TopologicalSpace Y] [TopologicalSpace V] (p : Y → Prop)
    (e : {y // p y} ≃ₜ V) : {Q : ι → Y // ∀ w, p (Q w)} ≃ₜ (ι → V) where
  toFun Q w := e ⟨Q.1 w, Q.2 w⟩
  invFun v := ⟨fun w => (e.symm (v w)).1, fun w => (e.symm (v w)).2⟩
  left_inv Q := Subtype.ext (funext fun w => by simp)
  right_inv v := funext fun w => by simp
  continuous_toFun := continuous_pi fun w => e.continuous.comp
    (((continuous_apply w).comp continuous_subtype_val).subtype_mk _)
  continuous_invFun := Continuous.subtype_mk
    (continuous_pi fun w => continuous_subtype_val.comp (e.symm.continuous.comp (continuous_apply w))) _

def cellFlat {V : Type} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V] {n : ℕ} (h : Module.finrank ℝ V = n) :
    V ≃ₜ (Fin n → ℝ) :=
  (ContinuousLinearEquiv.ofFinrankEq (by rw [h]; simp) : V ≃L[ℝ] (Fin n → ℝ)).toHomeomorph

end HermitianCellCoordinates
open HermitianCellCoordinates

theorem euclideanCellUnitary₂ : EuclideanCellUnitary := by
  intro E _ _ _
  have e : {Q : AutomorphicRepresentationsGL.CP E → ComplexMatrixFour // ∀ w, (Q w).PosDef ∧ Q w * UnitaryLift.EvenFormMatrix 2 ℂ * Q w = UnitaryLift.EvenFormMatrix 2 ℂ} ≃ₜ
      (AutomorphicRepresentationsGL.CP E → (ℝ × ℂ × ℝ) × (ℝ × ℂ × ℝ)) :=
    cellPi (fun Q : ComplexMatrixFour => Q.PosDef ∧ Q * UnitaryLift.EvenFormMatrix 2 ℂ * Q = UnitaryLift.EvenFormMatrix 2 ℂ)
      (cellBlk.trans (cellPos.prodCongr cellSkew))
  exact ⟨Homeomorph.trans e (cellFlat (by
    simp [Module.finrank_pi_fintype, Module.finrank_prod, Complex.finrank_real_complex, mul_comm]))⟩

theorem euclideanCellPGL₂ : EuclideanCellPGL := by
  intro E _ _ _
  have e : {Q : AutomorphicRepresentationsGL.CP E → ComplexMatrixTwo // ∀ w, (Q w).PosDef ∧ (Q w).det = 1} ≃ₜ (AutomorphicRepresentationsGL.CP E → ℝ × ℂ) :=
    cellPi (fun Q : ComplexMatrixTwo => Q.PosDef ∧ Q.det = 1) cellDet
  exact ⟨Homeomorph.trans e (cellFlat (by
    simp [Module.finrank_pi_fintype, Module.finrank_prod, Complex.finrank_real_complex, mul_comm]))⟩

end ArithmeticGroupCohomology
end
end
section
open Matrix
open scoped ComplexOrder
noncomputable section
namespace ArithmeticGroupCohomology.PositiveDefiniteTwoByTwo

abbrev ComplexMatrixTwo : Type := Matrix (Fin 2) (Fin 2) ℂ

def inverseHermitianValue (x : Fin 2 → ℂ) (Y : ComplexMatrixTwo) : ℝ := (star x ⬝ᵥ (Y⁻¹ *ᵥ x)).re

theorem conv_prod {ι V : Type} [Fintype ι] [AddCommGroup V] [Module ℝ V] {C : Set V} (f : ι → V → ℝ)
    (hf : ∀ i, ∀ p ∈ C, 0 < f i p) (hc : ∀ i, ConcaveOn ℝ C fun p => (f i p)⁻¹) (hC : Convex ℝ C)
    {c : ℝ} (c0 : 0 < c) : Convex ℝ {p | p ∈ C ∧ ∏ i, f i p < c} := by
  have hl : ∀ i, ConcaveOn ℝ C fun p => Real.log (f i p)⁻¹ := fun i => by
    refine ⟨hC, fun p hp q hq a b ha hb hab => ?_⟩
    have hp' : 0 < (f i p)⁻¹ := inv_pos.2 (hf i p hp)
    have hq' : 0 < (f i q)⁻¹ := inv_pos.2 (hf i q hq)
    have h1 := (hc i).2 hp hq ha hb hab
    have h2 := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.2 hp') (Set.mem_Ioi.2 hq') ha hb hab
    have hm : 0 < a • (f i p)⁻¹ + b • (f i q)⁻¹ :=
      convex_Ioi (0 : ℝ) (Set.mem_Ioi.2 hp') (Set.mem_Ioi.2 hq') ha hb hab
    exact h2.trans (Real.log_le_log hm h1)
  have hL : ConcaveOn ℝ C fun p => ∑ i, Real.log (f i p)⁻¹ := by
    refine ⟨hC, fun p hp q hq a b ha hb hab => ?_⟩
    simp only [Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => (hl i).2 hp hq ha hb hab
  convert hL.convex_gt (-Real.log c) using 1
  ext p
  show (p ∈ C ∧ _) ↔ (p ∈ C ∧ _)
  refine and_congr_right fun hp => ?_
  have e : ∑ i, Real.log (f i p)⁻¹ = -Real.log (∏ i, f i p) := by
    rw [Real.log_prod fun i _ => (hf i p hp).ne', ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => Real.log_inv _
  rw [e, neg_lt_neg_iff, Real.log_lt_log_iff (Finset.prod_pos fun i _ => hf i p hp) c0]

theorem star_dot (x a : Fin 2 → ℂ) : star (star x ⬝ᵥ a) = star a ⬝ᵥ x := by
  rw [star_dotProduct, star_star, dotProduct_comm]

theorem ge_inv {Y : ComplexMatrixTwo} (hY : Y.PosDef) {x y a : Fin 2 → ℂ} (hy : Y *ᵥ y = x)
    (hr : 0 < (star x ⬝ᵥ y).re) (ha : star x ⬝ᵥ a = 1) :
    ((star x ⬝ᵥ y).re)⁻¹ ≤ (star a ⬝ᵥ (Y *ᵥ a)).re := by
  have hH : Yᴴ = Y := hY.isHermitian
  set r := (star x ⬝ᵥ y).re with hrdef
  have hs : star y ᵥ* Y = star x := by rw [← hy, star_mulVec, hH]
  have e1 : star y ⬝ᵥ (Y *ᵥ a) = 1 := by rw [dotProduct_mulVec, hs, ha]
  have e2 : star a ⬝ᵥ (Y *ᵥ y) = 1 := by rw [hy, ← star_dot, ha, star_one]
  have e3 : (star y ⬝ᵥ (Y *ᵥ y)).re = r := by rw [dotProduct_mulVec, hs]
  have h0 := hY.posSemidef.dotProduct_mulVec_nonneg (a - ((r⁻¹ : ℝ) : ℂ) • y)
  have h1 := (Complex.le_def.1 h0).1
  have hexp : star (a - ((r⁻¹ : ℝ) : ℂ) • y) ⬝ᵥ (Y *ᵥ (a - ((r⁻¹ : ℝ) : ℂ) • y)) =
      star a ⬝ᵥ (Y *ᵥ a) - ((r⁻¹ : ℝ) : ℂ) * (star a ⬝ᵥ (Y *ᵥ y)) - ((r⁻¹ : ℝ) : ℂ) * (star y ⬝ᵥ (Y *ᵥ a))
        + ((r⁻¹ : ℝ) : ℂ) * ((r⁻¹ : ℝ) : ℂ) * (star y ⬝ᵥ (Y *ᵥ y)) := by
    simp only [star_sub, star_smul, mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
    ring
  rw [hexp, e1, e2] at h1
  simp only [Complex.zero_re, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.one_re, Complex.one_im, Complex.mul_im, e3] at h1
  have hri : r⁻¹ * r = 1 := inv_mul_cancel₀ hr.ne'
  nlinarith [h1, hri]

theorem posDef_comb {Y Z : ComplexMatrixTwo} (hY : Y.PosDef) (hZ : Z.PosDef) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : (a • Y + b • Z).PosDef := by
  have key : ∀ (t : ℝ) (W : ComplexMatrixTwo), t • W = (t : ℂ) • W := fun t W => by ext i j; simp
  rcases ha.eq_or_lt with rfl | ha'
  · have : b = 1 := by linarith
    simpa [this] using hZ
  rcases hb.eq_or_lt with rfl | hb'
  · have : a = 1 := by linarith
    simpa [this] using hY
  rw [key, key]
  exact (hY.smul (Complex.zero_lt_real.2 ha')).add (hZ.smul (Complex.zero_lt_real.2 hb'))

theorem qvalue_eq {Y : ComplexMatrixTwo} (hY : Y.PosDef) {x : Fin 2 → ℂ} : (inverseHermitianValue x Y : ℂ) = star x ⬝ᵥ (Y⁻¹ *ᵥ x) := by
  have h := Complex.le_def.1 (hY.inv.posSemidef.dotProduct_mulVec_nonneg x)
  exact Complex.ext (by simp [inverseHermitianValue]) (by simpa using h.2)

theorem qvalue_pos {Y : ComplexMatrixTwo} (hY : Y.PosDef) {x : Fin 2 → ℂ} (hx : x ≠ 0) : 0 < inverseHermitianValue x Y :=
  (Complex.pos_iff.1 (hY.inv.dotProduct_mulVec_pos hx)).1

theorem inv_inverseHermitianValue_le {Y : ComplexMatrixTwo} (hY : Y.PosDef) {x a : Fin 2 → ℂ} (hx : x ≠ 0) (ha : star x ⬝ᵥ a = 1) :
    (inverseHermitianValue x Y)⁻¹ ≤ (star a ⬝ᵥ (Y *ᵥ a)).re := by
  have hu : IsUnit Y.det := (isUnit_iff_isUnit_det _).1 hY.isUnit
  exact ge_inv hY (mulVec_mulVec .. |>.trans (by rw [mul_nonsing_inv Y hu, one_mulVec])) (qvalue_pos hY hx) ha

theorem exists_inv_inverseHermitianValue_eq {Y : ComplexMatrixTwo} (hY : Y.PosDef) {x : Fin 2 → ℂ} (hx : x ≠ 0) :
    ∃ a, star x ⬝ᵥ a = 1 ∧ (inverseHermitianValue x Y)⁻¹ = (star a ⬝ᵥ (Y *ᵥ a)).re := by
  have hu : IsUnit Y.det := (isUnit_iff_isUnit_det _).1 hY.isUnit
  have hr := qvalue_pos hY hx
  have hc := qvalue_eq hY (x := x)
  have hrc : (inverseHermitianValue x Y : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hyx : Y *ᵥ (Y⁻¹ *ᵥ x) = x := by rw [mulVec_mulVec, mul_nonsing_inv Y hu, one_mulVec]
  refine ⟨(((inverseHermitianValue x Y)⁻¹ : ℝ) : ℂ) • (Y⁻¹ *ᵥ x), ?_, ?_⟩
  · rw [dotProduct_smul, ← hc]
    simp [hrc]
  · have hs : star (Y⁻¹ *ᵥ x) ⬝ᵥ x = (inverseHermitianValue x Y : ℂ) := by
      rw [← star_dot, ← hc, Complex.star_def, Complex.conj_ofReal]
    simp only [star_smul, mulVec_smul, dotProduct_smul, smul_dotProduct, hyx, hs, smul_eq_mul, Complex.star_def,
      Complex.conj_ofReal]
    have e : (((inverseHermitianValue x Y)⁻¹ : ℝ) : ℂ) * ((((inverseHermitianValue x Y)⁻¹ : ℝ) : ℂ) * (inverseHermitianValue x Y : ℂ)) = (((inverseHermitianValue x Y)⁻¹ : ℝ) : ℂ) := by
      rw [Complex.ofReal_inv]
      field_simp
    rw [e, Complex.ofReal_re]

theorem inv_inverseHermitianValue_concave {x : Fin 2 → ℂ} (hx : x ≠ 0) {Y Z : ComplexMatrixTwo} (hY : Y.PosDef) (hZ : Z.PosDef) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * (inverseHermitianValue x Y)⁻¹ + b * (inverseHermitianValue x Z)⁻¹ ≤ (inverseHermitianValue x (a • Y + b • Z))⁻¹ := by
  obtain ⟨u, hu, e⟩ := exists_inv_inverseHermitianValue_eq (posDef_comb hY hZ ha hb hab) hx
  rw [e]
  have h1 := inv_inverseHermitianValue_le hY hx hu
  have h2 := inv_inverseHermitianValue_le hZ hx hu
  have : (star u ⬝ᵥ ((a • Y + b • Z) *ᵥ u)).re = a * (star u ⬝ᵥ (Y *ᵥ u)).re + b * (star u ⬝ᵥ (Z *ᵥ u)).re := by
    simp only [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, Complex.add_re, Complex.real_smul,
      Complex.re_ofReal_mul]
  rw [this]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)

end ArithmeticGroupCohomology.PositiveDefiniteTwoByTwo
end
end
section
open Matrix Topology NumberField
open scoped ComplexOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.PositiveDefiniteTwoByTwo

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

def mkDetOne (a : ℝ) (b : ℂ) : ComplexMatrixTwo := !![(a : ℂ), b; star b, (((1 + Complex.normSq b) / a : ℝ) : ℂ)]

theorem det_mkDetOne {a : ℝ} (ha : a ≠ 0) (b : ℂ) : (mkDetOne a b).det = 1 := by
  have h : b * star b = (Complex.normSq b : ℂ) := Complex.mul_conj b
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  rw [mkDetOne, det_fin_two_of, h]
  push_cast
  field_simp
  ring

theorem posDef_mkDetOne {a : ℝ} (ha : 0 < a) (b : ℂ) : (mkDetOne a b).PosDef := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hD : (diagonal ![(a : ℂ), (((1 / a : ℝ)) : ℂ)]).PosDef := by
    refine posDef_diagonal_iff.2 fun i => ?_
    fin_cases i
    · exact Complex.zero_lt_real.2 ha
    · exact Complex.zero_lt_real.2 (div_pos one_pos ha)
  have hL : Function.Injective (!![1, b / a; 0, 1] : ComplexMatrixTwo).mulVec :=
    mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 (by simp [det_fin_two_of]))
  have := hD.conjTranspose_mul_mul_same hL
  convert this using 1
  have h : (Complex.normSq b : ℂ) = (starRingEnd ℂ) b * b := Complex.normSq_eq_conj_mul_self
  ext i j
  fin_cases i <;> fin_cases j
  · simp [mkDetOne, mul_apply, Fin.sum_univ_two]
  · simp [mkDetOne, mul_apply, Fin.sum_univ_two]
    field_simp
  · simp [mkDetOne, mul_apply, Fin.sum_univ_two]
    field_simp
  · simp [mkDetOne, mul_apply, Fin.sum_univ_two]
    rw [h]
    field_simp
    try ring

theorem mkDetOne_eq {A : ComplexMatrixTwo} (h : A.PosDef) (hd : A.det = 1) : mkDetOne (A 0 0).re (A 0 1) = A := by
  have h0 := h.diag_pos (i := 0)
  have h1 := h.diag_pos (i := 1)
  have e0 := (Complex.pos_iff.1 h0)
  have e1 := (Complex.pos_iff.1 h1).2
  have e := congrFun (congrFun h.isHermitian 1) 0
  simp only [conjTranspose_apply] at e
  have c0 : A 0 0 = ((A 0 0).re : ℂ) := Complex.ext (by simp) (by simp [← e0.2])
  have c1 : A 1 1 = ((A 1 1).re : ℂ) := Complex.ext (by simp) (by simp [← e1])
  have hn : (Complex.normSq (A 0 1) : ℂ) = A 0 1 * A 1 0 := by
    rw [← Complex.mul_conj, ← e]; rfl
  have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by rw [← det_fin_two, hd]
  have ha' : ((A 0 0).re : ℂ) ≠ 0 := by exact_mod_cast e0.1.ne'
  have hc : (((1 + Complex.normSq (A 0 1)) / (A 0 0).re : ℝ) : ℂ) = A 1 1 := by
    push_cast
    rw [hn, ← c0, ← hdet]
    have : A 0 0 ≠ 0 := by rw [c0]; exact ha'
    field_simp
    ring
  ext i j
  fin_cases i <;> fin_cases j
  · simpa [mkDetOne] using c0.symm
  · simp [mkDetOne]
  · simpa [mkDetOne] using e
  · simpa [mkDetOne] using hc

def chartP (Q : HyperbolicThreeSpaces E) : AutomorphicRepresentationsGL.CP E → ℝ × ℂ := fun w => (((Q.1 w) 0 0).re⁻¹, (Q.1 w) 0 1)

def halfSpaceProduct (ι : Type) : Set (ι → ℝ × ℂ) := {p | ∀ w, 0 < (p w).1}

theorem corner_pos {A : ComplexMatrixTwo} (h : A.PosDef) : 0 < (A 0 0).re := (Complex.pos_iff.1 (h.diag_pos (i := 0))).1

theorem chartP_mem (Q : HyperbolicThreeSpaces E) : chartP Q ∈ halfSpaceProduct (AutomorphicRepresentationsGL.CP E) := fun w => inv_pos.2 (corner_pos (Q.2 w).1)

theorem chartP_surj {p : AutomorphicRepresentationsGL.CP E → ℝ × ℂ} (hp : p ∈ halfSpaceProduct (AutomorphicRepresentationsGL.CP E)) : ∃ Q : HyperbolicThreeSpaces E, chartP Q = p := by
  refine ⟨⟨fun w => mkDetOne (p w).1⁻¹ (p w).2,
    fun w => ⟨posDef_mkDetOne (inv_pos.2 (hp w)) _, det_mkDetOne (inv_pos.2 (hp w)).ne' _⟩⟩, ?_⟩
  funext w
  refine Prod.ext ?_ rfl
  show (((mkDetOne (p w).1⁻¹ (p w).2) 0 0).re)⁻¹ = _
  simp [mkDetOne]

theorem convex_halfSpaceProduct (ι : Type) : Convex ℝ (halfSpaceProduct ι) := fun _ hp _ hq _ _ ha hb hab w =>
  convex_Ioi (0 : ℝ) (Set.mem_Ioi.2 (hp w)) (Set.mem_Ioi.2 (hq w)) ha hb hab

theorem chartP_cont : Continuous (chartP : HyperbolicThreeSpaces E → _) := by
  refine continuous_pi fun w => ?_
  have hq : Continuous fun Q : HyperbolicThreeSpaces E => Q.1 w := (continuous_apply w).comp continuous_subtype_val
  exact ((Complex.continuous_re.comp (hq.matrix_elem 0 0)).inv₀
    fun Q => (corner_pos (Q.2 w).1).ne').prodMk (hq.matrix_elem 0 1)

theorem chartP_emb : IsEmbedding (chartP : HyperbolicThreeSpaces E → _) := by
  let W := {p : AutomorphicRepresentationsGL.CP E → ℝ × ℂ // ∀ w, (p w).1 ≠ 0}
  let G : W → (AutomorphicRepresentationsGL.CP E → ComplexMatrixTwo) := fun p w => mkDetOne (p.1 w).1⁻¹ (p.1 w).2
  let F : HyperbolicThreeSpaces E → W := fun Q => ⟨chartP Q, fun w => (chartP_mem Q w).ne'⟩
  have cF : Continuous F := chartP_cont.subtype_mk _
  have cG : Continuous G := by
    refine continuous_pi fun w => ?_
    have h1 : Continuous fun p : W => (p.1 w).1 :=
      continuous_fst.comp ((continuous_apply w).comp continuous_subtype_val)
    have h2 : Continuous fun p : W => (p.1 w).2 :=
      continuous_snd.comp ((continuous_apply w).comp continuous_subtype_val)
    have h3 : Continuous fun p : W => (p.1 w).1⁻¹ := h1.inv₀ fun p => p.2 w
    refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j
    · exact Complex.continuous_ofReal.comp h3
    · exact h2
    · exact continuous_star.comp h2
    · exact Complex.continuous_ofReal.comp
        ((continuous_const.add (Complex.continuous_normSq.comp h2)).div h3 fun p => inv_ne_zero (p.2 w))
  have hgf : G ∘ F = Subtype.val := by
    funext Q w
    show mkDetOne ((Q.1 w) 0 0).re⁻¹⁻¹ ((Q.1 w) 0 1) = Q.1 w
    rw [inv_inv, mkDetOne_eq (Q.2 w).1 (Q.2 w).2]
  have hE : IsEmbedding (G ∘ F) := by rw [hgf]; exact IsEmbedding.subtypeVal
  exact IsEmbedding.subtypeVal.comp (IsEmbedding.of_comp cF cG hE)

theorem archHeightPGL_eq (Q : HyperbolicThreeSpaces E) : archHeightPGL Q (![1, 0] : Fin 2 → E) = ∏ w, ((chartP Q w).1)⁻¹ := by
  refine Finset.prod_congr rfl fun w _ => ?_
  have hv : (fun i => AutomorphicRepresentationsGL.coE w ((![1, 0] : Fin 2 → E) i)) = ![1, 0] := by
    funext i
    fin_cases i <;> simp
  rw [hv]
  simp [chartP, dotProduct, mulVec, Fin.sum_univ_two]

theorem imageP_eq (c : ℝ) : chartP '' {Q : HyperbolicThreeSpaces E | archHeightPGL Q (![1, 0] : Fin 2 → E) < c} =
    {p | p ∈ halfSpaceProduct (AutomorphicRepresentationsGL.CP E) ∧ ∏ w, ((p w).1)⁻¹ < c} := by
  ext p
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    refine ⟨chartP_mem Q, ?_⟩
    rw [← archHeightPGL_eq]
    exact hQ
  · rintro ⟨hp, h⟩
    obtain ⟨Q, rfl⟩ := chartP_surj hp
    refine ⟨Q, ?_, rfl⟩
    show archHeightPGL Q _ < c
    rw [archHeightPGL_eq]
    exact h

theorem convex_chartP_image_archHeightPGL_lt {c : ℝ} (c0 : 0 < c) :
    Convex ℝ (chartP '' {Q : HyperbolicThreeSpaces E | archHeightPGL Q (![1, 0] : Fin 2 → E) < c}) := by
  rw [imageP_eq]
  refine conv_prod (C := halfSpaceProduct (AutomorphicRepresentationsGL.CP E)) (fun w p => ((p w).1)⁻¹) (fun w p hp => inv_pos.2 (hp w))
    (fun w => ⟨convex_halfSpaceProduct _, fun p hp q hq a b ha hb hab => ?_⟩) (convex_halfSpaceProduct _) c0
  simp

end ArithmeticGroupCohomology.PositiveDefiniteTwoByTwo
end
end
section
open Matrix
open scoped ComplexOrder
noncomputable section
namespace ArithmeticGroupCohomology.PositiveDefiniteTwoByTwo

abbrev ComplexMatrixFour : Type := Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) ℂ

def mkBlk (A X : ComplexMatrixTwo) : ComplexMatrixFour := fromBlocks A (A * X) (Xᴴ * A) (A⁻¹ + Xᴴ * A * X)

theorem cont_inv {Y : Type} [TopologicalSpace Y] {f : Y → ComplexMatrixTwo} (hf : Continuous f)
    (h : ∀ y, (f y).det ≠ 0) : Continuous fun y => (f y)⁻¹ := by
  simp only [inv_def, Ring.inverse_eq_inv']
  exact (hf.matrix_det.inv₀ h).smul hf.matrix_adjugate

theorem det_inv_ne {Y : ComplexMatrixTwo} (h : Y.det ≠ 0) : (Y⁻¹).det ≠ 0 := by
  rw [det_nonsing_inv, Ring.inverse_eq_inv']
  exact inv_ne_zero h

theorem cont_mkBlk {Y : Type} [TopologicalSpace Y] {f g : Y → ComplexMatrixTwo} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ y, (f y).det ≠ 0) : Continuous fun y => mkBlk (f y) (g y) :=
  Continuous.matrix_fromBlocks hf (hf.matrix_mul hg) (hg.matrix_conjTranspose.matrix_mul hf)
    ((cont_inv hf h).add ((hg.matrix_conjTranspose.matrix_mul hf).matrix_mul hg))

theorem posDef_diagBlk {A D : ComplexMatrixTwo} (hA : A.PosDef) (hD : D.PosDef) :
    (fromBlocks A 0 0 D : ComplexMatrixFour).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · refine IsHermitian.fromBlocks hA.isHermitian (by simp) hD.isHermitian
  · have key : star x ⬝ᵥ ((fromBlocks A 0 0 D : ComplexMatrixFour) *ᵥ x) =
        star (x ∘ Sum.inl) ⬝ᵥ (A *ᵥ (x ∘ Sum.inl)) + star (x ∘ Sum.inr) ⬝ᵥ (D *ᵥ (x ∘ Sum.inr)) := by
      rw [fromBlocks_mulVec]
      simp [dotProduct, Fintype.sum_sum_type]
    rw [key]
    by_cases h1 : x ∘ Sum.inl = (0 : Fin 2 → ℂ)
    · have h2 : x ∘ Sum.inr ≠ (0 : Fin 2 → ℂ) := fun h2 => hx (by
        funext i
        rcases i with i | i
        · exact congrFun h1 i
        · exact congrFun h2 i)
      rw [h1]
      simpa using hD.dotProduct_mulVec_pos h2
    · by_cases h2 : x ∘ Sum.inr = (0 : Fin 2 → ℂ)
      · rw [h2]
        simpa using hA.dotProduct_mulVec_pos h1
      · exact add_pos (hA.dotProduct_mulVec_pos h1) (hD.dotProduct_mulVec_pos h2)

theorem posDef_mkBlk {A X : ComplexMatrixTwo} (hA : A.PosDef) : (mkBlk A X).PosDef := by
  have hu : IsUnit A.det := (isUnit_iff_isUnit_det _).1 hA.isUnit
  have hD := posDef_diagBlk hA hA.inv
  have hL : Function.Injective (fromBlocks 1 X 0 1 : ComplexMatrixFour).mulVec :=
    mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 (by simp))
  have := hD.conjTranspose_mul_mul_same hL
  convert this using 1
  simp [mkBlk, fromBlocks_multiply, fromBlocks_conjTranspose, add_comm]

theorem mkBlk_sq {A X : ComplexMatrixTwo} (hA : A.PosDef) (hX : Xᴴ = -X) :
    mkBlk A X * UnitaryLift.EvenFormMatrix 2 ℂ * mkBlk A X = UnitaryLift.EvenFormMatrix 2 ℂ := by
  have hu : IsUnit A.det := (isUnit_iff_isUnit_det _).1 hA.isUnit
  have hi : A * A⁻¹ = 1 := mul_nonsing_inv A hu
  have hj : A⁻¹ * A = 1 := nonsing_inv_mul A hu
  rw [mkBlk, hX, UnitaryLift.EvenFormMatrix]
  generalize A⁻¹ = Ai at hi hj
  simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.mul_one, zero_add, add_zero]
  have e1 : A * X * A + A * (-X * A) = 0 := by noncomm_ring
  have e2 : A * X * (A * X) + A * (Ai + -X * A * X) = 1 := by
    have : A * (Ai + -X * A * X) = A * Ai - A * X * (A * X) := by noncomm_ring
    rw [this, hi]; abel
  have e3 : (Ai + -X * A * X) * A + -X * A * (-X * A) = 1 := by
    have : (Ai + -X * A * X) * A = Ai * A - X * A * X * A := by noncomm_ring
    rw [this, hj]
    have : -X * A * (-X * A) = X * A * X * A := by noncomm_ring
    rw [this]; abel
  have e4 : (Ai + -X * A * X) * (A * X) + -X * A * (Ai + -X * A * X) = 0 := by
    have h1 : (Ai + -X * A * X) * (A * X) = (Ai * A) * X - X * A * X * A * X := by noncomm_ring
    have h2 : -X * A * (Ai + -X * A * X) = -X * (A * Ai) + X * A * X * A * X := by noncomm_ring
    rw [h1, h2, hi, hj]; noncomm_ring
  rw [e1, e2, e3, e4]

theorem blk_eq {Q : ComplexMatrixFour} (hP : Q.PosDef) (hS : Q * UnitaryLift.EvenFormMatrix 2 ℂ * Q = UnitaryLift.EvenFormMatrix 2 ℂ) :
    Q.toBlocks₁₁.PosDef ∧ (Q.toBlocks₁₁⁻¹ * Q.toBlocks₁₂)ᴴ = -(Q.toBlocks₁₁⁻¹ * Q.toBlocks₁₂) ∧
      Q = mkBlk Q.toBlocks₁₁ (Q.toBlocks₁₁⁻¹ * Q.toBlocks₁₂) := by
  have hA : Q.toBlocks₁₁.PosDef := hP.submatrix Sum.inl_injective
  have hQ : Q = fromBlocks Q.toBlocks₁₁ Q.toBlocks₁₂ Q.toBlocks₁₂ᴴ Q.toBlocks₂₂ := by
    conv_lhs => rw [← fromBlocks_toBlocks Q]
    congr 1
    ext i j
    exact (congrFun (congrFun hP.isHermitian (.inr i)) (.inl j)).symm
  generalize Q.toBlocks₁₁ = A at hA hQ ⊢
  generalize Q.toBlocks₁₂ = B at hQ ⊢
  generalize Q.toBlocks₂₂ = D at hQ ⊢
  have hu : IsUnit A.det := (isUnit_iff_isUnit_det _).1 hA.isUnit
  have hi : A * A⁻¹ = 1 := mul_nonsing_inv A hu
  have hj : A⁻¹ * A = 1 := nonsing_inv_mul A hu
  have hh : (A⁻¹)ᴴ = A⁻¹ := hA.inv.isHermitian
  rw [hQ, UnitaryLift.EvenFormMatrix] at hS
  simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.mul_one, zero_add, add_zero] at hS
  obtain ⟨e1, e2, -, -⟩ := fromBlocks_inj.1 hS
  have hX : (A⁻¹ * B)ᴴ = -(A⁻¹ * B) := by
    rw [conjTranspose_mul, hh, eq_neg_iff_add_eq_zero]
    have : A⁻¹ * (B * A + A * Bᴴ) * A⁻¹ = A⁻¹ * B * (A * A⁻¹) + (A⁻¹ * A) * (Bᴴ * A⁻¹) := by noncomm_ring
    rw [e1, hi, hj] at this
    simpa [add_comm] using this.symm
  refine ⟨hA, hX, ?_⟩
  rw [hQ, mkBlk, hX]
  have hD : D = A⁻¹ - A⁻¹ * B * B := by
    have : A⁻¹ * (B * B + A * D) = A⁻¹ * B * B + (A⁻¹ * A) * D := by noncomm_ring
    rw [e2, hj] at this
    simp only [Matrix.mul_one, Matrix.one_mul] at this
    exact eq_sub_of_add_eq' this.symm
  have h1 : A * (A⁻¹ * B) = B := by rw [← Matrix.mul_assoc, hi, Matrix.one_mul]
  have h2 : -(A⁻¹ * B) * A = Bᴴ := by
    rw [← hX, conjTranspose_mul, hh, Matrix.mul_assoc, hj, Matrix.mul_one]
  have h3 : A⁻¹ + Bᴴ * (A⁻¹ * B) = D := by
    have : Bᴴ = -(A⁻¹ * B) * A := h2.symm
    rw [this, hD]
    have : -(A⁻¹ * B) * A * (A⁻¹ * B) = -(A⁻¹ * B) * (A * A⁻¹) * B := by noncomm_ring
    rw [this, hi]; noncomm_ring
  rw [h1, h2, h3]

end ArithmeticGroupCohomology.PositiveDefiniteTwoByTwo
end
end
section
open Matrix Topology NumberField
open scoped ComplexOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.PositiveDefiniteTwoByTwo

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

def chartY (Q : ComplexMatrixFour) : ComplexMatrixTwo := Q.toBlocks₁₁⁻¹
def chartX (Q : ComplexMatrixFour) : ComplexMatrixTwo := Q.toBlocks₁₁⁻¹ * Q.toBlocks₁₂

def chartU (Q : MajorantSpace E) : AutomorphicRepresentationsGL.CP E → ComplexMatrixTwo × ComplexMatrixTwo := fun w => (chartY (Q.1 w), chartX (Q.1 w))

def posSet (ι : Type) : Set (ι → ComplexMatrixTwo × ComplexMatrixTwo) := {p | ∀ w, (p w).1.PosDef ∧ (p w).2ᴴ = -(p w).2}

theorem inv_inv_two {A : ComplexMatrixTwo} (hA : A.PosDef) : A⁻¹⁻¹ = A :=
  nonsing_inv_nonsing_inv A ((isUnit_iff_isUnit_det _).1 hA.isUnit)

theorem chartU_mem (Q : MajorantSpace E) : chartU Q ∈ posSet (AutomorphicRepresentationsGL.CP E) := fun w => by
  obtain ⟨hA, hX, -⟩ := blk_eq (Q.2 w).1 (Q.2 w).2
  exact ⟨hA.inv, hX⟩

theorem chartU_surj {p : AutomorphicRepresentationsGL.CP E → ComplexMatrixTwo × ComplexMatrixTwo} (hp : p ∈ posSet (AutomorphicRepresentationsGL.CP E)) : ∃ Q : MajorantSpace E, chartU Q = p := by
  refine ⟨⟨fun w => mkBlk (p w).1⁻¹ (p w).2, fun w => ⟨posDef_mkBlk (hp w).1.inv, mkBlk_sq (hp w).1.inv (hp w).2⟩⟩, ?_⟩
  funext w
  have hu : IsUnit ((p w).1⁻¹).det := (isUnit_iff_isUnit_det _).1 (hp w).1.inv.isUnit
  refine Prod.ext ?_ ?_
  · show chartY (mkBlk _ _) = _
    simp [chartY, mkBlk, inv_inv_two (hp w).1]
  · show chartX (mkBlk _ _) = _
    simp only [chartX, mkBlk, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂]
    rw [← Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.one_mul]

theorem convex_posSet (ι : Type) : Convex ℝ (posSet ι) := fun p hp q hq a b ha hb hab w => by
  refine ⟨posDef_comb (hp w).1 (hq w).1 ha hb hab, ?_⟩
  have e1 := (hp w).2
  have e2 := (hq w).2
  show (a • (p w).2 + b • (q w).2)ᴴ = -(a • (p w).2 + b • (q w).2)
  rw [conjTranspose_add, conjTranspose_smul, conjTranspose_smul, e1, e2]
  simp [add_comm]

theorem chartU_cont : Continuous (chartU : MajorantSpace E → _) := by
  refine continuous_pi fun w => ?_
  have hq : Continuous fun Q : MajorantSpace E => Q.1 w := (continuous_apply w).comp continuous_subtype_val
  have h1 : Continuous fun Q : MajorantSpace E => (Q.1 w).toBlocks₁₁ :=
    continuous_matrix fun i j => hq.matrix_elem (.inl i) (.inl j)
  have h2 : Continuous fun Q : MajorantSpace E => (Q.1 w).toBlocks₁₂ :=
    continuous_matrix fun i j => hq.matrix_elem (.inl i) (.inr j)
  have h3 := cont_inv h1 fun Q => (Q.1 w).toBlocks₁₁ |> fun _ =>
    ((isUnit_iff_isUnit_det _).1 (blk_eq (Q.2 w).1 (Q.2 w).2).1.isUnit).ne_zero
  exact h3.prodMk (h3.matrix_mul h2)

theorem chartU_emb : IsEmbedding (chartU : MajorantSpace E → _) := by
  let W := {p : AutomorphicRepresentationsGL.CP E → ComplexMatrixTwo × ComplexMatrixTwo // ∀ w, (p w).1.det ≠ 0}
  let G : W → (AutomorphicRepresentationsGL.CP E → ComplexMatrixFour) := fun p w => mkBlk (p.1 w).1⁻¹ (p.1 w).2
  let F : MajorantSpace E → W := fun Q => ⟨chartU Q, fun w => ((isUnit_iff_isUnit_det _).1 (chartU_mem Q w).1.isUnit).ne_zero⟩
  have cF : Continuous F := chartU_cont.subtype_mk _
  have cG : Continuous G := by
    refine continuous_pi fun w => ?_
    have h1 : Continuous fun p : W => (p.1 w).1 :=
      continuous_fst.comp ((continuous_apply w).comp continuous_subtype_val)
    have h2 : Continuous fun p : W => (p.1 w).2 :=
      continuous_snd.comp ((continuous_apply w).comp continuous_subtype_val)
    exact cont_mkBlk (cont_inv h1 fun p => p.2 w) h2 fun p => det_inv_ne (p.2 w)
  have hgf : G ∘ F = Subtype.val := by
    funext Q w
    obtain ⟨hA, -, e⟩ := blk_eq (Q.2 w).1 (Q.2 w).2
    show mkBlk (chartY (Q.1 w))⁻¹ (chartX (Q.1 w)) = Q.1 w
    rw [chartY, inv_inv_two hA, chartX, ← e]
  have hE : IsEmbedding (G ∘ F) := by rw [hgf]; exact IsEmbedding.subtypeVal
  exact IsEmbedding.subtypeVal.comp (IsEmbedding.of_comp cF cG hE)

theorem quad_elim (Q : ComplexMatrixFour) (y : Fin 2 → ℂ) :
    star (Sum.elim y 0 : UnitaryLift.EvenUnitaryIndex 2 → ℂ) ⬝ᵥ (Q *ᵥ Sum.elim y 0) = star y ⬝ᵥ (Q.toBlocks₁₁ *ᵥ y) := by
  simp [dotProduct, mulVec, Fintype.sum_sum_type, toBlocks₁₁]

def atPlace (w : AutomorphicRepresentationsGL.CP E) (x : Fin 2 → E) : Fin 2 → ℂ := fun i => AutomorphicRepresentationsGL.coE w (x i)

theorem archHeightUnitary_eq (Q : MajorantSpace E) (x : Fin 2 → E) :
    archHeightUnitary Q (Sum.elim x (0 : Fin 2 → E)) = ∏ w, inverseHermitianValue (atPlace w x) (chartU Q w).1 := by
  refine Finset.prod_congr rfl fun w _ => ?_
  have hv : (fun i => AutomorphicRepresentationsGL.coE w (Sum.elim x (0 : Fin 2 → E) i)) = (Sum.elim (atPlace w x) 0 : UnitaryLift.EvenUnitaryIndex 2 → ℂ) := by
    funext i
    rcases i with i | i <;> simp [atPlace]
  rw [hv, quad_elim, inverseHermitianValue]
  show _ = (_ ⬝ᵥ ((chartY (Q.1 w))⁻¹ *ᵥ _)).re
  rw [chartY, inv_inv_two (blk_eq (Q.2 w).1 (Q.2 w).2).1]

theorem image_eq (x : Fin 2 → E) (c : ℝ) : chartU '' {Q : MajorantSpace E | archHeightUnitary Q (Sum.elim x (0 : Fin 2 → E)) < c} =
    {p | p ∈ posSet (AutomorphicRepresentationsGL.CP E) ∧ ∏ w, inverseHermitianValue (atPlace w x) (p w).1 < c} := by
  ext p
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    refine ⟨chartU_mem Q, ?_⟩
    rw [← archHeightUnitary_eq]
    exact hQ
  · rintro ⟨hp, h⟩
    obtain ⟨Q, rfl⟩ := chartU_surj hp
    refine ⟨Q, ?_, rfl⟩
    show archHeightUnitary Q _ < c
    rw [archHeightUnitary_eq]
    exact h

theorem conv_img (x : Fin 2 → E) {c : ℝ} (c0 : 0 < c) :
    Convex ℝ (chartU '' {Q : MajorantSpace E | archHeightUnitary Q (Sum.elim x (0 : Fin 2 → E)) < c}) := by
  rw [image_eq]
  by_cases hx : x = 0
  · have h0 : ∀ (w : AutomorphicRepresentationsGL.CP E) (Y : ComplexMatrixTwo), inverseHermitianValue (atPlace w x) Y = 0 := fun w Y => by
      have : atPlace w x = 0 := by funext i; simp [atPlace, hx]
      simp [inverseHermitianValue, this]
    simp only [h0]
    by_cases h : ∏ _w : AutomorphicRepresentationsGL.CP E, (0 : ℝ) < c
    · convert convex_posSet (AutomorphicRepresentationsGL.CP E) using 1
      ext p
      exact and_iff_left h
    · convert convex_empty (𝕜 := ℝ) (E := AutomorphicRepresentationsGL.CP E → ComplexMatrixTwo × ComplexMatrixTwo) using 1
      ext p
      exact ⟨fun q => h q.2, False.elim⟩
  · have hw : ∀ w : AutomorphicRepresentationsGL.CP E, atPlace w x ≠ 0 := fun w h => hx (by
      funext i
      have := congrFun h i
      simpa [atPlace] using this)
    refine conv_prod (C := posSet (AutomorphicRepresentationsGL.CP E)) (fun w p => inverseHermitianValue (atPlace w x) (p w).1) (fun w p hp => qvalue_pos (hp w).1 (hw w))
      (fun w => ⟨convex_posSet _, fun p hp q hq a b ha hb hab => ?_⟩) (convex_posSet _) c0
    exact inv_inverseHermitianValue_concave (hw w) (hp w).1 (hq w).1 ha hb hab

end ArithmeticGroupCohomology.PositiveDefiniteTwoByTwo
end
end
section
open Matrix Topology Filter NumberField
open scoped ComplexOrder
noncomputable section
namespace ArithmeticGroupCohomology
namespace PositiveDefiniteTwoByTwo

theorem nonempty_complexPlace₄ (E : Type) [Field E] [NumberField E] [IsCMField E] : Nonempty (AutomorphicRepresentationsGL.CP E) :=
  ⟨⟨Classical.arbitrary _, NumberField.IsTotallyComplex.isComplex _⟩⟩

theorem small_t {ι S : Type} [Fintype ι] [Nonempty ι] (s : Finset S) (n : S → ι → ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ t : ℝ, 0 < t ∧ ∀ x ∈ s, ∏ w, (t * n x w) < c := by
  have h : ∀ x ∈ s, ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∏ w, (t * n x w) < c := fun x _ => by
    have hk : Fintype.card ι ≠ 0 := Fintype.card_ne_zero
    have ht : Tendsto (fun t : ℝ => ∏ w, (t * n x w)) (nhds 0) (nhds 0) := by
      have hcont : Continuous fun t : ℝ => ∏ w, (t * n x w) := by fun_prop
      have h0 := hcont.tendsto 0
      simpa [Finset.prod_mul_distrib, hk] using h0
    exact (ht.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hc)
  obtain ⟨t, h1, h2⟩ := (((eventually_all_finset s).2 h).and self_mem_nhdsWithin).exists
  exact ⟨t, h2, h1⟩

theorem exists_lin (V : Type) [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V] : ∃ r : ℕ, Nonempty (V ≃L[ℝ] (Fin r → ℝ)) :=
  ⟨Module.finrank ℝ V, ⟨ContinuousLinearEquiv.ofFinrankEq (by simp)⟩⟩

theorem qvalue_scalar {t : ℝ} (ht : 0 < t) (x : Fin 2 → ℂ) :
    inverseHermitianValue x (((t⁻¹ : ℝ) : ℂ) • (1 : ComplexMatrixTwo)) = t * (star x ⬝ᵥ x).re := by
  have hc : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have e : (((t⁻¹ : ℝ) : ℂ) • (1 : ComplexMatrixTwo))⁻¹ = (t : ℂ) • (1 : ComplexMatrixTwo) := by
    refine inv_eq_left_inv ?_
    rw [smul_mul_smul_comm, Matrix.mul_one, Complex.ofReal_inv, mul_inv_cancel₀ hc, one_smul]
  rw [inverseHermitianValue, e, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]

end PositiveDefiniteTwoByTwo

open PositiveDefiniteTwoByTwo

theorem horoballConvexUnitary₂ : HoroballConvexUnitary := by
  intro E _ _ _
  obtain ⟨r, ⟨ψ⟩⟩ := exists_lin (AutomorphicRepresentationsGL.CP E → ComplexMatrixTwo × ComplexMatrixTwo)
  refine ⟨r, ψ ∘ chartU, ψ.toHomeomorph.isEmbedding.comp chartU_emb, fun c hc => ⟨fun x => ?_, fun s => ?_⟩⟩
  · rw [Set.image_comp]
    exact (conv_img x hc).linear_image ψ.toLinearEquiv.toLinearMap
  · have := nonempty_complexPlace₄ E
    obtain ⟨t, ht, h⟩ := small_t s (fun x w => (star (atPlace w x) ⬝ᵥ atPlace w x).re) hc
    have hp : (fun _ : AutomorphicRepresentationsGL.CP E => ((((t⁻¹ : ℝ) : ℂ) • (1 : ComplexMatrixTwo), (0 : ComplexMatrixTwo)) : ComplexMatrixTwo × ComplexMatrixTwo)) ∈ posSet (AutomorphicRepresentationsGL.CP E) :=
      fun w => ⟨PosDef.one.smul (Complex.zero_lt_real.2 (inv_pos.2 ht)), by simp⟩
    obtain ⟨Q, hQ⟩ := chartU_surj hp
    refine ⟨Q, fun x hx => ?_⟩
    rw [archHeightUnitary_eq, hQ]
    simpa only [qvalue_scalar ht] using h x hx

theorem horoballConvexPGL₂ : HoroballConvexPGL := by
  intro E _ _ _
  obtain ⟨r, ⟨ψ⟩⟩ := exists_lin (AutomorphicRepresentationsGL.CP E → ℝ × ℂ)
  refine ⟨r, ψ ∘ chartP, ψ.toHomeomorph.isEmbedding.comp chartP_emb, fun c hc => ⟨?_, ?_⟩⟩
  · rw [Set.image_comp]
    exact (convex_chartP_image_archHeightPGL_lt hc).linear_image ψ.toLinearEquiv.toLinearMap
  · have := nonempty_complexPlace₄ E
    obtain ⟨t, ht, h⟩ := small_t (ι := AutomorphicRepresentationsGL.CP E) ({()} : Finset Unit) (fun _ _ => (1 : ℝ)) hc
    have hp : (fun _ : AutomorphicRepresentationsGL.CP E => ((t⁻¹, 0) : ℝ × ℂ)) ∈ halfSpaceProduct (AutomorphicRepresentationsGL.CP E) := fun w => inv_pos.2 ht
    obtain ⟨Q, hQ⟩ := chartP_surj hp
    refine ⟨Q, ?_⟩
    rw [archHeightPGL_eq, hQ]
    simpa using h () (Finset.mem_singleton_self _)

end ArithmeticGroupCohomology
end
end
section
open NumberField Matrix
open scoped ComplexOrder
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC eR)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace UnitaryAdelicTopology
abbrev UnitaryAdelicPoints (E : Type) [Field E] [NumberField E] [IsCMField E] : Type := UnitaryLift.EvenUnitaryGroup 2 (AdeleRingProduct E)
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
def pfU : UnitaryAdelicPoints E →* UUa E := UnitaryLift.mapH (RingHom.snd (ArchimedeanCompletionProduct E) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (fun _ => rfl)
theorem pfU_val (g : UnitaryAdelicPoints E) (i j : UnitaryLift.EvenUnitaryIndex 2) : (pfU g).1.val i j = (g.1.val i j).2 := rfl
theorem pfU_cont : Continuous (pfU (E := E)) :=
  continuous_induced_rng.2 (by exact (SymplecticTransfer.glMap_cont continuous_snd).comp continuous_subtype_val)
def pcU (w : AutomorphicRepresentationsGL.CP E) : UnitaryAdelicPoints E →* GL (UnitaryLift.EvenUnitaryIndex 2) ℂ := (GeneralLinearGroup.map (eC w)).comp (Subgroup.subtype _)
theorem pcU_val (w : AutomorphicRepresentationsGL.CP E) (g : UnitaryAdelicPoints E) (i j : UnitaryLift.EvenUnitaryIndex 2) : (pcU w g).val i j = eC w (g.1.val i j) := rfl
theorem continuous_pcU (w : AutomorphicRepresentationsGL.CP E) : Continuous (pcU (E := E) w) :=
  (SymplecticTransfer.glMap_cont (LocalHarmonicAnalysis.FlathNumberField.continuous_complexComponent w)).comp continuous_subtype_val
theorem pcU_unitary (w : AutomorphicRepresentationsGL.CP E) (g : UnitaryAdelicPoints E) :
    (pcU w g).val * UnitaryLift.EvenFormMatrix 2 ℂ * (pcU w g).valᴴ = UnitaryLift.EvenFormMatrix 2 ℂ := by
  have h : g.1.val * UnitaryLift.EvenFormMatrix 2 (AdeleRingProduct E) * g.1.valᴴ = UnitaryLift.EvenFormMatrix 2 (AdeleRingProduct E) := g.2
  show g.1.val.map (eC w) * UnitaryLift.EvenFormMatrix 2 ℂ * (g.1.val.map (eC w))ᴴ = UnitaryLift.EvenFormMatrix 2 ℂ
  rw [← conjTranspose_map _ (UnitaryLift.eC_map_star w), ← UnitaryLift.evenFormMatrix_map (n := 2) (A := AdeleRingProduct E) (eC w), ← Matrix.map_mul,
    ← Matrix.map_mul, h]
def mkM (h : AutomorphicRepresentationsGL.CP E → Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) ℂ) (g : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) :
    Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) (AdeleRingProduct E) :=
  Matrix.of fun i j => ((fun _ => (1 : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) ℝ) i j, fun w => h w i j), g i j)
theorem mat_ext {X Y : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) (AdeleRingProduct E)} (h1 : ∀ w, X.map (eR w) = Y.map (eR w))
    (h2 : ∀ w, X.map (eC w) = Y.map (eC w))
    (h3 : X.map (RingHom.snd (ArchimedeanCompletionProduct E) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) = Y.map (RingHom.snd (ArchimedeanCompletionProduct E) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))) : X = Y := by
  refine Matrix.ext fun i j => ?_
  exact LocalHarmonicAnalysis.FlathNumberField.adeleRingProduct_ext (fun w => congrFun (congrFun (h1 w) i) j) (fun w => congrFun (congrFun (h2 w) i) j)
    (congrFun (congrFun h3 i) j)
theorem mkM_unitary (h : AutomorphicRepresentationsGL.CP E → Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) ℂ) (hh : ∀ w, h w * UnitaryLift.EvenFormMatrix 2 ℂ * (h w)ᴴ = UnitaryLift.EvenFormMatrix 2 ℂ)
    (g : UUa E) : mkM h g.1.val * UnitaryLift.EvenFormMatrix 2 (AdeleRingProduct E) * (mkM h g.1.val)ᴴ = UnitaryLift.EvenFormMatrix 2 (AdeleRingProduct E) := by
  apply mat_ext
  · intro w
    have e : (mkM h g.1.val).map (eR w) = 1 := by ext i j; rfl
    rw [Matrix.map_mul, Matrix.map_mul, conjTranspose_map (eR w) (fun _ => rfl), e, UnitaryLift.evenFormMatrix_map]
    simp
  · intro w
    have e : (mkM h g.1.val).map (eC w) = h w := by ext i j; rfl
    rw [Matrix.map_mul, Matrix.map_mul, conjTranspose_map (eC w) (UnitaryLift.eC_map_star w), e, UnitaryLift.evenFormMatrix_map]
    exact hh w
  · have e : (mkM h g.1.val).map (RingHom.snd (ArchimedeanCompletionProduct E) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) = g.1.val := by ext i j; rfl
    rw [Matrix.map_mul, Matrix.map_mul, conjTranspose_map (RingHom.snd (ArchimedeanCompletionProduct E) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (fun _ => rfl), e, UnitaryLift.evenFormMatrix_map]
    exact g.2
def mkG (h : AutomorphicRepresentationsGL.CP E → GL (UnitaryLift.EvenUnitaryIndex 2) ℂ) (hh : ∀ w, (h w).val * UnitaryLift.EvenFormMatrix 2 ℂ * (h w).valᴴ = UnitaryLift.EvenFormMatrix 2 ℂ) (g : UUa E) :
    UnitaryAdelicPoints E := UnitaryLift.mkU UnitaryLift.evenFormMatrix_mul_self (mkM (fun w => (h w).val) g.1.val) (mkM_unitary _ hh g)
theorem pfU_mkG (h : AutomorphicRepresentationsGL.CP E → GL (UnitaryLift.EvenUnitaryIndex 2) ℂ) (hh : ∀ w, (h w).val * UnitaryLift.EvenFormMatrix 2 ℂ * (h w).valᴴ = UnitaryLift.EvenFormMatrix 2 ℂ)
    (g : UUa E) : pfU (mkG h hh g) = g := Subtype.ext (Units.ext (by ext i j; rfl))
theorem pcU_mkG (h : AutomorphicRepresentationsGL.CP E → GL (UnitaryLift.EvenUnitaryIndex 2) ℂ) (hh : ∀ w, (h w).val * UnitaryLift.EvenFormMatrix 2 ℂ * (h w).valᴴ = UnitaryLift.EvenFormMatrix 2 ℂ)
    (g : UUa E) (w : AutomorphicRepresentationsGL.CP E) : pcU w (mkG h hh g) = h w := Units.ext (by ext i j; rfl)
theorem empty_case : IsEmpty (AutomorphicRepresentationsGL.RP E) :=
  ⟨fun w => (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1)) w.2⟩
theorem complexPlace_nonempty : Nonempty (AutomorphicRepresentationsGL.CP E) := by
  obtain ⟨w⟩ : Nonempty (InfinitePlace E) := inferInstance
  exact ⟨⟨w, IsTotallyComplex.isComplex w⟩⟩
theorem gam_rat {γ : UnitaryAdelicPoints E} (hγ : γ ∈ UnitaryWhittaker.ΓU (UnitaryLift.EvenFormMatrix 2 (AdeleRingProduct E))) :
    ∃ γ0 : UUq E, pfU γ = unitaryRationalToAdelic E γ0 ∧ ∀ w, pcU w γ = atC w γ0.1 := by
  rw [UnitaryWhittaker.ΓU, Subgroup.mem_subgroupOf] at hγ
  obtain ⟨γ', hγ'⟩ := hγ
  have ent : ∀ i j, γ.1.val i j = φK E (γ'.val i j) := fun i j => by rw [← hγ']; rfl
  have e : γ'.val.map (φK E) = γ.1.val := by
    refine Matrix.ext fun i j => ?_
    rw [ent]; rfl
  have hst : ∀ x : E, φK E (star x) = star (φK E x) := fun x =>
    LocalHarmonicAnalysis.FlathNumberField.adeleRingProduct_ext (fun w => (empty_case.false w).elim) (fun w => CMEmbeddingDeterminant.coE_star w x) (alg_star E x)
  have key : (γ'.val * UnitaryLift.EvenFormMatrix 2 E * γ'.valᴴ).map (φK E) = (UnitaryLift.EvenFormMatrix 2 E).map (φK E) := by
    rw [Matrix.map_mul, Matrix.map_mul, conjTranspose_map (φK E) hst, UnitaryLift.evenFormMatrix_map, e]
    exact γ.2
  have : Nontrivial (AdeleRingProduct E) := ⟨⟨0, 1, fun h => zero_ne_one (α := ArchimedeanCompletionProduct E) (congrArg Prod.fst h)⟩⟩
  have hu : γ' ∈ UnitaryLift.UG (UnitaryLift.EvenFormMatrix 2 E) := Matrix.map_injective (RingHom.injective (φK E)) key
  refine ⟨⟨γ', hu⟩, Subtype.ext (Units.ext ?_), fun w => Units.ext ?_⟩
  · ext i j; rw [pfU_val, ent]; rfl
  · ext i j; rw [pcU_val, ent]; rfl
theorem col_inv {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι] (W : GL ι R) (i0 : ι)
    (h : ∀ b, b ≠ i0 → W.val b i0 = 0) :
    (W⁻¹).val i0 i0 * W.val i0 i0 = 1 ∧ ∀ b, b ≠ i0 → (W⁻¹).val b i0 = 0 := by
  have e : ∀ b, (W⁻¹).val b i0 * W.val i0 i0 = (1 : Matrix ι ι R) b i0 := by
    intro b
    have := congrFun (congrFun (Units.inv_mul W) b) i0
    rw [mul_apply, Finset.sum_eq_single i0 (fun k _ hk => by rw [h k hk, mul_zero])
      (by simp)] at this
    exact this
  have e0 := e i0
  rw [one_apply_eq] at e0
  refine ⟨e0, fun b hb => ?_⟩
  have eb := e b
  rw [one_apply_ne hb] at eb
  calc (W⁻¹).val b i0 = (W⁻¹).val b i0 * ((W⁻¹).val i0 i0 * W.val i0 i0) := by rw [e0, mul_one]
    _ = ((W⁻¹).val b i0 * W.val i0 i0) * (W⁻¹).val i0 i0 := by ring
    _ = 0 := by rw [eb, zero_mul]
theorem pcU_mul_conjTranspose_of_mem_maximalCompact {k : UnitaryAdelicPoints E} (hk : k ∈ UnitaryWhittaker.UnitaryAdelicMaximalCompact (UnitaryLift.EvenFormMatrix 2 (AdeleRingProduct E))) (w : AutomorphicRepresentationsGL.CP E) :
    (pcU w k).val * (pcU w k).valᴴ = 1 := by
  rw [UnitaryWhittaker.UnitaryAdelicMaximalCompact, Subgroup.mem_subgroupOf] at hk
  exact (LocalHarmonicAnalysis.FlathNumberField.mem_adelicMaximalCompact_iff.1 hk).1.2 w
theorem majorantAction_mul_maximalCompact {k : UnitaryAdelicPoints E} (hk : k ∈ UnitaryWhittaker.UnitaryAdelicMaximalCompact (UnitaryLift.EvenFormMatrix 2 (AdeleRingProduct E))) (w : AutomorphicRepresentationsGL.CP E) (g : GL (UnitaryLift.EvenUnitaryIndex 2) ℂ) :
    majorantAction (g * pcU w k) 1 = majorantAction g 1 := by
  have hu := pcU_mul_conjTranspose_of_mem_maximalCompact hk w
  have hi : ((pcU w k)⁻¹).val = (pcU w k).valᴴ := by
    calc ((pcU w k)⁻¹).val = ((pcU w k)⁻¹).val * ((pcU w k).val * (pcU w k).valᴴ) := by rw [hu, Matrix.mul_one]
      _ = (((pcU w k)⁻¹).val * (pcU w k).val) * (pcU w k).valᴴ := by rw [Matrix.mul_assoc]
      _ = (pcU w k).valᴴ := by rw [Units.inv_mul, Matrix.one_mul]
  rw [majorantAction_mul]
  congr 1
  rw [majorantAction, hi, conjTranspose_conjTranspose, Matrix.mul_one, hu]
theorem eC_eA_eq_exp₄ (w : AutomorphicRepresentationsGL.CP E) (τ : ℝ) : eC w (LocalHarmonicAnalysis.FlathNumberField.eA τ : AdeleRingProduct E) = ((Real.exp τ : ℝ) : ℂ) := by
  simp [LocalHarmonicAnalysis.FlathNumberField.eA, eC]
theorem pfU_diag {a : UnitaryAdelicPoints E} {t : UnitaryLift.EvenUnitaryIndex 2 → ℝ} (ha : a.1.val = diagonal fun i => LocalHarmonicAnalysis.FlathNumberField.eA (t i)) : pfU a = 1 := by
  refine Subtype.ext (Units.ext ?_)
  ext i j
  rw [pfU_val, ha]
  by_cases h : i = j
  · subst h; simp [LocalHarmonicAnalysis.FlathNumberField.eA]
  · simp [diagonal_apply_ne _ h, one_apply_ne h]
theorem pcU_diagonal {a : UnitaryAdelicPoints E} {t : UnitaryLift.EvenUnitaryIndex 2 → ℝ} (ha : a.1.val = diagonal fun i => LocalHarmonicAnalysis.FlathNumberField.eA (t i)) (w : AutomorphicRepresentationsGL.CP E) :
    (pcU w a).val = diagonal fun i => ((Real.exp (t i) : ℝ) : ℂ) := by
  ext i j
  rw [pcU_val, ha]
  by_cases h : i = j
  · subst h; simp [eC_eA_eq_exp₄]
  · simp [diagonal_apply_ne _ h]
theorem pcU_diagonal_inv {a : UnitaryAdelicPoints E} {t : UnitaryLift.EvenUnitaryIndex 2 → ℝ} (ha : a.1.val = diagonal fun i => LocalHarmonicAnalysis.FlathNumberField.eA (t i))
    (w : AutomorphicRepresentationsGL.CP E) : ((pcU w a)⁻¹).val = diagonal fun i => ((Real.exp (-t i) : ℝ) : ℂ) := by
  have e : (pcU w a).val * diagonal (fun i => ((Real.exp (-t i) : ℝ) : ℂ)) = 1 := by
    rw [pcU_diagonal ha, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i
    rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
  calc ((pcU w a)⁻¹).val = ((pcU w a)⁻¹).val * ((pcU w a).val * diagonal (fun i => ((Real.exp (-t i) : ℝ) : ℂ))) := by
        rw [e, Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
theorem majorantAction_pcU_diagonal {a : UnitaryAdelicPoints E} {t : UnitaryLift.EvenUnitaryIndex 2 → ℝ} (ha : a.1.val = diagonal fun i => LocalHarmonicAnalysis.FlathNumberField.eA (t i)) (w : AutomorphicRepresentationsGL.CP E) :
    majorantAction (pcU w a) 1 = diagonal fun i => ((Real.exp (-2 * t i) : ℝ) : ℂ) := by
  rw [majorantAction, pcU_diagonal_inv ha, diagonal_conjTranspose, Matrix.mul_one, diagonal_mul_diagonal]
  congr 1; funext i
  simp only [Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
  rw [← Complex.ofReal_mul, ← Real.exp_add]
  congr 2; ring
end UnitaryAdelicTopology
end ArithmeticGroupCohomology
end
end
section
open NumberField Matrix
open scoped ComplexOrder
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC eR)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace UnitaryAdelicTopology
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem sieg_cover (hU : UnitaryLift.Unr E) {K : Subgroup (UUa E)} (hK : IsLevelUnitary K) :
    ∃ (Ω : Set (UnitaryAdelicPoints E)) (c : ℝ) (s : Finset (UUa E)), (UnitaryWhittaker.unitaryDatumH E 2).IsΩ Ω ∧
      ∀ G : UnitaryAdelicPoints E, ∃ γ0 : UUq E, ∃ ω ∈ Ω, ∃ a : UnitaryAdelicPoints E, ∃ k ∈ UnitaryWhittaker.UnitaryAdelicMaximalCompact (UnitaryLift.EvenFormMatrix 2 (AdeleRingProduct E)), ∃ t : UnitaryLift.EvenUnitaryIndex 2 → ℝ,
        (∀ w, atC w γ0.1 * pcU w G = pcU w ω * pcU w a * pcU w k) ∧
        a.1.val = diagonal (fun i => LocalHarmonicAnalysis.FlathNumberField.eA (t i)) ∧
        (∀ i j, (UnitaryWhittaker.unitaryDatumH E 2).wt j < (UnitaryWhittaker.unitaryDatumH E 2).wt i → t j - t i ≤ c) ∧
        ∃ y ∈ s, y⁻¹ * (unitaryRationalToAdelic E γ0 * pfU G) ∈ K := by
  obtain ⟨J, hJ, hJK⟩ := hK.2
  obtain ⟨Ω, c, hΩ, hcov⟩ := UnitaryWhittaker.tSieg E (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenFormMatrix 2 (AdeleRingProduct E)) (UnitaryWhittaker.unitaryDatumH E 2) hU
  have hKc : IsCompact (UnitaryWhittaker.UnitaryAdelicMaximalCompact (UnitaryLift.EvenFormMatrix 2 (AdeleRingProduct E)) : Set (UnitaryAdelicPoints E)) :=
    (UnitaryWhittaker.iwasawaDecompositionAll_holds E (UnitaryLift.EvenUnitaryIndex 2) _ (UnitaryWhittaker.unitaryDatumH E 2) hU).1
  have hC : IsCompact ((fun p : UnitaryAdelicPoints E × UnitaryAdelicPoints E => pfU p.1 * pfU p.2) ''
      (Ω ×ˢ (UnitaryWhittaker.UnitaryAdelicMaximalCompact (UnitaryLift.EvenFormMatrix 2 (AdeleRingProduct E)) : Set (UnitaryAdelicPoints E)))) :=
    (hΩ.1.prod hKc).image ((pfU_cont.comp continuous_fst).mul (pfU_cont.comp continuous_snd))
  obtain ⟨T, -, hT⟩ := SymplecticTransfer.cover_cosets (LocallySymmetricDeRham.ReindexWeightContinuity.prod_open hJ) hC
  refine ⟨Ω, c, T, hΩ, fun G => ?_⟩
  obtain ⟨γ, hγ, t, ω, hω, a, k, hk, e, ha, hc⟩ := hcov G
  obtain ⟨γ0, h1, h2⟩ := gam_rat hγ
  have hf : pfU (γ * G) = pfU ω * pfU k := by rw [e, map_mul, map_mul, pfU_diag ha, mul_one]
  obtain ⟨y, hy, hyK⟩ := hT _ ⟨(ω, k), ⟨hω, hk⟩, hf.symm⟩
  refine ⟨γ0, ω, hω, a, k, hk, t, fun w => ?_, ha, hc, y, hy, hJK ?_⟩
  · rw [← h2 w, ← map_mul, e, map_mul, map_mul]
  · rwa [map_mul, h1] at hyK
end UnitaryAdelicTopology
end ArithmeticGroupCohomology
end
end
section
open NumberField Matrix
open scoped ComplexOrder
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC eR)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace UnitaryAdelicTopology
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
abbrev iTop : UnitaryLift.EvenUnitaryIndex 2 := Sum.inl 0
def diagonalMajorant₂ (ω : UnitaryAdelicPoints E) (t : UnitaryLift.EvenUnitaryIndex 2 → ℝ) (w : AutomorphicRepresentationsGL.CP E) : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) ℂ :=
  majorantAction (pcU w ω) (diagonal fun i => ((Real.exp (-2 * t i) : ℝ) : ℂ))
theorem continuous_diagonalMajorant₂ : Continuous fun p : UnitaryAdelicPoints E × (UnitaryLift.EvenUnitaryIndex 2 → ℝ) => fun w => diagonalMajorant₂ p.1 p.2 w := by
  refine continuous_pi fun w => ?_
  have h1 : Continuous fun p : UnitaryAdelicPoints E × (UnitaryLift.EvenUnitaryIndex 2 → ℝ) => ((pcU w p.1)⁻¹).val :=
    Units.continuous_coe_inv.comp ((continuous_pcU w).comp continuous_fst)
  have h2 : Continuous fun p : UnitaryAdelicPoints E × (UnitaryLift.EvenUnitaryIndex 2 → ℝ) =>
      (diagonal fun i => ((Real.exp (-2 * p.2 i) : ℝ) : ℂ) : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) ℂ) :=
    Continuous.matrix_diagonal (continuous_pi fun i => by fun_prop)
  exact (h1.matrix_conjTranspose.matrix_mul h2).matrix_mul h1
theorem diagonalMajorant_posDef₂ (ω : UnitaryAdelicPoints E) (t : UnitaryLift.EvenUnitaryIndex 2 → ℝ) (w : AutomorphicRepresentationsGL.CP E) : (diagonalMajorant₂ ω t w).PosDef := by
  refine CMEmbeddingDeterminant.posDef_conj ?_ _
  refine Matrix.posDef_diagonal_iff.2 fun i => ?_
  exact_mod_cast Real.exp_pos _
def coreC (Ω : Set (UnitaryAdelicPoints E)) (T : ℝ) : Set (MajorantSpace E) :=
  {y | ∃ ω ∈ Ω, ∃ t : UnitaryLift.EvenUnitaryIndex 2 → ℝ, (∀ i, |t i| ≤ T) ∧ ∀ w, y.1 w = diagonalMajorant₂ ω t w}
theorem coreC_cpt {Ω : Set (UnitaryAdelicPoints E)} (hΩ : IsCompact Ω) (T : ℝ) : IsCompact (coreC Ω T) := by
  have hB : IsCompact (Set.univ.pi fun _ : UnitaryLift.EvenUnitaryIndex 2 => Set.Icc (-T) T) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hX := (hΩ.prod hB).image (continuous_diagonalMajorant₂ (E := E))
  have hZ : IsClosed {Q : AutomorphicRepresentationsGL.CP E → Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) ℂ | ∀ w, Q w * UnitaryLift.EvenFormMatrix 2 ℂ * Q w = UnitaryLift.EvenFormMatrix 2 ℂ} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun w => isClosed_eq ?_ continuous_const
    exact ((continuous_apply w).matrix_mul continuous_const).matrix_mul (continuous_apply w)
  have hemb : Topology.IsEmbedding (fun y : MajorantSpace E => y.1) := Topology.IsEmbedding.subtypeVal
  rw [hemb.isCompact_iff]
  convert hX.inter_right hZ using 1
  ext Q
  constructor
  · rintro ⟨y, ⟨ω, hω, t, ht, e⟩, rfl⟩
    refine ⟨⟨(ω, t), ⟨hω, fun i _ => abs_le.1 (ht i)⟩, funext fun w => (e w).symm⟩, fun w => (y.2 w).2⟩
  · rintro ⟨⟨⟨ω, t⟩, ⟨hω, ht⟩, rfl⟩, hz⟩
    exact ⟨⟨_, fun w => ⟨diagonalMajorant_posDef₂ ω t w, hz w⟩⟩, ⟨ω, hω, t, fun i => abs_le.2 (ht i trivial), fun w => rfl⟩, rfl⟩
theorem wt_top (b : UnitaryLift.EvenUnitaryIndex 2) (hb : b ≠ iTop) : (UnitaryWhittaker.unitaryDatumH E 2).wt b < (UnitaryWhittaker.unitaryDatumH E 2).wt iTop := by
  show SymplecticTransfer.wtB 2 b < SymplecticTransfer.wtB 2 iTop
  rcases b with i | i
  · fin_cases i
    · exact absurd rfl hb
    · simp [SymplecticTransfer.wtB]
  · have := i.2
    simp only [SymplecticTransfer.wtB, Sum.elim_inl, Sum.elim_inr]
    simp
    omega
theorem col_omega {ω : UnitaryAdelicPoints E} (hω : UnitaryWhittaker.Up (UnitaryWhittaker.unitaryDatumH E 2).wt ω) (w : AutomorphicRepresentationsGL.CP E) :
    ∀ b, b ≠ iTop → ((pcU w ω)⁻¹).val b iTop = 0 := by
  refine (col_inv (pcU w ω) iTop fun b hb => ?_).2
  rw [pcU_val, show ω.1.val b iTop = 0 from hω b iTop (wt_top b hb), map_zero]
theorem diagonalMajorant_top {ω : UnitaryAdelicPoints E} (hω : UnitaryWhittaker.Up (UnitaryWhittaker.unitaryDatumH E 2).wt ω) (t : UnitaryLift.EvenUnitaryIndex 2 → ℝ) (w : AutomorphicRepresentationsGL.CP E) :
    diagonalMajorant₂ ω t w iTop iTop = ((‖((pcU w ω)⁻¹).val iTop iTop‖ ^ 2 * Real.exp (-2 * t iTop) : ℝ) : ℂ) := by
  have hc := col_omega hω w
  rw [diagonalMajorant₂, majorantAction, mul_apply, Finset.sum_eq_single iTop (fun b _ hb => by rw [hc b hb, mul_zero]) (by simp),
    mul_diagonal, conjTranspose_apply]
  rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj']
  simp only [Complex.star_def]
  ring
theorem t_neg {a : UnitaryAdelicPoints E} {t : UnitaryLift.EvenUnitaryIndex 2 → ℝ} (ha : a.1.val = diagonal fun i => LocalHarmonicAnalysis.FlathNumberField.eA (t i)) (i : Fin 2) :
    t (Sum.inr i) = -t (Sum.inl i) := by
  obtain ⟨w⟩ := complexPlace_nonempty (E := E)
  have h := congrFun (congrFun (pcU_unitary w a) (Sum.inl i)) (Sum.inr i)
  rw [pcU_diagonal ha, diagonal_conjTranspose, mul_diagonal, diagonal_mul] at h
  simp only [UnitaryLift.EvenFormMatrix, fromBlocks_apply₁₂, one_apply_eq, mul_one, Pi.star_apply, Complex.star_def,
    Complex.conj_ofReal] at h
  have h' : Real.exp (t (Sum.inl i) + t (Sum.inr i)) = 1 := by
    rw [Real.exp_add]
    exact_mod_cast h
  have := Real.exp_eq_one_iff _ |>.1 h'
  linarith
theorem t_box {t : UnitaryLift.EvenUnitaryIndex 2 → ℝ} {c T0 : ℝ} (h0 : t iTop ≤ T0) (hn : ∀ i : Fin 2, t (Sum.inr i) = -t (Sum.inl i))
    (hc : ∀ i j, (UnitaryWhittaker.unitaryDatumH E 2).wt j < (UnitaryWhittaker.unitaryDatumH E 2).wt i → t j - t i ≤ c) (i : UnitaryLift.EvenUnitaryIndex 2) :
    |t i| ≤ |T0| + 2 * |c| := by
  have a1 : t (Sum.inl 1) - t iTop ≤ c := hc _ _ (wt_top _ (by simp [iTop]))
  have a2 : t (Sum.inr 1) - t (Sum.inl 1) ≤ c := hc _ _ (by
    show SymplecticTransfer.wtB 2 (Sum.inr 1) < SymplecticTransfer.wtB 2 (Sum.inl 1)
    simp [SymplecticTransfer.wtB])
  rw [hn 1] at a2
  have b1 := le_abs_self T0
  have b2 := neg_abs_le T0
  have b3 := le_abs_self c
  have b4 := neg_abs_le c
  have b5 := abs_nonneg T0
  have b6 := abs_nonneg c
  have key : ∀ j : Fin 2, |t (Sum.inl j)| ≤ |T0| + 2 * |c| := by
    intro j
    fin_cases j
    · exact abs_le.2 ⟨by simp only [Fin.zero_eta]; linarith, by simp only [Fin.zero_eta]; linarith⟩
    · exact abs_le.2 ⟨by simp only [Fin.mk_one]; linarith, by simp only [Fin.mk_one]; linarith⟩
  rcases i with j | j
  · exact key j
  · rw [hn j, abs_neg]; exact key j
theorem t_bound {ε P F B Hf t : ℝ} {n : ℕ} (hε : 0 < ε) (hn : 0 < n) (hP0 : 0 ≤ P) (hPB : P ≤ B)
    (hF0 : 0 ≤ F) (hFH : F ≤ Hf) (h : ε ≤ P * Real.exp (-2 * t) ^ n * F) : t ≤ |B * Hf / ε| := by
  by_contra hc
  push Not at hc
  have ht : 0 < t := lt_of_le_of_lt (abs_nonneg _) hc
  have e1 : Real.exp (-2 * t) ^ n ≤ Real.exp (-2 * t) :=
    pow_le_of_le_one (Real.exp_pos _).le (Real.exp_le_one_iff.2 (by linarith)) hn.ne'
  have e2 : Real.exp (-2 * t) ≤ 1 / t := by
    have : t ≤ Real.exp (2 * t) := by
      have := Real.add_one_le_exp (2 * t)
      linarith
    rw [show -2 * t = -(2 * t) by ring, Real.exp_neg, one_div]
    exact inv_anti₀ ht this
  have hB0 : 0 ≤ B := hP0.trans hPB
  have hH0 : 0 ≤ Hf := hF0.trans hFH
  have e3 : P * Real.exp (-2 * t) ^ n * F ≤ B * (1 / t) * Hf :=
    mul_le_mul (mul_le_mul hPB (e1.trans e2) (pow_nonneg (Real.exp_pos _).le _) hB0) hFH hF0
      (mul_nonneg hB0 (by positivity))
  have e4 : ε * t ≤ B * Hf := by
    have := h.trans e3
    calc ε * t ≤ B * (1 / t) * Hf * t := mul_le_mul_of_nonneg_right this ht.le
      _ = B * Hf := by field_simp
  have e5 : t ≤ B * Hf / ε := by
    rw [le_div_iff₀ hε]
    linarith
  exact absurd (e5.trans (le_abs_self _)) (not_le.2 hc)
end UnitaryAdelicTopology
end ArithmeticGroupCohomology
end
end
section
open NumberField Matrix
open scoped ComplexOrder
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC eR)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace UnitaryAdelicTopology
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable (E) in
def eTop : UnitaryLift.EvenUnitaryIndex 2 → E := Pi.single iTop 1
def colInv (γ0 : UUq E) : UnitaryLift.EvenUnitaryIndex 2 → E := fun i => UnitaryLift.mat γ0⁻¹ i iTop
theorem eTop_ne : eTop E ≠ 0 := by
  intro h
  have := congrFun h iTop
  simp [eTop] at this
theorem quad_top (N Q : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) ℂ) (i0 : UnitaryLift.EvenUnitaryIndex 2) :
    (Nᴴ * Q * N) i0 i0 = star (fun k => N k i0) ⬝ᵥ (Q *ᵥ fun k => N k i0) := by
  simp only [mul_apply, dotProduct, mulVec, Pi.star_apply, conjTranspose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
theorem archHeightUnitary_top (Q : MajorantSpace E) : archHeightUnitary Q (eTop E) = ∏ w, (Q.1 w iTop iTop).re := by
  refine Finset.prod_congr rfl fun w _ => ?_
  have e : (fun i => AutomorphicRepresentationsGL.coE w (eTop E i)) = fun k => (1 : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) ℂ) k iTop := by
    funext k
    by_cases h : k = iTop
    · subst h; simp [eTop]
    · simp [eTop, one_apply_ne h, Pi.single_eq_of_ne h]
  rw [e, ← quad_top]
  simp
theorem archHeightUnitary_inv (γ0 : UUq E) (Q : MajorantSpace E) : archHeightUnitary Q (colInv γ0) = archHeightUnitary (γ0 • Q) (eTop E) := by
  rw [archHeightUnitary_top, archHeightUnitary]
  refine Finset.prod_congr rfl fun w _ => ?_
  have e : (fun i => AutomorphicRepresentationsGL.coE w (colInv γ0 i)) = fun k => ((atC w γ0.1)⁻¹).val k iTop := by
    funext k
    have : (atC w γ0.1)⁻¹ = atC w (γ0⁻¹).1 := (map_inv (atCHom w) γ0.1).symm
    rw [this]
    rfl
  rw [majorantSpace_smul_val, majorantAction, quad_top, e]
theorem finiteLatticeHeight_inv (γ0 : UUq E) (g : UUa E) : finiteLatticeHeight g.1 (colInv γ0) = finiteLatticeHeight (unitaryRationalToAdelic E γ0 * g).1 (eTop E) := by
  have e1 : (fun j => algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (eTop E j)) = Pi.single iTop 1 := by
    funext k
    by_cases h : k = iTop
    · subst h; simp [eTop]
    · simp [eTop, Pi.single_eq_of_ne h]
  have e2 : ((unitaryRationalToAdelic E γ0).1⁻¹).val *ᵥ (Pi.single iTop 1 : UnitaryLift.EvenUnitaryIndex 2 → AutomorphicRepresentationsGL.FiniteAdeles₄ E) =
      fun i => algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (colInv γ0 i) := by
    rw [mulVec_single_one]
    funext i
    have : (unitaryRationalToAdelic E γ0).1⁻¹ = (unitaryRationalToAdelic E γ0⁻¹).1 := by rw [map_inv]; rfl
    rw [this]
    rfl
  have key : (((unitaryRationalToAdelic E γ0 * g).1)⁻¹).val *ᵥ (fun j => algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (eTop E j)) =
      (g.1⁻¹).val *ᵥ fun j => algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (colInv γ0 j) := by
    rw [e1, Subgroup.coe_mul, _root_.mul_inv_rev, Units.val_mul, ← mulVec_mulVec, e2]
  simp only [finiteLatticeHeight]
  rw [key]
theorem line_of (γ0 : UUq E) : ∃ (ℓ : IsotropicLine E) (c : E), c ≠ 0 ∧ isotropicLineVector ℓ = c • colInv γ0 := by
  obtain ⟨p, hp⟩ := QuotientGroup.mk_out_eq_mul (klingen E) γ0⁻¹
  refine ⟨QuotientGroup.mk γ0⁻¹, UnitaryLift.mat p.1 iTop iTop, fun h0 => ?_, ?_⟩
  · have := (col_inv p.1.1 iTop (fun b hb => (p.2 b hb).1)).1
    rw [show p.1.1.val iTop iTop = 0 from h0, mul_zero] at this
    exact zero_ne_one this
  · funext i
    show UnitaryLift.mat (Quotient.out (QuotientGroup.mk γ0⁻¹ : UUq E ⧸ klingen E)) i iTop = _
    have e : Quotient.out (QuotientGroup.mk γ0⁻¹ : UUq E ⧸ klingen E) = γ0⁻¹ * p.1 := hp
    rw [e]
    show (UnitaryLift.mat γ0⁻¹ * UnitaryLift.mat p.1) i iTop = _
    rw [mul_apply, Finset.sum_eq_single iTop (fun b _ hb => by rw [show UnitaryLift.mat p.1 b iTop = 0 from (p.2 b hb).1, mul_zero])
      (by simp)]
    simp only [colInv, Pi.smul_apply, smul_eq_mul]
    ring
end UnitaryAdelicTopology
end ArithmeticGroupCohomology
end
end
section
open NumberField Matrix
open scoped ComplexOrder
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC eR)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
open UnitaryAdelicTopology
theorem reductionClassesUnitary₂ : ReductionClassesUnitary := by
  intro E _ _ _ K hU hK
  obtain ⟨Ω, c, s, -, H⟩ := sieg_cover hU hK
  refine ⟨s, fun g => ?_⟩
  obtain ⟨γ0, ω, -, a, k, -, t, -, -, -, y, hy, hyK⟩ :=
    H (mkG (fun _ => 1) (fun _ => by simp) g)
  rw [pfU_mkG] at hyK
  exact ⟨γ0, y, hy, hyK⟩
theorem reductionCoreUnitary₂ (h : HtU) : ReductionCoreUnitary := by
  intro E _ _ _ K hU hK ε hε
  obtain ⟨h1, h2, h3, -, -, -⟩ := h E
  obtain ⟨Ω, c, s, hΩ, H⟩ := sieg_cover hU hK
  have hcont : Continuous fun ω : UnitaryAdelicPoints E => ∏ w, ‖((pcU w ω)⁻¹).val iTop iTop‖ ^ 2 :=
    continuous_finsetProd _ fun w _ =>
      (((Units.continuous_coe_inv.comp (continuous_pcU w)).matrix_elem iTop iTop).norm).pow 2
  obtain ⟨B, hB⟩ := hΩ.1.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨coreC Ω (|(|B * (∑ y ∈ s, finiteLatticeHeight y.1 (eTop E)) / ε|)| + 2 * |c|), coreC_cpt hΩ.1 _, s, fun g x hx => ?_⟩
  have hm := fun w => majorantAction_transitive (x.2 w).1 (x.2 w).2
  choose hh hu hmj using hm
  obtain ⟨γ0, ω, hω, a, k, hk, t, e, ha, hc, y, hy, hyK⟩ := H (mkG hh hu g)
  rw [pfU_mkG] at hyK
  simp only [pcU_mkG] at e
  have hact : ∀ w, (γ0 • x).1 w = diagonalMajorant₂ ω t w := fun w => by
    rw [majorantSpace_smul_val, ← hmj w, ← majorantAction_mul, e w, majorantAction_mul_maximalCompact hk, majorantAction_mul, majorantAction_pcU_diagonal ha]
    rfl
  obtain ⟨ℓ, c0, hc0, hv⟩ := line_of γ0
  have hk' : finiteLatticeHeight (unitaryRationalToAdelic E γ0 * g).1 (eTop E) = finiteLatticeHeight y.1 (eTop E) := by
    have := h3 y (y⁻¹ * (unitaryRationalToAdelic E γ0 * g)) (eTop E) (hK.1 hyK)
    rwa [mul_inv_cancel_left] at this
  have hht : htU ℓ g x = archHeightUnitary (γ0 • x) (eTop E) * finiteLatticeHeight y.1 (eTop E) := by
    rw [htU, hv, h2 x g _ c0 hc0, archHeightUnitary_inv, finiteLatticeHeight_inv, hk']
  have hA : archHeightUnitary (γ0 • x) (eTop E) = (∏ w, ‖((pcU w ω)⁻¹).val iTop iTop‖ ^ 2) *
      Real.exp (-2 * t iTop) ^ Fintype.card (AutomorphicRepresentationsGL.CP E) := by
    rw [archHeightUnitary_top]
    calc ∏ w, ((γ0 • x).1 w iTop iTop).re
        = ∏ w, (‖((pcU w ω)⁻¹).val iTop iTop‖ ^ 2 * Real.exp (-2 * t iTop)) :=
          Finset.prod_congr rfl fun w _ => by rw [hact, diagonalMajorant_top (hΩ.2 ω hω), Complex.ofReal_re]
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  have hF0 : 0 ≤ finiteLatticeHeight y.1 (eTop E) := (h1 x y (eTop E) eTop_ne).2.le
  have hFH : finiteLatticeHeight y.1 (eTop E) ≤ ∑ y ∈ s, finiteLatticeHeight y.1 (eTop E) :=
    Finset.single_le_sum (f := fun y : UUa E => finiteLatticeHeight y.1 (eTop E))
      (fun z _ => (h1 x z (eTop E) eTop_ne).2.le) hy
  have hP0 : 0 ≤ ∏ w, ‖((pcU w ω)⁻¹).val iTop iTop‖ ^ 2 := Finset.prod_nonneg fun w _ => by positivity
  have hPB : ∏ w, ‖((pcU w ω)⁻¹).val iTop iTop‖ ^ 2 ≤ B := (Real.le_norm_self _).trans (hB ω hω)
  have hT := t_bound hε (Fintype.card_pos_iff.2 complexPlace_nonempty) hP0 hPB hF0 hFH (by
    rw [← hA, ← hht]; exact hx ℓ)
  exact ⟨γ0, ⟨ω, hω, t, t_box hT (t_neg ha) hc, hact⟩, y, hy, hyK⟩
end ArithmeticGroupCohomology
end
end
section
open Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace PowerSubgroupHom
variable {n : Type} [Fintype n] [DecidableEq n]
def powSub (G : Type) [Group G] (m : ℕ) : Subgroup G := Subgroup.closure {x | ∃ y : G, x = y ^ m}
theorem pow_mem_powSub {G : Type} [Group G] (m : ℕ) (y : G) : y ^ m ∈ powSub G m :=
  Subgroup.subset_closure ⟨y, rfl⟩
theorem map_powSub_le {G H : Type} [Group G] [Group H] (m : ℕ) (f : G →* H) :
    (powSub G m).map f ≤ powSub H m := by
  rw [powSub, MonoidHom.map_closure]
  refine Subgroup.closure_mono ?_
  rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
  exact ⟨f y, map_pow f y m⟩
theorem map_mem_powSub {G H : Type} [Group G] [Group H] {m : ℕ} (f : G →* H) {g : G} (hg : g ∈ powSub G m) :
    f g ∈ powSub H m := map_powSub_le m f ⟨g, hg, rfl⟩
def tvU (i j : n) (h : i ≠ j) (c : ℂ) : GL n ℂ :=
  ⟨transvection i j c, transvection i j (-c), by rw [transvection_mul_transvection_same _ _ h]; simp,
    by rw [transvection_mul_transvection_same _ _ h]; simp⟩
theorem tvU_pow (i j : n) (h : i ≠ j) (c : ℂ) (k : ℕ) : tvU i j h c ^ k = tvU i j h (k * c) := by
  induction k with
  | zero => exact Units.ext (by simp [tvU])
  | succ k ih =>
    rw [pow_succ, ih]
    exact Units.ext (by simp [tvU, transvection_mul_transvection_same _ _ h]; ring_nf)
theorem tvU_mem_powSub {m : ℕ} (hm : 0 < m) (i j : n) (h : i ≠ j) (c : ℂ) : tvU i j h c ∈ powSub (GL n ℂ) m := by
  have : tvU i j h c = tvU i j h ((m : ℂ)⁻¹ * c) ^ m := by
    rw [tvU_pow, ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hm.ne'), one_mul]
  rw [this]; exact pow_mem_powSub m _
theorem list_mem {m : ℕ} (hm : 0 < m) (L : List (TransvectionStruct n ℂ)) :
    ∃ u ∈ powSub (GL n ℂ) m, u.val = (L.map TransvectionStruct.toMatrix).prod := by
  induction L with
  | nil => exact ⟨1, Subgroup.one_mem _, by simp⟩
  | cons t L ih =>
    obtain ⟨u, hu, e⟩ := ih
    refine ⟨tvU t.i t.j t.hij t.c * u, Subgroup.mul_mem _ (tvU_mem_powSub hm _ _ _ _) hu, ?_⟩
    simp [e, tvU, TransvectionStruct.toMatrix]
def dgU (r : n → ℂ) (h : ∀ i, r i ≠ 0) : GL n ℂ :=
  ⟨diagonal r, diagonal r⁻¹, by rw [diagonal_mul_diagonal]; ext i j; simp [diagonal_apply, one_apply, h i],
    by rw [diagonal_mul_diagonal]; ext i j; simp [diagonal_apply, one_apply, h i]⟩
theorem diag_mem {m : ℕ} (hm : 0 < m) (D : n → ℂ) (hD : ∀ i, D i ≠ 0) :
    ∃ u ∈ powSub (GL n ℂ) m, u.val = diagonal D := by
  choose r hr using fun i => IsAlgClosed.exists_pow_nat_eq (D i) hm
  have h0 : ∀ i, r i ≠ 0 := fun i h => hD i (by rw [← hr i, h, zero_pow hm.ne'])
  refine ⟨dgU r h0 ^ m, pow_mem_powSub m _, ?_⟩
  rw [Units.val_pow_eq_pow_val]
  show diagonal r ^ m = _
  rw [diagonal_pow]
  congr 1; funext i; exact hr i
theorem gl_mem {m : ℕ} (hm : 0 < m) (g : GL n ℂ) : g ∈ powSub (GL n ℂ) m := by
  obtain ⟨L, L', D, e⟩ := Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec g.val
  have hD : ∀ i, D i ≠ 0 := by
    intro i hi
    have hdet : g.val.det = _ := congrArg Matrix.det e
    rw [det_mul, det_mul, det_diagonal, Finset.prod_eq_zero (Finset.mem_univ i) hi, mul_zero, zero_mul] at hdet
    exact ((Matrix.isUnit_iff_isUnit_det _).1 (Units.isUnit g)).ne_zero hdet
  obtain ⟨u, hu, eu⟩ := list_mem hm L
  obtain ⟨u', hu', eu'⟩ := list_mem hm L'
  obtain ⟨d, hd, ed⟩ := diag_mem hm D hD
  have : g = u * d * u' := Units.ext (by rw [Units.val_mul, Units.val_mul, eu, ed, eu', ← e])
  rw [this]
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hu hd) hu'
end PowerSubgroupHom
end ArithmeticGroupCohomology
end
end
section
open Matrix UnitaryLift
open scoped ComplexOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace PowerSubgroupHom
theorem conj_mem {G : Type} [Group G] {m : ℕ} (g : G) {x : G} (hx : x ∈ powSub G m) :
    g * x * g⁻¹ ∈ powSub G m := by
  have := map_mem_powSub (MulAut.conj g).toMonoidHom hx
  simpa using this
theorem nH_pow_eq_nH_nsmul₂ (b : Skew 2 ℂ) (k : ℕ) : nH b ^ k = nH (k • b) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, ← nH_add, succ_nsmul]
theorem nH_mem_powSub₂ {m : ℕ} (hm : 0 < m) (b : Skew 2 ℂ) : nH b ∈ powSub (EvenUnitaryGroup 2 ℂ) m := by
  let c : Skew 2 ℂ := ⟨((m : ℂ)⁻¹) • b.1, by
    rw [skewAdjoint.mem_iff, star_eq_conjTranspose, conjTranspose_smul, skew_star]
    simp⟩
  have : b = m • c := Subtype.ext (by
    show b.1 = m • (((m : ℂ)⁻¹) • b.1)
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hm.ne'), one_smul])
  rw [this, ← nH_pow_eq_nH_nsmul₂]
  exact pow_mem_powSub m _
def skewScalarMatrix (z : ℂ) (hz : star z = -z) : Skew 2 ℂ :=
  ⟨z • 1, by rw [skewAdjoint.mem_iff, star_eq_conjTranspose, conjTranspose_smul, conjTranspose_one, hz, neg_smul]⟩
theorem star_complex_I : star Complex.I = -Complex.I := by simp
def negImagUnitScalar : GL (Fin 2) ℂ := ⟨(-Complex.I) • 1, Complex.I • 1, by simp [smul_smul], by simp [smul_smul]⟩
theorem negImagUnitScalar_val : negImagUnitScalar.val = (-Complex.I) • 1 := rfl
theorem negImagUnitScalar_inv_val : (negImagUnitScalar⁻¹).val = Complex.I • 1 := rfl
theorem wH_eq_nH_mul_conj_mul_nH_mul_mH : wH 2 ℂ = nH (skewScalarMatrix _ star_complex_I) * (wH 2 ℂ * nH (skewScalarMatrix _ star_complex_I) * wH 2 ℂ) * nH (skewScalarMatrix _ star_complex_I) * mH negImagUnitScalar := by
  apply unitaryGroup_ext_mat
  simp only [mat_mul, mat_blockSwap, mat_siegelUnipotent₃, mat_siegelLevi₂, fromBlocks_multiply, skewScalarMatrix, negImagUnitScalar_val, negImagUnitScalar_inv_val]
  simp [smul_smul]
theorem wH_mem_powSub₂ {m : ℕ} (hm : 0 < m) : wH 2 ℂ ∈ powSub (EvenUnitaryGroup 2 ℂ) m := by
  rw [wH_eq_nH_mul_conj_mul_nH_mul_mH]
  have hc : wH 2 ℂ * nH (skewScalarMatrix _ star_complex_I) * wH 2 ℂ ∈ powSub (EvenUnitaryGroup 2 ℂ) m := by
    have := conj_mem (wH 2 ℂ) (nH_mem_powSub₂ hm (skewScalarMatrix _ star_complex_I))
    rwa [blockSwap_inv] at this
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ (nH_mem_powSub₂ hm _) hc) (nH_mem_powSub₂ hm _))
    (map_mem_powSub mH (gl_mem hm negImagUnitScalar))
theorem exists_skew_det (C D : Matrix (Fin 2) (Fin 2) ℂ) (h : (C + D).det ≠ 0) :
    ∃ z : ℂ, ∃ hz : star z = -z, (C + D * (skewScalarMatrix z hz).1).det ≠ 0 := by
  by_contra hc
  push Not at hc
  set a := C.det with ha
  set δ := D.det with hδ'
  set μ := C 0 0 * D 1 1 + D 0 0 * C 1 1 - C 0 1 * D 1 0 - D 0 1 * C 1 0 with hμ'
  have key : ∀ z : ℂ, (C + D * (z • (1 : Matrix (Fin 2) (Fin 2) ℂ))).det = a + μ * z + δ * z ^ 2 := by
    intro z
    simp only [ha, hδ', hμ', det_fin_two, Matrix.mul_smul, Matrix.mul_one, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]
    ring
  have sk : ∀ t : ℝ, star ((t : ℂ) * Complex.I) = -((t : ℂ) * Complex.I) := fun t => by simp
  have hJ : Complex.I ^ 2 = -1 := Complex.I_sq
  have h1 := hc ((1 : ℝ) * Complex.I) (sk 1)
  have h2 := hc ((2 : ℝ) * Complex.I) (sk 2)
  have h3 := hc ((3 : ℝ) * Complex.I) (sk 3)
  simp only [skewScalarMatrix, key] at h1 h2 h3
  push_cast at h1 h2 h3
  generalize Complex.I = J at *
  have hδ : δ = 0 := by linear_combination (-1 / 2) * (h1 - 2 * h2 + h3) + δ * hJ
  have hμ : μ = 0 := by linear_combination (-J) * (h2 - h1 - 3 * J ^ 2 * hδ) + μ * hJ
  have ha0 : a = 0 := by linear_combination h1 - J * hμ - J ^ 2 * hδ
  apply h
  have := key 1
  rw [one_smul, Matrix.mul_one] at this
  rw [this, ha0, hμ, hδ]; ring
theorem det_add_ne (g : EvenUnitaryGroup 2 ℂ) : ((mat g).toBlocks₂₁ + (mat g).toBlocks₂₂).det ≠ 0 := by
  have h1 := mat_form g
  rw [← fromBlocks_toBlocks (mat g)] at h1
  simp only [EvenFormMatrix, fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_inj] at h1
  obtain ⟨-, -, h3, h4⟩ := h1
  generalize (mat g).toBlocks₁₁ = A at *
  generalize (mat g).toBlocks₁₂ = B at *
  generalize (mat g).toBlocks₂₁ = C at *
  generalize (mat g).toBlocks₂₂ = D at *
  simp only [Matrix.mul_zero, Matrix.mul_one, add_zero, zero_add] at h3 h4
  intro hdet
  obtain ⟨v, hv, e⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hdet
  rw [vecMul_add] at e
  have euw : v ᵥ* C = -(v ᵥ* D) := eq_neg_of_add_eq_zero_left e
  have f1 : (v ᵥ* D) ⬝ᵥ star (v ᵥ* C) + (v ᵥ* C) ⬝ᵥ star (v ᵥ* D) = 0 := by
    have f0 : (v ᵥ* (D * Cᴴ + C * Dᴴ)) ⬝ᵥ star v = 0 := by rw [h4]; simp
    rw [vecMul_add, ← vecMul_vecMul, ← vecMul_vecMul, add_dotProduct, ← dotProduct_mulVec (v ᵥ* D) Cᴴ,
      ← dotProduct_mulVec (v ᵥ* C) Dᴴ, ← star_vecMul, ← star_vecMul] at f0
    exact f0
  rw [euw] at f1
  simp only [star_neg, dotProduct_neg, neg_dotProduct] at f1
  have f2 : (v ᵥ* D) ⬝ᵥ star (v ᵥ* D) = 0 := by linear_combination (-1 / 2) * f1
  have hw : v ᵥ* D = 0 := dotProduct_self_star_eq_zero.1 f2
  have hu : v ᵥ* C = 0 := by rw [euw, hw, neg_zero]
  have f3 : v ᵥ* (D * Aᴴ + C * Bᴴ) = v := by rw [h3, vecMul_one]
  rw [vecMul_add, ← vecMul_vecMul, ← vecMul_vecMul, hw, hu, zero_vecMul, zero_vecMul, add_zero] at f3
  exact hv f3.symm
theorem hg_mem {m : ℕ} (hm : 0 < m) (g : EvenUnitaryGroup 2 ℂ) : g ∈ powSub (EvenUnitaryGroup 2 ℂ) m := by
  obtain ⟨z, hz, hd⟩ := exists_skew_det _ _ (det_add_ne g)
  have hnm : wH 2 ℂ * nH (skewScalarMatrix z hz) * wH 2 ℂ ∈ powSub (EvenUnitaryGroup 2 ℂ) m := by
    have := conj_mem (wH 2 ℂ) (nH_mem_powSub₂ hm (skewScalarMatrix z hz))
    rwa [blockSwap_inv] at this
  have hblk : (mat (g * (wH 2 ℂ * nH (skewScalarMatrix z hz) * wH 2 ℂ))).toBlocks₂₁ =
      (mat g).toBlocks₂₁ + (mat g).toBlocks₂₂ * (skewScalarMatrix z hz).1 := by
    rw [mat_mul, mat_blockSwap_conj_siegelUnipotent]
    conv_lhs => rw [← fromBlocks_toBlocks (mat g)]
    rw [fromBlocks_multiply, toBlocks_fromBlocks₂₁]
    simp
  have hu : IsUnit (mat (g * (wH 2 ℂ * nH (skewScalarMatrix z hz) * wH 2 ℂ))).toBlocks₂₁ := by
    rw [hblk, Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.2 hd
  obtain ⟨a, b, β, -, e⟩ := exists_bigcell hu
  have h1 : g * (wH 2 ℂ * nH (skewScalarMatrix z hz) * wH 2 ℂ) ∈ powSub (EvenUnitaryGroup 2 ℂ) m := by
    rw [e]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ (map_mem_powSub mH (gl_mem hm a)) (nH_mem_powSub₂ hm b))
      (wH_mem_powSub₂ hm)) (nH_mem_powSub₂ hm β)
  have h2 := Subgroup.mul_mem _ h1 (Subgroup.inv_mem _ hnm)
  rwa [mul_inv_cancel_right] at h2
end PowerSubgroupHom
end ArithmeticGroupCohomology
end
end
section
open NumberField Matrix UnitaryLift
open scoped ComplexOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace PowerSubgroupHom
open CMEmbeddingDeterminant
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem pi_mem {ι G : Type} [Finite ι] [Group G] {m : ℕ} (hG : ∀ g : G, g ∈ powSub G m) (x : ι → G) :
    x ∈ powSub (ι → G) m := by
  classical
  exact Subgroup.pi_mem_of_mulSingle_mem x fun i => map_mem_powSub (MonoidHom.mulSingle (fun _ => G) i) (hG (x i))
theorem list_of_mem {H : Type} [Group H] {m : ℕ} {x : H} (hx : x ∈ powSub H m) :
    ∃ l : List H, (∀ h ∈ l, ∃ h', h = h' ^ m) ∧ l.prod = x := by
  induction hx using Subgroup.closure_induction with
  | mem x hx => exact ⟨[x], by simpa using hx, by simp⟩
  | one => exact ⟨[], by simp, by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨l, hl, rfl⟩ := hx
    obtain ⟨l', hl', rfl⟩ := hy
    refine ⟨l ++ l', fun h hh => ?_, by simp⟩
    rcases List.mem_append.1 hh with h1 | h1
    · exact hl h h1
    · exact hl' h h1
  | inv x _ hx =>
    obtain ⟨l, hl, rfl⟩ := hx
    refine ⟨(l.map (·⁻¹)).reverse, fun h hh => ?_, (List.prod_inv_reverse l).symm⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hh)
    obtain ⟨y', rfl⟩ := hl y hy
    exact ⟨y'⁻¹, by simp⟩
theorem majorantAction_preserves_majorant (g : GL (EvenUnitaryIndex 2) ℂ) (hg : g.val * EvenFormMatrix 2 ℂ * g.valᴴ = EvenFormMatrix 2 ℂ) {Q : Matrix (EvenUnitaryIndex 2) (EvenUnitaryIndex 2) ℂ}
    (hQ : Q.PosDef ∧ Q * EvenFormMatrix 2 ℂ * Q = EvenFormMatrix 2 ℂ) :
    (majorantAction g Q).PosDef ∧ majorantAction g Q * EvenFormMatrix 2 ℂ * majorantAction g Q = EvenFormMatrix 2 ℂ := by
  obtain ⟨hp, hq⟩ := hQ
  obtain ⟨h1, h2⟩ := inv_unitary evenFormMatrix_mul_self g hg
  refine ⟨posDef_conj hp g, ?_⟩
  show ((g⁻¹).valᴴ * Q * (g⁻¹).val) * EvenFormMatrix 2 ℂ * ((g⁻¹).valᴴ * Q * (g⁻¹).val) = EvenFormMatrix 2 ℂ
  calc _ = (g⁻¹).valᴴ * Q * ((g⁻¹).val * EvenFormMatrix 2 ℂ * (g⁻¹).valᴴ) * Q * (g⁻¹).val := by
        simp only [Matrix.mul_assoc]
    _ = (g⁻¹).valᴴ * (Q * EvenFormMatrix 2 ℂ * Q) * (g⁻¹).val := by
        rw [h1]; simp only [Matrix.mul_assoc]
    _ = EvenFormMatrix 2 ℂ := by rw [hq, h2]
theorem normalizedHermitianFormAction_posDef_det_one (g : GL (Fin 2) ℂ) {Q : Matrix (Fin 2) (Fin 2) ℂ} (hQ : Q.PosDef ∧ Q.det = 1) :
    (normalizedHermitianFormAction g Q).PosDef ∧ (normalizedHermitianFormAction g Q).det = 1 := by
  obtain ⟨hp, hd⟩ := hQ
  refine ⟨(posDef_conj hp g).smul (Complex.zero_lt_real.2 (norm_det_pos g)), ?_⟩
  show (((‖g.val.det‖ : ℝ) : ℂ) • ((g⁻¹).valᴴ * Q * (g⁻¹).val)).det = 1
  rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_mul, hd, Matrix.det_conjTranspose, mul_one]
  exact det_cancel g
def unitaryDomainAction (h : AutomorphicRepresentationsGL.CP E → EvenUnitaryGroup 2 ℂ) (Q : MajorantSpace E) : MajorantSpace E :=
  ⟨fun w => majorantAction (h w).1 (Q.1 w), fun w => majorantAction_preserves_majorant (h w).1 (h w).2 (Q.2 w)⟩
def hyperbolicProductAction (h : AutomorphicRepresentationsGL.CP E → GL (Fin 2) ℂ) (Q : HyperbolicThreeSpaces E) : HyperbolicThreeSpaces E :=
  ⟨fun w => normalizedHermitianFormAction (h w) (Q.1 w), fun w => normalizedHermitianFormAction_posDef_det_one (h w) (Q.2 w)⟩
theorem unitaryDomainAction_one (Q : MajorantSpace E) : unitaryDomainAction 1 Q = Q := Subtype.ext (funext fun _ => majorantAction_one _)
theorem hyperbolicProductAction_one (Q : HyperbolicThreeSpaces E) : hyperbolicProductAction 1 Q = Q := Subtype.ext (funext fun _ => normalizedHermitianFormAction_one _)
theorem unitaryDomainAction_mul (a b : AutomorphicRepresentationsGL.CP E → EvenUnitaryGroup 2 ℂ) (Q : MajorantSpace E) : unitaryDomainAction (a * b) Q = unitaryDomainAction a (unitaryDomainAction b Q) :=
  Subtype.ext (funext fun _ => majorantAction_mul _ _ _)
theorem hyperbolicProductAction_mul (a b : AutomorphicRepresentationsGL.CP E → GL (Fin 2) ℂ) (Q : HyperbolicThreeSpaces E) : hyperbolicProductAction (a * b) Q = hyperbolicProductAction a (hyperbolicProductAction b Q) :=
  Subtype.ext (funext fun _ => normalizedHermitianFormAction_mul _ _ _)
theorem unitaryDomainAction_cont (h : AutomorphicRepresentationsGL.CP E → EvenUnitaryGroup 2 ℂ) : Continuous (unitaryDomainAction (E := E) h) := by
  refine continuous_induced_rng.2 (continuous_pi fun w => ?_)
  have h0 : Continuous fun Q : MajorantSpace E => Q.1 w := (continuous_apply w).comp continuous_subtype_val
  exact (continuous_const.matrix_mul h0).matrix_mul continuous_const
theorem continuous_hyperbolicProductAction (h : AutomorphicRepresentationsGL.CP E → GL (Fin 2) ℂ) : Continuous (hyperbolicProductAction (E := E) h) := by
  refine continuous_induced_rng.2 (continuous_pi fun w => ?_)
  have h0 : Continuous fun Q : HyperbolicThreeSpaces E => Q.1 w := (continuous_apply w).comp continuous_subtype_val
  have h1 : Continuous fun Q : HyperbolicThreeSpaces E => ((h w)⁻¹).valᴴ * Q.1 w * ((h w)⁻¹).val :=
    (continuous_const.matrix_mul h0).matrix_mul continuous_const
  exact h1.const_smul ((‖(h w).val.det‖ : ℝ) : ℂ)
def homU : (AutomorphicRepresentationsGL.CP E → EvenUnitaryGroup 2 ℂ) →* (MajorantSpace E ≃ₜ MajorantSpace E) := MonoidHom.mk' (fun h =>
  { toFun := unitaryDomainAction h
    invFun := unitaryDomainAction h⁻¹
    left_inv := fun Q => by rw [← unitaryDomainAction_mul, inv_mul_cancel, unitaryDomainAction_one]
    right_inv := fun Q => by rw [← unitaryDomainAction_mul, mul_inv_cancel, unitaryDomainAction_one]
    continuous_toFun := unitaryDomainAction_cont h
    continuous_invFun := unitaryDomainAction_cont h⁻¹ })
  fun a b => Homeomorph.ext fun Q => unitaryDomainAction_mul a b Q
def hyperbolicProductHomeoHom : (AutomorphicRepresentationsGL.CP E → GL (Fin 2) ℂ) →* (HyperbolicThreeSpaces E ≃ₜ HyperbolicThreeSpaces E) := MonoidHom.mk' (fun h =>
  { toFun := hyperbolicProductAction h
    invFun := hyperbolicProductAction h⁻¹
    left_inv := fun Q => by rw [← hyperbolicProductAction_mul, inv_mul_cancel, hyperbolicProductAction_one]
    right_inv := fun Q => by rw [← hyperbolicProductAction_mul, mul_inv_cancel, hyperbolicProductAction_one]
    continuous_toFun := continuous_hyperbolicProductAction h
    continuous_invFun := continuous_hyperbolicProductAction h⁻¹ })
  fun a b => Homeomorph.ext fun Q => hyperbolicProductAction_mul a b Q
theorem homU_apply (h : AutomorphicRepresentationsGL.CP E → EvenUnitaryGroup 2 ℂ) (Q : MajorantSpace E) : homU h Q = unitaryDomainAction h Q := rfl
theorem hyperbolicProductHomeoHom_apply (h : AutomorphicRepresentationsGL.CP E → GL (Fin 2) ℂ) (Q : HyperbolicThreeSpaces E) : hyperbolicProductHomeoHom h Q = hyperbolicProductAction h Q := rfl
end PowerSubgroupHom
end ArithmeticGroupCohomology
end
end
section
open NumberField Matrix UnitaryLift
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
open PowerSubgroupHom CMEmbeddingDeterminant
theorem unitaryActsByPowers_holds : UnitaryActsByPowers := by
  intro E _ _ _ m hm γ f hf
  let x : AutomorphicRepresentationsGL.CP E → EvenUnitaryGroup 2 ℂ := fun w => ⟨atC w γ.1, atC_unitary w γ⟩
  obtain ⟨l, hl, e⟩ := list_of_mem (map_mem_powSub homU (pi_mem (hg_mem hm) x))
  refine ⟨l, hl, ?_⟩
  rw [e, hf]
  rfl
theorem orientationPGL_holds : OrientationPGL := by
  intro E _ _ _ m hm γ f hf
  obtain ⟨g, rfl⟩ := ProjGenLinGroup.mk_surjective γ
  let x : AutomorphicRepresentationsGL.CP E → GL (Fin 2) ℂ := fun w => atC w g
  obtain ⟨l, hl, e⟩ := list_of_mem (map_mem_powSub hyperbolicProductHomeoHom (pi_mem (gl_mem hm) x))
  refine ⟨l, hl, ?_⟩
  rw [e, hf]
  rfl
end ArithmeticGroupCohomology
end
end
section
open Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace DerivedPatching.KlingenSiegelGeneration
open UnitaryLift ArithmeticGroupCohomology
variable {F : Type} [Field F] [StarRing F]
def sM (F : Type) [Field F] : Matrix (EvenUnitaryIndex 2) (EvenUnitaryIndex 2) F :=
  fromBlocks !![1, 0; 0, 0] !![0, 0; 0, 1] !![0, 0; 0, 1] !![1, 0; 0, 0]
theorem swapMatrix_mul_self₃ : sM F * sM F = 1 := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [sM, mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
theorem sM_conjTranspose : (sM F)ᴴ = sM F := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;> simp [sM]
theorem sM_mul_SH_comm : sM F * EvenFormMatrix 2 F = EvenFormMatrix 2 F * sM F := by
  simp only [sM, EvenFormMatrix, fromBlocks_multiply]
  simp
theorem sM_mul_SH_mul_conjTranspose : sM F * EvenFormMatrix 2 F * (sM F)ᴴ = EvenFormMatrix 2 F := by
  rw [sM_conjTranspose, sM_mul_SH_comm, Matrix.mul_assoc, swapMatrix_mul_self₃, Matrix.mul_one]
def sH : EvenUnitaryGroup 2 F := mkU evenFormMatrix_mul_self (sM F) sM_mul_SH_mul_conjTranspose
theorem sH_sq : (sH : EvenUnitaryGroup 2 F) * sH = 1 := unitaryGroup_ext_mat swapMatrix_mul_self₃
theorem sH_mem : (sH : EvenUnitaryGroup 2 F) ∈ klingen F := by
  have e : (sH : EvenUnitaryGroup 2 F)⁻¹ = sH := inv_eq_of_mul_eq_one_left sH_sq
  intro i hi
  rw [e]
  have : mat (sH : EvenUnitaryGroup 2 F) i (Sum.inl 0) = 0 := by
    rcases i with i | i
    · fin_cases i
      · exact absurd rfl hi
      · simp [sH, mat_mkUnitary, sM]
    · fin_cases i <;> simp [sH, mat_mkUnitary, sM]
  exact ⟨this, this⟩
def wA : GL (Fin 2) F := ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by simp [one_fin_two], by simp [one_fin_two]⟩
theorem mH_mem_siegel (a : GL (Fin 2) F) : mH a ∈ siegel F := by
  show (mat (mH a)).toBlocks₂₁ = 0
  rw [mat_siegelLevi₂]; simp
theorem unipotent_mem_siegel (b : Skew 2 F) : nH b ∈ siegel F := by
  show (mat (nH b)).toBlocks₂₁ = 0
  rw [mat_siegelUnipotent₃]; simp
theorem wA_inv_val : ((wA : GL (Fin 2) F)⁻¹).val = !![0, 1; 1, 0] := rfl
theorem weylElement_eq_levi_mul_reflection_sq : wH 2 F = mH wA * sH * mH wA * sH := unitaryGroup_ext_mat (by
  simp only [mat_mul, mat_blockSwap, mat_siegelLevi₂, wA_inv_val]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [sH, mat_mkUnitary, sM, wA, mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two])
theorem weylElement_mem_klingen_sup_siegel : wH 2 F ∈ klingen F ⊔ siegel F := by
  have hs : (sH : EvenUnitaryGroup 2 F) ∈ klingen F ⊔ siegel F := (le_sup_left : klingen F ≤ _) sH_mem
  have hm : mH (wA : GL (Fin 2) F) ∈ klingen F ⊔ siegel F := (le_sup_right : siegel F ≤ _) (mH_mem_siegel _)
  rw [weylElement_eq_levi_mul_reflection_sq]
  exact mul_mem (mul_mem (mul_mem hm hs) hm) hs
theorem big_mem {g : EvenUnitaryGroup 2 F} (h : IsUnit (mat g).toBlocks₂₁) : g ∈ klingen F ⊔ siegel F := by
  obtain ⟨a, b, β, -, rfl⟩ := exists_bigcell h
  have hr : siegel F ≤ klingen F ⊔ siegel F := le_sup_right
  exact mul_mem (mul_mem (mul_mem (hr (mH_mem_siegel a)) (hr (unipotent_mem_siegel b))) weylElement_mem_klingen_sup_siegel) (hr (unipotent_mem_siegel β))
theorem form_entry (g : EvenUnitaryGroup 2 F) (i j : Fin 2) :
    ∑ k, (star (mat g (.inl k) (.inl i)) * mat g (.inr k) (.inl j) +
      star (mat g (.inr k) (.inl i)) * mat g (.inl k) (.inl j)) = 0 := by
  have h1 : EvenFormMatrix 2 F * (mat g)ᴴ * EvenFormMatrix 2 F * mat g = 1 := by rw [← mat_inv evenFormMatrix_mul_self]; exact mat_inv_mul g
  have h2 : (mat g)ᴴ * EvenFormMatrix 2 F * mat g = EvenFormMatrix 2 F := by
    have := congrArg (EvenFormMatrix 2 F * ·) h1
    simpa [← Matrix.mul_assoc, evenFormMatrix_mul_self] using this
  have := congrFun (congrFun h2 (.inl i)) (.inl j)
  simp [EvenFormMatrix, mul_apply, Fintype.sum_sum_type, one_apply] at this
  simp only [Fin.sum_univ_two]
  linear_combination this
theorem exists_row (C : Matrix (Fin 2) (Fin 2) F) (h : C.det = 0) :
    ∃ a : GL (Fin 2) F, ∀ j, (a.val * C) 1 j = 0 := by
  by_cases h0 : ∀ j, C 0 j = 0
  · exact ⟨wA, fun j => by simp [wA, mul_apply, Fin.sum_univ_two, h0]⟩
  · obtain ⟨k, hk⟩ := not_forall.1 h0
    rw [det_fin_two] at h
    refine ⟨⟨!![1, 0; -(C 1 k / C 0 k), 1], !![1, 0; C 1 k / C 0 k, 1], by simp [one_fin_two],
      by simp [one_fin_two]⟩, fun j => ?_⟩
    simp only [mul_apply, Fin.sum_univ_two]
    simp
    field_simp
    fin_cases k <;> fin_cases j <;> simp <;> first | ring1 | linear_combination h | linear_combination -h
theorem blk (a : GL (Fin 2) F) (g : EvenUnitaryGroup 2 F) :
    (mat (mH (invConjTranspose a) * g)).toBlocks₂₁ = a.val * (mat g).toBlocks₂₁ := by
  simp only [mat_mul, mat_siegelLevi₂, invConjTranspose_inv_val, conjTranspose_conjTranspose]
  ext i j
  simp [mul_apply, Fintype.sum_sum_type, toBlocks₂₁]
theorem key (g : EvenUnitaryGroup 2 F) (h1 : ∀ j, mat g (.inr 1) (.inl j) = 0) (h0 : ∃ j, mat g (.inr 0) (.inl j) ≠ 0) :
    IsUnit (mat (sH * g)).toBlocks₂₁ := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  have e : (mat (sH * g)).toBlocks₂₁ = !![mat g (.inr 0) (.inl 0), mat g (.inr 0) (.inl 1);
      mat g (.inl 1) (.inl 0), mat g (.inl 1) (.inl 1)] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sH, mat_mkUnitary, sM, mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, toBlocks₂₁]
  rw [e, det_fin_two_of]
  intro hd
  have f : ∀ i j, star (mat g (.inl 0) (.inl i)) * mat g (.inr 0) (.inl j) +
      star (mat g (.inr 0) (.inl i)) * mat g (.inl 0) (.inl j) = 0 := fun i j => by
    have := form_entry g i j
    simpa [Fin.sum_univ_two, h1] using this
  have hp : mat g (.inl 0) (.inl 0) * mat g (.inr 0) (.inl 1) -
      mat g (.inl 0) (.inl 1) * mat g (.inr 0) (.inl 0) = 0 := by
    obtain ⟨j, hj⟩ := h0
    refine (mul_eq_zero.1 (?_ : star (mat g (.inr 0) (.inl j)) * _ = 0)).resolve_left (star_ne_zero.2 hj)
    linear_combination mat g (.inr 0) (.inl 1) * f j 0 - mat g (.inr 0) (.inl 0) * f j 1
  let x : EvenUnitaryIndex 2 → F := Sum.elim ![mat g (.inr 0) (.inl 1), -mat g (.inr 0) (.inl 0)] 0
  have hx : mat g *ᵥ x = 0 := by
    ext i
    rcases i with i | i <;> fin_cases i <;>
      simp [x, mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, h1]
    · linear_combination hp
    · linear_combination -hd
    · ring
  have hx0 : x = 0 := by
    have := congrArg (mat g⁻¹ *ᵥ ·) hx
    simpa [mulVec_mulVec, mat_inv_mul] using this
  have e0 : mat g (.inr 0) (.inl 1) = 0 := by simpa [x] using congrFun hx0 (.inl 0)
  have e1 : mat g (.inr 0) (.inl 0) = 0 := by simpa [x] using congrFun hx0 (.inl 1)
  obtain ⟨j, hj⟩ := h0
  exact hj ((Fin.forall_fin_two (p := fun j => mat g (.inr 0) (.inl j) = 0)).2 ⟨e1, e0⟩ j)
theorem gen_top (g : EvenUnitaryGroup 2 F) : g ∈ klingen F ⊔ siegel F := by
  have hr : siegel F ≤ klingen F ⊔ siegel F := le_sup_right
  by_cases hC : (mat g).toBlocks₂₁ = 0
  · exact hr hC
  by_cases hd : (mat g).toBlocks₂₁.det = 0
  · obtain ⟨a, ha⟩ := exists_row _ hd
    have hb := blk a g
    have h1 : ∀ j, mat (mH (invConjTranspose a) * g) (.inr 1) (.inl j) = 0 := fun j =>
      (congrFun (congrFun hb 1) j).trans (ha j)
    have h0 : ∃ j, mat (mH (invConjTranspose a) * g) (.inr 0) (.inl j) ≠ 0 := by
      by_contra hc
      apply hC
      have h3 : a.val * (mat g).toBlocks₂₁ = 0 := by
        ext i j
        fin_cases i
        · exact (congrFun (congrFun hb 0) j).symm.trans (not_not.1 (not_exists.1 hc j))
        · exact ha j
      simpa [← Matrix.mul_assoc] using congrArg ((a⁻¹).val * ·) h3
    have h2 := big_mem (key _ h1 h0)
    have hs : (sH : EvenUnitaryGroup 2 F) ∈ klingen F ⊔ siegel F := (le_sup_left : klingen F ≤ _) sH_mem
    have hm := hr (mH_mem_siegel (invConjTranspose a))
    have e : g = (mH (invConjTranspose a))⁻¹ * (sH⁻¹ * (sH * (mH (invConjTranspose a) * g))) := by group
    rw [e]
    exact mul_mem (inv_mem hm) (mul_mem (inv_mem hs) h2)
  · exact big_mem ((isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hd))
end DerivedPatching.KlingenSiegelGeneration
end
end
section
theorem ArithmeticGroupCohomology.genU : ArithmeticGroupCohomology.KlingenSiegelGenerate := fun _ _ _ _ => top_unique fun g _ => DerivedPatching.KlingenSiegelGeneration.gen_top g
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
theorem incidence_lines_planes : LinePlaneIncidenceUnitary := linePlaneIncidenceUnitary_of htU_holds wittIsotropicPairUnitary₂ htP_holds
theorem geoU : GeometryUnitary :=
  geometryUnitary_of euclideanCellUnitary₂ continuousActionUnitary₂ unitaryActsByPowers_holds htU_holds (htInvU htU_holds) (northcottUnitary_of_productFormula prodF htU_holds) horoballConvexUnitary₂ propU reductionClassesUnitary₂
    (reductionCoreUnitary₂ htU_holds) incidence_lines_planes wittIsotropicPairUnitary₂
theorem geoU' : ConnectedGeometryUnitary :=
  geoU'_of euclideanCellUnitary₂ continuousActionUnitary₂ unitaryActsByPowers_holds htU_holds (htInvU htU_holds) (northcottUnitary_of_productFormula prodF htU_holds) horoballConvexUnitary₂ propU reductionClassesUnitary₂
    (reductionCoreUnitary₂ htU_holds) incidence_lines_planes wittIsotropicPairUnitary₂ genU
theorem geoP : GeometryPGL :=
  geometryPGL_of euclideanCellPGL₂ continuousActionPGL₂ orientationPGL_holds htP_holds (htInvP htP_holds prodF) (northcottPGL_of_productFormula prodF htP_holds) horoballConvexPGL₂ propP clsP
    (coreP htP_holds) incidence_lines_planes
end ArithmeticGroupCohomology
end
end
