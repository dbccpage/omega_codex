import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.GaussPoints.TranslatedNorms.Polynomials

namespace AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.TranslationAbsoluteValues

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift Finset

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G)

abbrev lieFunctionField : Type := FractionRing (liePolyRing S)

theorem PhiL_inj (dz : lieVarIndex S → closedGaussVariableField S) :
    Function.Injective ((algebraMap (polydiscPolyRing S) (polydiscFracField S)).comp (polydiscEval S dz)) :=
  (IsFractionRing.injective (polydiscPolyRing S) (polydiscFracField S)).comp (polydiscEval_inj S dz)

def polydiscEvalField (dz : lieVarIndex S → closedGaussVariableField S) : lieFunctionField S →+* polydiscFracField S :=
  IsFractionRing.lift (PhiL_inj S dz)

theorem polydiscEvalField_alg (dz : lieVarIndex S → closedGaussVariableField S) (a : liePolyRing S) :
    polydiscEvalField S dz (algebraMap (liePolyRing S) (lieFunctionField S) a) =
      algebraMap (polydiscPolyRing S) (polydiscFracField S) (polydiscEval S dz a) :=
  IsFractionRing.lift_algebraMap _ a

theorem tauL_inj (dz : lieVarIndex S → closedGaussVariableField S) :
    Function.Injective ((algebraMap (liePolyRing S) (lieFunctionField S)).comp (lieTranslation S dz).toRingHom) :=
  (IsFractionRing.injective (liePolyRing S) (lieFunctionField S)).comp (lieTranslation_inj S dz)

def translationField (dz : lieVarIndex S → closedGaussVariableField S) : lieFunctionField S →+* lieFunctionField S :=
  IsFractionRing.lift (tauL_inj S dz)

theorem translationField_alg (dz : lieVarIndex S → closedGaussVariableField S) (a : liePolyRing S) :
    translationField S dz (algebraMap (liePolyRing S) (lieFunctionField S) a) =
      algebraMap (liePolyRing S) (lieFunctionField S) (lieTranslation S dz a) :=
  IsFractionRing.lift_algebraMap _ a

theorem polydiscEvalField_tauF (dz1 dz2 : lieVarIndex S → closedGaussVariableField S) (x : lieFunctionField S) :
    polydiscEvalField S dz1 (translationField S dz2 x) = polydiscEvalField S (dz1 + dz2) x := by
  have h : (polydiscEvalField S dz1).comp (translationField S dz2) = polydiscEvalField S (dz1 + dz2) := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (liePolyRing S))
    refine RingHom.ext fun a => ?_
    simp only [RingHom.coe_comp, Function.comp_apply]
    rw [translationField_alg, polydiscEvalField_alg, polydiscEvalField_alg, ← polydiscEval_tau]
    rfl
  exact congrArg (fun F => F x) h

def absoluteValueComap {A B : Type*} [Field A] [Field B] (v : AbsoluteValue B ℝ) (f : A →+* B) :
    AbsoluteValue A ℝ where
  toFun x := v (f x)
  map_mul' x y := by rw [map_mul, map_mul]
  nonneg' x := v.nonneg _
  eq_zero' x := by rw [v.eq_zero, map_eq_zero_iff f f.injective]
  add_le' x y := by rw [map_add]; exact v.add_le _ _

def shiftedGaussAbs (dz : lieVarIndex S → closedGaussVariableField S) : AbsoluteValue (lieFunctionField S) ℝ :=
  absoluteValueComap (polydiscFracGauss S) (polydiscEvalField S dz)

theorem shiftedGaussAbs_apply (dz : lieVarIndex S → closedGaussVariableField S) (x : lieFunctionField S) :
    shiftedGaussAbs S dz x = polydiscFracGauss S (polydiscEvalField S dz x) := rfl

theorem isUltrametricAbsoluteValue_shiftedGaussAbs (dz : lieVarIndex S → closedGaussVariableField S) : isUltrametricAbsoluteValue (shiftedGaussAbs S dz) := by
  intro x y
  simp only [shiftedGaussAbs_apply, map_add]
  exact isUltrametricAbsoluteValue_polydiscFracGauss S _ _

theorem shiftedGaussAbs_alg (dz : lieVarIndex S → closedGaussVariableField S) (a : liePolyRing S) :
    shiftedGaussAbs S dz (algebraMap (liePolyRing S) (lieFunctionField S) a) = polydiscPolyGauss S (polydiscEval S dz a) := by
  rw [shiftedGaussAbs_apply, polydiscEvalField_alg, polydiscFracGauss_alg]

theorem shiftedGaussAbs_tau (dz1 dz2 : lieVarIndex S → closedGaussVariableField S) (x : lieFunctionField S) :
    shiftedGaussAbs S dz1 (translationField S dz2 x) = shiftedGaussAbs S (dz1 + dz2) x := by
  rw [shiftedGaussAbs_apply, shiftedGaussAbs_apply, polydiscEvalField_tauF]

theorem translationField_zero (x : lieFunctionField S) : translationField S 0 x = x := by
  have h : translationField S 0 = RingHom.id _ := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (liePolyRing S))
    refine RingHom.ext fun a => ?_
    simp only [RingHom.coe_comp, Function.comp_apply, RingHom.id_apply]
    rw [translationField_alg, lieTranslation_zero]
    rfl
  rw [h]; rfl

def polydiscFracConst : Cp →+* polydiscFracField S := (algebraMap (polydiscPolyRing S) (polydiscFracField S)).comp MvPolynomial.C

theorem polydiscFracGauss_cst (c : Cp) : polydiscFracGauss S (polydiscFracConst S c) = ‖c‖ := by
  rw [polydiscFracConst, RingHom.comp_apply, polydiscFracGauss_alg, polydiscPolyGauss_C]

def lieFieldConst (c : closedGaussVariableField S) : lieFunctionField S := algebraMap (liePolyRing S) (lieFunctionField S) (MvPolynomial.C c)

theorem polydiscEvalField_lieFieldConst (dz : lieVarIndex S → closedGaussVariableField S) (c : closedGaussVariableField S) :
    polydiscEvalField S dz (lieFieldConst S c) = polydiscFracConst S c := by
  rw [lieFieldConst, polydiscEvalField_alg, polydiscEval_C₂]; rfl

theorem shiftedGaussAbs_lieFieldConst (dz : lieVarIndex S → closedGaussVariableField S) (c : closedGaussVariableField S) :
    shiftedGaussAbs S dz (lieFieldConst S c) = ‖(c : Cp)‖ := by
  rw [shiftedGaussAbs_apply, polydiscEvalField_lieFieldConst, polydiscFracGauss_cst]

def lieFieldVar (x : lieVarIndex S) : lieFunctionField S := algebraMap (liePolyRing S) (lieFunctionField S) (MvPolynomial.X x)

theorem polydiscEvalField_lieFieldVar (dz : lieVarIndex S → closedGaussVariableField S) (x : lieVarIndex S) :
    polydiscEvalField S dz (lieFieldVar S x) =
      algebraMap (polydiscPolyRing S) (polydiscFracField S) (lieVarImage S x) + polydiscFracConst S (dz x) := by
  rw [lieFieldVar, polydiscEvalField_alg, polydiscEval_X, map_add]; rfl

theorem polydiscFracConst_mem_range {x : Cp}
    (hx : x ∈ Subfield.closure ((S.K' : Set Cp) ∪ Set.range S.ta)) :
    polydiscFracConst S x ∈ (polydiscEvalField S 0).fieldRange := by
  have h : Subfield.closure ((S.K' : Set Cp) ∪ Set.range S.ta) ≤
      Subfield.comap (polydiscFracConst S) (polydiscEvalField S 0).fieldRange := by
    rw [Subfield.closure_le]
    rintro z (hz | ⟨j, rfl⟩)
    · have hz1 : z ∈ closedGaussVariableField S := C_le_C1 S (S.K'_le_C hz)
      exact ⟨lieFieldConst S ⟨z, hz1⟩, by rw [polydiscEvalField_lieFieldConst]⟩
    ·
      refine ⟨lieFieldVar S (Sum.inl j) / lieFieldVar S (Sum.inl 0), ?_⟩
      rw [map_div₀, polydiscEvalField_lieFieldVar, polydiscEvalField_lieFieldVar]
      simp only [Pi.zero_apply, ZeroMemClass.coe_zero, map_zero, add_zero, lieVarImage,
        Sum.elim_inl, S.auxiliary_zero_case, map_one, one_mul, map_mul]
      have hX : algebraMap (polydiscPolyRing S) (polydiscFracField S) (MvPolynomial.X 0) ≠ 0 := by
        rw [map_ne_zero_iff _ (IsFractionRing.injective _ _)]
        exact MvPolynomial.X_ne_zero _
      rw [mul_div_assoc, div_self hX, mul_one]
      rfl
  exact h hx

theorem lieFieldYLift_ex (i : Fin S.d) :
    ∃ z : lieFunctionField S, polydiscEvalField S 0 z = polydiscFracConst S (S.y (Fin.castAdd S.m2 i)) := by
  obtain ⟨z, hz⟩ := polydiscFracConst_mem_range S (S.y_z i)
  exact ⟨z, hz⟩

def lieFieldYLift (i : Fin S.d) : lieFunctionField S := (lieFieldYLift_ex S i).choose

theorem polydiscEvalField_projectedShadow (i : Fin S.d) :
    polydiscEvalField S 0 (lieFieldYLift S i) = polydiscFracConst S (S.y (Fin.castAdd S.m2 i)) :=
  (lieFieldYLift_ex S i).choose_spec

end

end AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.TranslationAbsoluteValues
