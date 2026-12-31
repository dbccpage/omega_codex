import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.GaussPoints.TranslatedNorms.FunctionField

namespace AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.TranslationAbsoluteValues

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift Finset

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G)

def lieFieldDiscVar : Fin S.g → lieFunctionField S :=
  Fin.cases (lieFieldVar S (Sum.inl 0)) (fun l => lieFieldVar S (Sum.inr l))

def subfieldParam : MvPolynomial (Fin S.d ⊕ Fin S.g) (closedGaussVariableField S) →+* lieFunctionField S :=
  MvPolynomial.eval₂Hom ((algebraMap (liePolyRing S) (lieFunctionField S)).comp MvPolynomial.C)
    (Sum.elim (lieFieldYLift S) (lieFieldDiscVar S))

def lieBaseSubfield : Subfield (lieFunctionField S) := Subfield.closure (Set.range (subfieldParam S))

theorem subfieldParam_mem (A : MvPolynomial (Fin S.d ⊕ Fin S.g) (closedGaussVariableField S)) :
    subfieldParam S A ∈ lieBaseSubfield S := Subfield.subset_closure ⟨A, rfl⟩

theorem lieFieldConst_mem (c : closedGaussVariableField S) : lieFieldConst S c ∈ lieBaseSubfield S := by
  have := subfieldParam_mem S (MvPolynomial.C c)
  simpa [subfieldParam, lieFieldConst] using this

theorem lieFieldYLift_mem (i : Fin S.d) : lieFieldYLift S i ∈ lieBaseSubfield S := by
  have := subfieldParam_mem S (MvPolynomial.X (Sum.inl i))
  simpa [subfieldParam] using this

theorem lieFieldDiscVar_mem (k : Fin S.g) : lieFieldDiscVar S k ∈ lieBaseSubfield S := by
  have := subfieldParam_mem S (MvPolynomial.X (Sum.inr k))
  simpa [subfieldParam] using this

theorem th0_ne : lieFieldVar S (Sum.inl 0) ≠ 0 := by
  rw [lieFieldVar, Ne, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
  exact MvPolynomial.X_ne_zero _

def lieVarRatio (i : Fin S.d) : lieFunctionField S := lieFieldVar S (Sum.inl i.succ) / lieFieldVar S (Sum.inl 0)

theorem polydiscEvalField_th (i : Fin S.d) : polydiscEvalField S 0 (lieVarRatio S i) = polydiscFracConst S (S.ta i.succ) := by
  rw [lieVarRatio, map_div₀, polydiscEvalField_lieFieldVar, polydiscEvalField_lieFieldVar]
  simp only [Pi.zero_apply, ZeroMemClass.coe_zero, map_zero, add_zero, lieVarImage,
    Sum.elim_inl, S.auxiliary_zero_case, map_one, one_mul, map_mul]
  have hX : algebraMap (polydiscPolyRing S) (polydiscFracField S) (MvPolynomial.X 0) ≠ 0 := by
    rw [map_ne_zero_iff _ (IsFractionRing.injective _ _)]
    exact MvPolynomial.X_ne_zero _
  rw [mul_div_assoc, div_self hX, mul_one]
  rfl

def baseSubfieldToFrac : lieBaseSubfield S →+* polydiscFracField S := (polydiscEvalField S 0).comp (lieBaseSubfield S).subtype

theorem baseSubfieldToFrac_inj : Function.Injective (baseSubfieldToFrac S) :=
  (polydiscEvalField S 0).injective.comp Subtype.val_injective

abbrev yAdjoinSubfield : Subfield Cp :=
  Subfield.closure ((S.K' : Set Cp) ∪ Set.range fun i : Fin S.d => S.y (Fin.castAdd S.m2 i))

theorem yAdjoinSubfield_mem (x : yAdjoinSubfield S) : ∃ e : lieBaseSubfield S, baseSubfieldToFrac S e = polydiscFracConst S x := by
  have h : yAdjoinSubfield S ≤ Subfield.comap (polydiscFracConst S) (baseSubfieldToFrac S).fieldRange := by
    rw [Subfield.closure_le]
    rintro z (hz | ⟨i, rfl⟩)
    · have hz1 : z ∈ closedGaussVariableField S := C_le_C1 S (S.K'_le_C hz)
      exact ⟨⟨lieFieldConst S ⟨z, hz1⟩, lieFieldConst_mem S _⟩, by
        show polydiscEvalField S 0 (lieFieldConst S ⟨z, hz1⟩) = _
        rw [polydiscEvalField_lieFieldConst]⟩
    · exact ⟨⟨lieFieldYLift S i, lieFieldYLift_mem S i⟩, by
        show polydiscEvalField S 0 (lieFieldYLift S i) = _
        rw [polydiscEvalField_projectedShadow]⟩
  obtain ⟨e, he⟩ := h x.2
  exact ⟨e, he⟩

def yAdjoinToBaseSubfield : yAdjoinSubfield S →+* lieBaseSubfield S where
  toFun x := (yAdjoinSubfield_mem S x).choose
  map_one' := by
    apply baseSubfieldToFrac_inj S
    rw [(yAdjoinSubfield_mem S 1).choose_spec, map_one, OneMemClass.coe_one, map_one]
  map_mul' x y := by
    apply baseSubfieldToFrac_inj S
    rw [(yAdjoinSubfield_mem S (x * y)).choose_spec, map_mul, (yAdjoinSubfield_mem S x).choose_spec,
      (yAdjoinSubfield_mem S y).choose_spec, MulMemClass.coe_mul, map_mul]
  map_zero' := by
    apply baseSubfieldToFrac_inj S
    rw [(yAdjoinSubfield_mem S 0).choose_spec, map_zero, ZeroMemClass.coe_zero, map_zero]
  map_add' x y := by
    apply baseSubfieldToFrac_inj S
    rw [(yAdjoinSubfield_mem S (x + y)).choose_spec, map_add, (yAdjoinSubfield_mem S x).choose_spec,
      (yAdjoinSubfield_mem S y).choose_spec, AddMemClass.coe_add, map_add]

theorem baseSubfieldToFrac_i1 (x : yAdjoinSubfield S) : baseSubfieldToFrac S (yAdjoinToBaseSubfield S x) = polydiscFracConst S x :=
  (yAdjoinSubfield_mem S x).choose_spec

theorem lieVarRatio_alg (i : Fin S.d) : IsAlgebraic (lieBaseSubfield S) (lieVarRatio S i) := by
  obtain ⟨q, hq0, hq⟩ := S.pointCoordAlgebraic i.succ
  refine ⟨q.map (yAdjoinToBaseSubfield S), (Polynomial.map_ne_zero_iff (yAdjoinToBaseSubfield S).injective).2 hq0, ?_⟩
  apply (polydiscEvalField S 0).injective
  rw [map_zero, Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.hom_eval₂, polydiscEvalField_th]
  have hcomp : (polydiscEvalField S 0).comp ((algebraMap (lieBaseSubfield S) (lieFunctionField S)).comp (yAdjoinToBaseSubfield S)) =
      (polydiscFracConst S).comp (yAdjoinSubfield S).subtype := by
    refine RingHom.ext fun x => ?_
    exact baseSubfieldToFrac_i1 S x
  rw [hcomp, ← Polynomial.hom_eval₂]
  have : Polynomial.eval₂ (yAdjoinSubfield S).subtype (S.ta i.succ) q = 0 := by
    rw [Polynomial.aeval_def] at hq; exact hq
  rw [this, map_zero]

theorem adjoin_range_thetaRatio_eq_top :
    IntermediateField.adjoin (lieBaseSubfield S) (Set.range (lieVarRatio S)) = ⊤ := by
  set A := IntermediateField.adjoin (lieBaseSubfield S) (Set.range (lieVarRatio S))
  have hE0 : ∀ z ∈ lieBaseSubfield S, z ∈ A := fun z hz => A.algebraMap_mem ⟨z, hz⟩
  have hR : ∀ a : liePolyRing S, algebraMap (liePolyRing S) (lieFunctionField S) a ∈ A := by
    intro a
    induction a using MvPolynomial.induction_on with
    | C c => exact hE0 _ (lieFieldConst_mem S c)
    | add f g hf hg => rw [map_add]; exact add_mem hf hg
    | mul_X f x hf =>
      rw [map_mul]
      refine mul_mem hf ?_
      rcases x with j | l
      · induction j using Fin.cases with
        | zero => exact hE0 _ (lieFieldDiscVar_mem S 0)
        | succ i =>
          have e : algebraMap (liePolyRing S) (lieFunctionField S) (MvPolynomial.X (Sum.inl i.succ)) =
              lieFieldVar S (Sum.inl 0) * lieVarRatio S i := by
            rw [lieVarRatio, mul_div_cancel₀ _ (th0_ne S)]; rfl
          rw [e]
          exact mul_mem (hE0 _ (lieFieldDiscVar_mem S 0))
            (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
      · exact hE0 _ (lieFieldDiscVar_mem S l.succ)
  rw [eq_top_iff]
  intro x _
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := liePolyRing S) x
  exact div_mem (hR a) (hR b)

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in
theorem finiteDimensional_lieFunctionField : FiniteDimensional (lieBaseSubfield S) (lieFunctionField S) := by
  have hfin : Finite (Set.range (lieVarRatio S)) := (Set.finite_range _).to_subtype
  have h1 : FiniteDimensional (lieBaseSubfield S)
      (IntermediateField.adjoin (lieBaseSubfield S) (Set.range (lieVarRatio S))) :=
    IntermediateField.finiteDimensional_adjoin fun x hx => by
      obtain ⟨i, rfl⟩ := hx
      exact (lieVarRatio_alg S i).isIntegral
  have h2 : FiniteDimensional (lieBaseSubfield S) (⊤ : IntermediateField (lieBaseSubfield S) (lieFunctionField S)) :=
    (IntermediateField.equivOfEq (adjoin_range_thetaRatio_eq_top S)).toLinearEquiv.finiteDimensional
  exact (IntermediateField.topEquiv (F := lieBaseSubfield S) (E := lieFunctionField S)).toLinearEquiv.finiteDimensional

theorem exists_mem_C_norm_btwn {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ c ∈ S.C, a < ‖c‖ ∧ ‖c‖ < b := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hlp : 0 < Real.log p := Real.log_pos hp
  have hb : 0 < b := ha.trans hab
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
    (show -Real.log b / Real.log p < -Real.log a / Real.log p by
      rw [div_lt_div_iff_of_pos_right hlp, neg_lt_neg_iff]; exact Real.log_lt_log ha hab)
  have hpC : ((p : Cp) ^ q.num) ∈ S.C := zpow_mem (natCast_mem _ _) _
  set P : Polynomial S.C := Polynomial.X ^ q.den - Polynomial.C ⟨(p : Cp) ^ q.num, hpC⟩
  have hdeg : 0 < P.natDegree := by
    rw [Polynomial.natDegree_X_pow_sub_C]; exact q.pos
  obtain ⟨x, hx⟩ := S.C_algClosed P hdeg
  have hx' : (x : Cp) ^ q.den = (p : Cp) ^ q.num := by
    have := hx
    simp only [P, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at this
    have := congrArg Subtype.val this
    simpa using this
  have hn := congrArg norm hx'
  rw [norm_pow, norm_zpow, S.norm_p] at hn
  have hp0 : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.2 (by linarith)
  have hx0 : 0 < ‖(x : Cp)‖ := by
    rcases (norm_nonneg (x : Cp)).eq_or_lt with h0 | h0
    · rw [← h0, zero_pow q.den_nz] at hn
      exact absurd hn.symm (zpow_ne_zero _ hp0.ne')
    · exact h0
  have hlog : Real.log ‖(x : Cp)‖ = -(q : ℝ) * Real.log p := by
    have h1 := congrArg Real.log hn
    rw [Real.log_pow, Real.log_zpow, Real.log_inv] at h1
    have hd : (0 : ℝ) < q.den := by exact_mod_cast q.pos
    have hq : (q : ℝ) = q.num / q.den := by exact_mod_cast (Rat.num_div_den q).symm
    rw [hq]
    field_simp
    linarith
  refine ⟨x, x.2, ?_, ?_⟩
  · rw [← Real.log_lt_log_iff ha hx0, hlog]
    rw [lt_div_iff₀ hlp] at hq2
    linarith
  · rw [← Real.log_lt_log_iff hx0 hb, hlog]
    rw [div_lt_iff₀ hlp] at hq1
    linarith

end

end AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.TranslationAbsoluteValues
