import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.GaussPoints.TranslatedNorms.Perturbation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.GaussPoints.TranslatedNorms.MonomialLowerBound

namespace AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.TranslationAbsoluteValues

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA Finset

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G)

def subfieldGenerators : Fin S.d ⊕ Fin S.g → lieFunctionField S := Sum.elim (lieFieldYLift S) (lieFieldDiscVar S)

theorem polydiscEvalField_psi (dz : lieVarIndex S → closedGaussVariableField S)
    (A : MvPolynomial (Fin S.d ⊕ Fin S.g) (closedGaussVariableField S)) :
    polydiscEvalField S dz (subfieldParam S A) =
      MvPolynomial.eval₂ ((polydiscFracConst S).comp (closedGaussVariableField S).subtype)
        (fun v => polydiscEvalField S dz (subfieldGenerators S v)) A := by
  have h : (polydiscEvalField S dz).comp (subfieldParam S) =
      MvPolynomial.eval₂Hom ((polydiscFracConst S).comp (closedGaussVariableField S).subtype)
        (fun v => polydiscEvalField S dz (subfieldGenerators S v)) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.coe_comp, Function.comp_apply, MvPolynomial.eval₂Hom_C]
      have : subfieldParam S (MvPolynomial.C c) = lieFieldConst S c := by
        simp [subfieldParam, lieFieldConst]
      rw [this, polydiscEvalField_lieFieldConst]; rfl
    · intro v
      simp only [RingHom.coe_comp, Function.comp_apply, MvPolynomial.eval₂Hom_X']
      simp [subfieldParam, subfieldGenerators]
  exact congrArg (fun F => F A) h

def untranslatedPoint : Fin S.d ⊕ Fin S.g → polydiscFracField S :=
  Sum.elim (fun i => polydiscFracConst S (S.y (Fin.castAdd S.m2 i)))
    (fun k => algebraMap (polydiscPolyRing S) (polydiscFracField S) (MvPolynomial.X k))

theorem PhiF0_gen (v : Fin S.d ⊕ Fin S.g) :
    polydiscEvalField S 0 (subfieldGenerators S v) = untranslatedPoint S v := by
  rcases v with i | k
  · exact polydiscEvalField_projectedShadow S i
  · induction k using Fin.cases with
    | zero =>
      simp only [subfieldGenerators, lieFieldDiscVar, Sum.elim_inr, Fin.cases_zero, polydiscEvalField_lieFieldVar, untranslatedPoint]
      simp [lieVarImage, S.auxiliary_zero_case]
    | succ l =>
      simp only [subfieldGenerators, lieFieldDiscVar, Sum.elim_inr, Fin.cases_succ, polydiscEvalField_lieFieldVar, untranslatedPoint]
      simp [lieVarImage]

theorem eval_pt0 (A : MvPolynomial (Fin S.d ⊕ Fin S.g) (closedGaussVariableField S)) :
    MvPolynomial.eval₂ ((polydiscFracConst S).comp (closedGaussVariableField S).subtype) (untranslatedPoint S) A =
      algebraMap (polydiscPolyRing S) (polydiscFracField S) (evalAtYSU S A) := by
  have h : MvPolynomial.eval₂Hom ((polydiscFracConst S).comp (closedGaussVariableField S).subtype) (untranslatedPoint S) =
      (algebraMap (polydiscPolyRing S) (polydiscFracField S)).comp (evalAtYSU S) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [evalAtYSU, polydiscFracConst]
    · intro v
      rcases v with i | k
      · simp [evalAtYSU, untranslatedPoint, polydiscFracConst]
      · simp [evalAtYSU, untranslatedPoint]
  exact congrArg (fun F => F A) h

theorem polydiscFracGauss_pt0 (v : Fin S.d ⊕ Fin S.g) : polydiscFracGauss S (untranslatedPoint S v) = sizeRadiusWeight S v := by
  rcases v with i | k
  · simp only [untranslatedPoint, Sum.elim_inl, polydiscFracGauss_cst, sizeRadiusWeight]
  · simp only [untranslatedPoint, Sum.elim_inr, polydiscFracGauss_alg, polydiscPolyGauss_X, sizeRadiusWeight]

theorem sizeRadiusWeight_pos (v : Fin S.d ⊕ Fin S.g) : 0 < sizeRadiusWeight S v := by
  rcases v with i | k
  · exact norm_pos_iff.2 (S.y_ne _)
  · exact aedeca_rad_pos S k

theorem lieFieldYLift_close (i : Fin S.d) :
    ∃ η > 0, ∀ dz : lieVarIndex S → closedGaussVariableField S, (∀ x, ‖((dz x : closedGaussVariableField S) : Cp)‖ ≤ η) →
      polydiscFracGauss S (polydiscEvalField S dz (lieFieldYLift S i) - untranslatedPoint S (Sum.inl i)) <
        sizeRadiusWeight S (Sum.inl i) := by
  obtain ⟨A, B, hB, hAB⟩ := IsFractionRing.div_surjective (A := liePolyRing S) (lieFieldYLift S i)
  have hB0 : B ≠ 0 := nonZeroDivisors.ne_zero hB
  have hb0 : algebraMap (polydiscPolyRing S) (polydiscFracField S) (polydiscEval S 0 B) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective _ _),
      map_eq_zero_iff _ (polydiscEval_inj S 0)]
    exact hB0
  obtain ⟨ε, hε, hcl⟩ := frac_close (isUltrametricAbsoluteValue_polydiscFracGauss S)
    (algebraMap (polydiscPolyRing S) (polydiscFracField S) (polydiscEval S 0 A)) _ hb0 (sizeRadiusWeight_pos S (Sum.inl i))
  obtain ⟨η1, h1, hA⟩ := polydiscEval_cont S A hε
  obtain ⟨η2, h2, hB'⟩ := polydiscEval_cont S B hε
  refine ⟨min η1 η2, lt_min h1 h2, fun dz hdz => ?_⟩
  have hval : ∀ dz' : lieVarIndex S → closedGaussVariableField S, polydiscEvalField S dz' (lieFieldYLift S i) =
      algebraMap (polydiscPolyRing S) (polydiscFracField S) (polydiscEval S dz' A) /
        algebraMap (polydiscPolyRing S) (polydiscFracField S) (polydiscEval S dz' B) := by
    intro dz'
    rw [← hAB, map_div₀, polydiscEvalField_alg, polydiscEvalField_alg]
  have hpt : untranslatedPoint S (Sum.inl i) = algebraMap (polydiscPolyRing S) (polydiscFracField S) (polydiscEval S 0 A) /
      algebraMap (polydiscPolyRing S) (polydiscFracField S) (polydiscEval S 0 B) := by
    rw [← hval 0, ← PhiF0_gen]; rfl
  rw [hval dz, hpt]
  refine hcl _ _ ?_ ?_
  · rw [← map_sub, polydiscFracGauss_alg]
    exact hA dz fun x => (hdz x).trans (min_le_left _ _)
  · rw [← map_sub, polydiscFracGauss_alg]
    exact hB' dz fun x => (hdz x).trans (min_le_right _ _)

theorem shiftedGaussAbs_eq_on_lieBaseSubfield :
    ∃ ρ1 > 0, ∀ dz : lieVarIndex S → closedGaussVariableField S, (∀ x, ‖((dz x : closedGaussVariableField S) : Cp)‖ ≤ ρ1) →
      ∀ e ∈ lieBaseSubfield S, shiftedGaussAbs S dz e = shiftedGaussAbs S 0 e := by
  classical
  choose η hη hyc using lieFieldYLift_close S
  obtain ⟨η0, hη0, hη0le⟩ := exists_pos_le_of_forall_pos η hη
  obtain ⟨η', hη', hη'le⟩ := exists_pos_le_of_forall_pos (fun k : Fin S.g => S.rad k / 2)
    fun k => half_pos (aedeca_rad_pos S k)
  refine ⟨min η0 η', lt_min hη0 hη', fun dz hdz => ?_⟩
  have hA : ∀ A, shiftedGaussAbs S dz (subfieldParam S A) = shiftedGaussAbs S 0 (subfieldParam S A) := by
    intro A
    rw [shiftedGaussAbs_apply, shiftedGaussAbs_apply, polydiscEvalField_psi, polydiscEvalField_psi]
    simp_rw [PhiF0_gen]
    refine mono_pert (isUltrametricAbsoluteValue_polydiscFracGauss S) ((polydiscFracConst S).comp (closedGaussVariableField S).subtype)
      (fun c => polydiscFracGauss_cst S c) A (untranslatedPoint S) _ ?_ ?_
    · intro n
      rw [eval_pt0, polydiscFracGauss_alg]
      simp_rw [polydiscFracGauss_pt0]
      exact norm_coeff_mul_le_polydiscPolyGauss₂ S A n
    · intro v
      rw [polydiscFracGauss_pt0]
      rcases v with i | k
      · exact hyc i dz fun x => (hdz x).trans ((min_le_left _ _).trans (hη0le i))
      · have hk : ∀ y, ‖((dz y : closedGaussVariableField S) : Cp)‖ ≤ S.rad k / 2 :=
          fun y => (hdz y).trans ((min_le_right _ _).trans (hη'le k))
        have hr := aedeca_rad_pos S k
        induction k using Fin.cases with
        | zero =>
          simp only [subfieldGenerators, lieFieldDiscVar, Sum.elim_inr, Fin.cases_zero, polydiscEvalField_lieFieldVar, untranslatedPoint]
          simp only [lieVarImage, Sum.elim_inl, S.auxiliary_zero_case, map_one, one_mul, add_sub_cancel_left,
            polydiscFracGauss_cst, sizeRadiusWeight, Sum.elim_inr]
          have := hk (Sum.inl 0); linarith
        | succ l =>
          simp only [subfieldGenerators, lieFieldDiscVar, Sum.elim_inr, Fin.cases_succ, polydiscEvalField_lieFieldVar, untranslatedPoint]
          simp only [lieVarImage, Sum.elim_inr, add_sub_cancel_left, polydiscFracGauss_cst, sizeRadiusWeight]
          have := hk (Sum.inr l); linarith
  intro e he
  obtain ⟨y, hy, z, hz, rfl⟩ := Subfield.mem_closure_iff.1 he
  have hrange : Subring.closure (Set.range (subfieldParam S)) = (subfieldParam S).range := by
    rw [← RingHom.coe_range, Subring.closure_eq]
  rw [hrange] at hy hz
  obtain ⟨A, rfl⟩ := hy
  obtain ⟨B, rfl⟩ := hz
  rw [map_div₀, map_div₀, hA, hA]

end

end AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.TranslationAbsoluteValues
