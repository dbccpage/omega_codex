import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.GaussPoints.TranslatedNorms.MonomialFormula

namespace AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.TranslationAbsoluteValues

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

theorem algebraicIndependent_y_closedGaussVariableField (S : W4Base p Cp G) :
    AlgebraicIndependent (closedGaussVariableField S) (fun i : Fin S.d => S.y (Fin.castAdd S.m2 i)) := by
  classical
  rw [algebraicIndependent_iff]
  intro q hq
  set P : MvPolynomial (Fin S.d) Cp := MvPolynomial.map (closedGaussVariableField S).subtype q with hP
  have hPc : ∀ I, P.coeff I ∈ closedGaussVariableField S := fun I => by
    rw [hP, CompatibilityTheory.MvPolynomial.coeff_map]; exact (q.coeff I).2
  have hev : MvPolynomial.eval (fun i : Fin S.d => S.y (Fin.castAdd S.m2 i)) P =
      MvPolynomial.aeval (fun i : Fin S.d => S.y (Fin.castAdd S.m2 i)) q := by
    rw [hP, MvPolynomial.eval_map, MvPolynomial.aeval_def]
    rfl
  have hm := monomialNormFormula_C1 S P hPc
  rw [hev, hq, norm_zero] at hm
  have hρ : ∀ I : Fin S.d →₀ ℕ, 0 < ∏ i, ‖S.y (Fin.castAdd S.m2 i)‖ ^ (I i) := fun I =>
    Finset.prod_pos fun i _ => pow_pos (norm_pos_iff.2 (S.y_ne _)) _
  have hbdd : BddAbove (Set.range fun I => ‖P.coeff I‖ * ∏ i, ‖S.y (Fin.castAdd S.m2 i)‖ ^ (I i)) :=
    AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.bddAbove_range_of_eq_zero_off_finset _ P.support (fun I => mul_nonneg (norm_nonneg _) (hρ I).le)
      fun I hI => by rw [CompatibilityTheory.MvPolynomial.notMem_support_iff.mp hI, norm_zero, zero_mul]
  ext I
  have h1 := le_ciSup hbdd I
  rw [← hm] at h1
  have h2 : ‖P.coeff I‖ = 0 := by
    have := mul_nonneg (norm_nonneg (P.coeff I)) (hρ I).le
    nlinarith [hρ I, norm_nonneg (P.coeff I)]
  rw [norm_eq_zero, hP, CompatibilityTheory.MvPolynomial.coeff_map] at h2
  rw [CompatibilityTheory.MvPolynomial.coeff_zero]
  simpa using h2

abbrev coordinateAdjoinField (S : W4Base p Cp G) : IntermediateField (closedGaussVariableField S) Cp :=
  IntermediateField.adjoin (closedGaussVariableField S) (Set.range fun i : Fin S.d => S.ta i.succ)

theorem ta_mem_coordinateAdjoinField (S : W4Base p Cp G) (j : Fin (S.d + 1)) : S.ta j ∈ coordinateAdjoinField S := by
  induction j using Fin.cases with
  | zero => rw [S.auxiliary_zero_case]; exact one_mem _
  | succ i => exact IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩

theorem C1_memA (S : W4Base p Cp G) {x : Cp} (hx : x ∈ closedGaussVariableField S) : x ∈ coordinateAdjoinField S :=
  (coordinateAdjoinField S).algebraMap_mem ⟨x, hx⟩

theorem y_memA (S : W4Base p Cp G) (i : Fin S.d) :
    S.y (Fin.castAdd S.m2 i) ∈ coordinateAdjoinField S := by
  have h : Subfield.closure ((S.K' : Set Cp) ∪ Set.range S.ta) ≤ (coordinateAdjoinField S).toSubfield := by
    rw [Subfield.closure_le]
    rintro x (hx | ⟨j, rfl⟩)
    · exact C1_memA S (C_le_C1 S (S.K'_le_C hx))
    · exact ta_mem_coordinateAdjoinField S j
  exact h (S.y_z i)

theorem algebraicIndependent_ta_succ (S : W4Base p Cp G) :
    AlgebraicIndependent (closedGaussVariableField S) (fun i : Fin S.d => S.ta i.succ) := by
  classical
  set F := closedGaussVariableField S
  set A := coordinateAdjoinField S with hA
  let tA : Fin S.d → A := fun i => ⟨S.ta i.succ, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩
  let yA : Fin S.d → A := fun i => ⟨S.y (Fin.castAdd S.m2 i), y_memA S i⟩
  have hyA : AlgebraicIndependent F yA :=
    AlgebraicIndependent.of_comp (A.val) (algebraicIndependent_y_closedGaussVariableField S)
  have hle : Cardinal.mk (Fin S.d) ≤ Algebra.trdeg F A := hyA.cardinalMk_le_trdeg
  have : Algebra.IsAlgebraic (Algebra.adjoin F (Set.range tA)) A := by
    constructor
    intro z
    obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_range_iff F _ (z : Cp)).1 z.2
    have hval : ∀ q : MvPolynomial (Fin S.d) F,
        ((MvPolynomial.aeval tA q : A) : Cp) = MvPolynomial.aeval (fun i => S.ta i.succ) q := by
      intro q
      have := MvPolynomial.comp_aeval_apply (IntermediateField.val A) (f := tA) q
      exact this
    set r' : Algebra.adjoin F (Set.range tA) :=
      ⟨MvPolynomial.aeval tA r, by
        rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨r, rfl⟩⟩
    set s' : Algebra.adjoin F (Set.range tA) :=
      ⟨MvPolynomial.aeval tA s, by
        rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨s, rfl⟩⟩
    have hz : z = (r' : A) / (s' : A) := by
      apply Subtype.ext
      rw [hrs, IntermediateField.coe_div, hval, hval]
    by_cases hs0 : s' = 0
    · have : (s' : A) = 0 := by rw [hs0]; rfl
      rw [hz, this, div_zero]
      exact isAlgebraic_zero
    refine ⟨Polynomial.C s' * Polynomial.X - Polynomial.C r', ?_, ?_⟩
    · intro h0
      have := congrArg (fun q => Polynomial.coeff q 1) h0
      simp at this
      exact hs0 this
    · have hs0' : (s' : A) ≠ 0 := fun h => hs0 (Subtype.ext h)
      rw [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_X, hz]
      change (s' : A) * ((r' : A) / (s' : A)) - (r' : A) = 0
      field_simp
      ring
  have : FaithfulSMul F A := (faithfulSMul_iff_algebraMap_injective F A).2 (algebraMap F A).injective
  have hb := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite F tA hle
  exact hb.1.map' (f := A.val) Subtype.val_injective

end

end AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.TranslationAbsoluteValues
