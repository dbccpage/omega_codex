import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.BaseChange.PolynomialReduction

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

def closedBaseFunctionField (S : W4Base p Cp G) : Subfield Cp :=
  (Subfield.closure ((S.C : Set Cp) ∪ Set.range S.y)).topologicalClosure

theorem closedBaseFunctionField_closed (S : W4Base p Cp G) : IsClosed (closedBaseFunctionField S : Set Cp) :=
  Subfield.isClosed_topologicalClosure _

theorem gen_le_E (S : W4Base p Cp G) :
    Subfield.closure ((S.C : Set Cp) ∪ Set.range S.y) ≤ closedBaseFunctionField S :=
  Subfield.le_topologicalClosure _

theorem constField_le_closedBaseFunctionField (S : W4Base p Cp G) : S.C ≤ closedBaseFunctionField S := fun _ hx =>
  gen_le_E S (Subfield.subset_closure (Or.inl hx))

theorem y_mem_E (S : W4Base p Cp G) (i : Fin (S.d + S.m2)) : S.y i ∈ closedBaseFunctionField S :=
  gen_le_E S (Subfield.subset_closure (Or.inr ⟨i, rfl⟩))

theorem ta_mem_closedBaseFunctionField (S : W4Base p Cp G) (hmono : S.taAreMonomialVariables) (j : Fin (S.d + 1)) :
    S.ta j ∈ closedBaseFunctionField S := by
  refine Fin.cases ?_ (fun i => ?_) j
  · rw [S.auxiliary_zero_case]; exact one_mem _
  · rw [← hmono i]; exact y_mem_E S _

theorem y_mem_F' (S : W4Base p Cp G) (i : Fin (S.d + S.m2)) : S.y i ∈ S.F' := by
  have h1 : S.y i ∈ S.Ph0 := S.Ph0_gen (Subfield.subset_closure (Or.inr ⟨i, rfl⟩))
  have h2 : S.y i ∈ S.H' := by
    rw [S.H'_eq]; exact Subfield.subset_closure (Or.inl h1)
  exact S.H'_le_F' h2

theorem closedBaseFunctionField_le_F' (S : W4Base p Cp G) : closedBaseFunctionField S ≤ S.F' := by
  refine Subfield.topologicalClosure_minimal _ ?_ S.F'_closed
  refine Subfield.closure_le.2 ?_
  rintro x (hx | ⟨i, rfl⟩)
  · exact S.C_le_F' hx
  · exact y_mem_F' S i

theorem isFinitelySpannedOver_E (S : W4Base p Cp G) : isFinitelySpannedOver (closedBaseFunctionField S) S.F' := by
  obtain ⟨bs, -, hbs⟩ := S.F'_fin
  refine ⟨bs, inferInstance, fun b => (b : Cp), fun x hx => ?_⟩
  obtain ⟨a, ha, rfl⟩ := hbs x hx
  refine ⟨fun b => a b, fun b => ?_, (Finset.sum_coe_sort bs (fun b => a b * b)).symm⟩
  show a b ∈ _root_.closure (Subfield.closure ((S.C : Set Cp) ∪ Set.range S.y) : Set Cp)
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨w, hw, hlt⟩ := ha b b.2 ε hε
  exact ⟨w, hw, by rw [dist_eq_norm]; exact hlt⟩

def closedGaussVariableField (S : W4Base p Cp G) : Subfield Cp :=
  (Subfield.closure ((S.C : Set Cp) ∪ Set.range fun i : Fin S.m2 => S.y (Fin.natAdd S.d i))).topologicalClosure

theorem closedGaussVariableField_closed (S : W4Base p Cp G) : IsClosed (closedGaussVariableField S : Set Cp) :=
  Subfield.isClosed_topologicalClosure _

theorem C_le_C1 (S : W4Base p Cp G) : S.C ≤ closedGaussVariableField S := fun _ hx =>
  Subfield.le_topologicalClosure _ (Subfield.subset_closure (Or.inl hx))

theorem closedGaussVariableField_le_E (S : W4Base p Cp G) : closedGaussVariableField S ≤ closedBaseFunctionField S := by
  refine Subfield.topologicalClosure_minimal _ ?_ (closedBaseFunctionField_closed S)
  refine Subfield.closure_le.2 ?_
  rintro x (hx | ⟨i, rfl⟩)
  · exact constField_le_closedBaseFunctionField S hx
  · exact y_mem_E S _

theorem componentBoundBaseField''_of (S : W4Base p Cp G)
    (h : W4Norm S → S.taAreMonomialVariables → KummerSupNormMultiplicative S → SubfieldGroupRingComponentBound S →
      ∃ C1 : Subfield Cp, approxByLieCoordPoly S (closedBaseFunctionField S) C1 ∧
        ∃ K : ℝ, 0 ≤ K ∧ componentBoundLiePoly S C1 K) : componentBoundBaseFieldLiePoly S := by
  intro hW hmono apply_eq_root_pow_mul hDC
  obtain ⟨C1, hA, K, hK0, hD⟩ := h hW hmono apply_eq_root_pow_mul hDC
  exact ⟨closedBaseFunctionField S, C1, closedBaseFunctionField_closed S, constField_le_closedBaseFunctionField S, ta_mem_closedBaseFunctionField S hmono,
    closedBaseFunctionField_le_F' S, isFinitelySpannedOver_E S, hA, K, hK0, hD⟩

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift
