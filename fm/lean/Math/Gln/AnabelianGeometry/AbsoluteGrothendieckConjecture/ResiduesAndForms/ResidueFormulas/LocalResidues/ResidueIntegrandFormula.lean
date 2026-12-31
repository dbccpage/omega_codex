import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.ResidueFormulas.LocalResidues.PlacesComparisonStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.ResidueFormulas.LocalResidues.RelativeAlgebraicClosure
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.VisiblePoints.TraceMomentSum

open MvPolynomial

noncomputable section

set_option synthInstance.maxHeartbeats 400000

namespace AbsoluteGrothendieck.ResiduesAndForms.P.LocalResidues

open AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂

theorem scaledFormCoeffFormula_holds : scaledFormCoeffFormula := by
  intro K _ _ _ _ hK d HH _ _ _ _ D' Y _ u M Γ _ x h _ hKH Ω _ _ _ _ hKΩ k _ _ _ _ _ hk a y w A B
  obtain ⟨hth', -, -⟩ := omitVarAlgClosureProperties_holds K hK d HH D' Y u M Γ x h hKH Ω hKΩ k hk a
  let c : K →+* omitVarAlgClosure K d HH Ω k a :=
    (algebraMap k (omitVarAlgClosure K d HH Ω k a)).comp (algebraMap K k)
  have hc : ∀ c0, algebraMap (omitVarAlgClosure K d HH Ω k a) Ω (c c0) =
      algebraMap HH Ω (extensionConstHom K d HH c0) := by
    intro c0
    rw [← hKH, ← hKΩ, IsScalarTower.algebraMap_apply K k Ω]
    rfl
  have hth : ∀ l, l ≠ a → algebraMap (omitVarAlgClosure K d HH Ω k a) Ω (varInOmitVarAlgClosure K d HH Ω k a l) =
      algebraMap HH Ω (extensionVar K d HH l) := by
    intro l hl
    unfold varInOmitVarAlgClosure
    rw [dif_pos (hth' l hl)]
    rfl
  have hex := t3g_coef hK h Ω (omitVarAlgClosure K d HH Ω k a) a c hc (varInOmitVarAlgClosure K d HH Ω k a) hth y w
  have hg := Classical.epsilon_spec hex y (IntermediateField.val _) (fun j => rfl)
  have hf := rationalFunctionAtGenerators_map (omitVarAlgClosure K d HH Ω k a) (fun j => algebraMap HH Ω (u y j))
    (fun j => algebraMap HH Ω (u y j)) (A.map (algebraMap k (omitVarAlgClosure K d HH Ω k a)))
    (B.map (algebraMap k (omitVarAlgClosure K d HH Ω k a))) (IntermediateField.val _) (fun j => rfl)
  have e : ∀ P : MvPolynomial (Fin (d + 1)) k,
      aeval (fun j => algebraMap HH Ω (u y j)) (P.map (algebraMap k (omitVarAlgClosure K d HH Ω k a))) =
        eval₂ (algebraMap k Ω) (fun j => algebraMap HH Ω (u y j)) P := by
    intro P
    rw [aeval_def, eval₂_map, ← IsScalarTower.algebraMap_eq]
  rw [e, e] at hf
  unfold scaledFormCoeffInComponentField
  rw [IntermediateField.coe_mul]
  change IntermediateField.val _ (rationalFunctionAtGenerators _ _ _ _) * IntermediateField.val _ (formCoeffInComponentField K d HH u M Ω k a w y) = _
  rw [hf]
  unfold formCoeffInComponentField
  rw [hg]
  simp only [hKH]

end AbsoluteGrothendieck.ResiduesAndForms.P.LocalResidues
