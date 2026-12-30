import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.CuspidalityStatements
import Gln.Functoriality.Statements.AutomorphicForms.LocalGlobal.OperationDefs
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.ChangeOfField
import Gln.Functoriality.Statements.Assembly.LocalGlobal.WeilDeligneOperations
section
open LocalCorrespondence LocalCorrespondence.LF Matrix
noncomputable section
namespace WeilDeligneDictionary
theorem induction_unique_of_operations (O : Operations) : AutomorphicRepComparison.LocalInductionUnique := by
  intro x ι _ y e m n V V' U U' hV h h'
  obtain rfl := h.1
  obtain ⟨U0, h0⟩ := (O x).2.2.2.2.2.2 ι y e m V
  have h2 : WD.IsInd e V U' := by
    obtain ⟨a, j, b, c⟩ := h'
    choose X x1 x2 using hV
    refine ⟨a, fun i => j i * (X i).val, ?_, fun i => ⟨?_, fun w' w hw => ?_⟩⟩
    · rw [← b]
      refine iSup_congr fun i => iSup_congr fun w => ?_
      rw [← Matrix.mul_assoc, Matrix.mulVecLin_mul]
      exact LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 fun z =>
        ⟨(X i)⁻¹.val *ᵥ z, by simp [Matrix.mulVec_mulVec]⟩)
    · rw [← Matrix.mul_assoc, (c i).1, Matrix.mul_assoc, x1, Matrix.mul_assoc]
    · rw [← Matrix.mul_assoc, (c i).2 w' w hw, Matrix.mul_assoc, x2, Matrix.mul_assoc]
  obtain ⟨X, a1, a2⟩ := (h0 U).1 h
  obtain ⟨Y, b1, b2⟩ := (h0 U').1 h2
  have k : ∀ A A0 A' : Mat (∑ i, (e i).deg * m), A * X.val = X.val * A0 → A' * Y.val = Y.val * A0 →
      A' * (Y * X⁻¹).val = (Y * X⁻¹).val * A := fun A A0 A' p q => by
    have : A0 * X⁻¹.val = X⁻¹.val * A := by
      rw [← Matrix.one_mul A0, ← X.inv_mul, Matrix.mul_assoc _ _ A0, ← p]; simp [Matrix.mul_assoc]
    rw [Units.val_mul, ← Matrix.mul_assoc, q, Matrix.mul_assoc, this, Matrix.mul_assoc]
  exact ⟨Y * X⁻¹, k _ _ _ a1 b1, fun w => k _ _ _ (a2 w) (b2 w)⟩
theorem imEx (d : ModelNonempty) (o : ModelExtendsAlong) (f : ModelExtensionCompat) : AutomorphicRepComparison.ImEx := by
  intro x y e w'
  obtain ⟨M⟩ := d x
  obtain ⟨M', h⟩ := o x y e M
  obtain ⟨a, -, b⟩ := f x y e M M' 1 h
  have m : (M'.θ w' : CharactersWithLocalConditions.G) ∈ M.pt.W := by simpa using (a.memW WeilDeligneTheory.weil).1 (a.leW WeilDeligneTheory.weil (M'.θ w').2)
  exact ⟨M.θ.symm ⟨_, m⟩, (b _ _).2 (by simp)⟩
end WeilDeligneDictionary
end
end
section
namespace WeilDeligneDictionary
theorem indUnique : AutomorphicRepComparison.LocalInductionUnique := induction_unique_of_operations ops
theorem imExists : AutomorphicRepComparison.ImEx := imEx LocalCorrespondence.Fin0.modelNonempty_holds exists_model_extension Fin1.ovFact
end WeilDeligneDictionary
end
