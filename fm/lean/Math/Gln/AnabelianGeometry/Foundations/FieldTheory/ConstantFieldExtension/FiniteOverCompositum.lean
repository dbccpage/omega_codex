import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantFieldExtension.CompositumFunctionField

noncomputable section

namespace PadicSections
namespace G

open HE

theorem finiteDimensional_over_compositum {K : Type} [Field K] (p : ℕ) (ka : Type) [Field ka] [Finite ka]
    [CharP ka p] (L : Subfield (Cl K)) (hL : ClosureConstantField (K := K) p ≤ L)
    (hKL : ∀ a : K, algebraMap K (Cl K) a ∈ L) (T : Set (Cl K)) (hTf : T.Finite)
    (hLeq : L = Subfield.closure (Set.range (algebraMap K (Cl K)) ∪
      (ClosureConstantField (K := K) p : Set (Cl K)) ∪ T)) :
    @FiniteDimensional (ConstantFieldCompositum₃ ka K) L _ _
      (Subfield.inclusion (functionFieldOverConstants_kkL p ka L hL hKL)).toAlgebra.toModule := by
  letI algFL : Algebra (ConstantFieldCompositum₃ ka K) L := (Subfield.inclusion (functionFieldOverConstants_kkL p ka L hL hKL)).toAlgebra
  have hKbKk := closureConstantField_compositum_second (K := K) p ka
  let S1 : Set L := {y | (y : Cl K) ∈ T}
  have hS1 : S1.Finite := hTf.preimage Subtype.val_injective.injOn
  have : Finite S1 := hS1.to_subtype
  have hint : ∀ y : L, IsIntegral (ConstantFieldCompositum₃ ka K) y := by
    intro y
    have hy : IsIntegral K (y : Cl K) :=
      (Algebra.IsAlgebraic.isAlgebraic (R := K) (y : Cl K)).isIntegral
    obtain ⟨P, hPm, hP⟩ := hy
    refine ⟨P.map (algebraMap K (ConstantFieldCompositum₃ ka K)), hPm.map _, ?_⟩
    apply Subtype.val_injective
    rw [Polynomial.eval₂_map]
    show L.subtype (P.eval₂ _ y) = L.subtype 0
    rw [Polynomial.hom_eval₂, map_zero]
    have e : L.subtype.comp ((algebraMap (ConstantFieldCompositum₃ ka K) L).comp (algebraMap K (ConstantFieldCompositum₃ ka K))) =
        algebraMap K (Cl K) := RingHom.ext fun c => rfl
    rw [e]
    exact hP
  let I : IntermediateField (ConstantFieldCompositum₃ ka K) L := IntermediateField.adjoin (ConstantFieldCompositum₃ ka K) S1
  have : FiniteDimensional (ConstantFieldCompositum₃ ka K) I :=
    IntermediateField.finiteDimensional_adjoin (fun y _ => hint y)
  have hI : I = ⊤ := by
    rw [eq_top_iff]
    intro y _
    let J : Subfield (Cl K) := I.toSubfield.map L.subtype
    have hLJ : L ≤ J := by
      conv_lhs => rw [hLeq]
      rw [Subfield.closure_le]
      rintro z ((⟨c, rfl⟩ | hz) | hz)
      · exact ⟨algebraMap (ConstantFieldCompositum₃ ka K) L (algebraMap K (ConstantFieldCompositum₃ ka K) c), I.algebraMap_mem _, rfl⟩
      · exact ⟨algebraMap (ConstantFieldCompositum₃ ka K) L ⟨z, hKbKk hz⟩, I.algebraMap_mem _, rfl⟩
      · have hzL : z ∈ L := by rw [hLeq]; exact Subfield.subset_closure (Or.inr hz)
        exact ⟨⟨z, hzL⟩, IntermediateField.subset_adjoin _ _ hz, rfl⟩
    obtain ⟨y', hy', hyy⟩ := hLJ y.2
    have e : y' = y := Subtype.ext hyy
    rw [← e]; exact hy'
  have : FiniteDimensional (ConstantFieldCompositum₃ ka K) (⊤ : IntermediateField (ConstantFieldCompositum₃ ka K) L) := hI ▸ inferInstance
  exact LinearEquiv.finiteDimensional IntermediateField.topEquiv.toLinearEquiv

end G
end PadicSections

end
