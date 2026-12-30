import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisDescent.UnramifiedStable
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.UnramifiedDescent.MaximalProLGalois
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerRelation.FrobeniusOnConstants
import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisDescent.CommutingStatements

namespace PadicSections
namespace G

theorem unramifiedOff_extension_normal {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K]
    (l : ℕ) (S : Finset (B.HPlace ka K)) : Normal K (hcM ka K l S) := by
  rw [IntermediateField.normal_iff_forall_map_le']
  intro σ
  have eq : hcM ka K l S = IntermediateField.adjoin K
      ((ConstantFieldCompositum₃ ka K : Set (AlgebraicClosure K)) ∪
        ⋃ E : {E : IntermediateField (ConstantFieldCompositum₃ ka K) (AlgebraicClosure K) //
          FiniteDimensional (ConstantFieldCompositum₃ ka K) E ∧ IsGalois (ConstantFieldCompositum₃ ka K) E ∧
            (∃ a : ℕ, Module.finrank (ConstantFieldCompositum₃ ka K) E = l ^ a) ∧ hcUnramOff ka K S E},
          (E.1 : Set (AlgebraicClosure K))) := by
    show (hcProL ka K l S).restrictScalars K = _
    rw [hcProL, IntermediateField.iSup_eq_adjoin, IntermediateField.restrictScalars_adjoin]
  conv_lhs => rw [eq]
  rw [IntermediateField.adjoin_map, IntermediateField.adjoin_le_iff]
  rintro _ ⟨x, hx, rfl⟩
  rcases hx with hx | hx
  · exact (IntermediateField.mem_restrictScalars _).2
      ((hcProL ka K l S).algebraMap_mem ⟨σ x, algEquiv_mem_constantExtension σ hx⟩)
  · obtain ⟨E, hxE⟩ := Set.mem_iUnion.1 hx
    exact (IntermediateField.mem_restrictScalars _).2 (aut_apply_mem_unramified_proL l S σ E.1 E.2 hxE)

theorem unramifiedOff_extension_isGalois {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K]
    (l : ℕ) (S : Finset (B.HPlace ka K)) : IsGalois K (hcM ka K l S) := by
  have hn := unramifiedOff_extension_normal (ka := ka) l S
  have hs0 := isSeparable_proL_extension (ka := ka) (K := K) l
  have hs : Algebra.IsSeparable K (hcM ka K l S) := by
    rw [← le_separableClosure_iff K (AlgebraicClosure K)] at hs0 ⊢
    intro x hx
    exact hs0 ((IntermediateField.mem_restrictScalars _).2
      (hcProL_le_proL ka K l S ((IntermediateField.mem_restrictScalars _).1 hx)))
  exact isGalois_iff.2 ⟨hs, hn⟩

theorem descentFrobeniusLiftExists_holds : DescentFrobeniusLiftExists := by
  intro p l ka₁ ka₂ K₁ K₂ _ _ _ _ _ _ _ _ S₁ S₂ g₁ g₂ al th h
  have hF : B.IsFunField ka₂ K₂ := h.1.2.2.2.2.2.2.2.1
  have := unramifiedOff_extension_isGalois (ka := ka₂) (K := K₂) l S₂
  obtain ⟨g, hg⟩ := exists_algEquiv_frobenius_on_constants (L := hcM ka₂ K₂ l S₂) hF.2.2
  refine ⟨g, fun x hx => ?_⟩
  obtain ⟨n, hn, hxn⟩ := hx
  rw [pow_one]
  apply hg
  refine ⟨n, hn, ?_⟩
  apply Subtype.ext
  push_cast
  exact hxn
