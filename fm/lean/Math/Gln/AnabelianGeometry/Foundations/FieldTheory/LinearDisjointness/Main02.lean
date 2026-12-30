import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.LinearDisjointness.GenericPointStep
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.LogarithmicDifferentialPTorsion.GenericPointsField

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem pointField_mono₂ {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    {F F' : IntermediateField K Ω} (h : F ≤ F') (V : C.CurvePlace₂) : C.ptF F V ≤ C.ptF F' V := by
  unfold Cv.ptF
  rw [IntermediateField.adjoin_le_iff]
  rintro x (hx | ⟨f, hf, hV, rfl⟩)
  · exact IntermediateField.subset_adjoin K _ (Or.inl (h hx))
  · exact IntermediateField.subset_adjoin K _ (Or.inr ⟨f, FL_le_FL_of_le₂ C h hf, hV, rfl⟩)

theorem le_pointField₄ {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    (F : IntermediateField K Ω) (V : C.CurvePlace₂) : F ≤ C.ptF F V :=
  fun _ hx => IntermediateField.subset_adjoin K _ (Or.inl hx)

theorem pointFieldsLinearlyDisjoint_of_ld_gv (hLD : PlaceDivisorFirstStatement) (hGv : GenericValuesStatement) : PointFieldsLinearlyDisjoint := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC T hJ hOK a hG l N B X₀ r hd hl L hCl h0 h1 halg P hP ι v
    hvL hli
  have hk0L : k0 K k Ω ≤ L := le_trans le_sup_left h0
  let E : Finset (Fin C.g) → IntermediateField K Ω := fun S =>
    (k0 K k Ω ⊔ T.fl (p • a)) ⊔ ⨆ j ∈ S, C.ptF (k0 K k Ω) (P j)
  have hk0E : ∀ S, k0 K k Ω ≤ E S := fun S => le_trans le_sup_left le_sup_left
  have key : ∀ S : Finset (Fin C.g), FreeOverSet (E S : Set Ω) v := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have h := (linearIndependent_iff_freeOverSet _ v).1 hli
      have hE : E ∅ ≤ k0 K k Ω ⊔ T.fl (p • a) :=
        sup_le le_rfl (iSup₂_le fun i hi => absurd hi (Finset.notMem_empty i))
      intro s c hc hs i hi
      exact h s c (fun i => hE (hc i)) hs i hi
    | insert j S hj ih =>
      have hsub : L ⊔ E S ≤ L ⊔ ⨆ (i : Fin C.g) (_ : i ≠ j), C.ptF L (P i) := by
        refine sup_le le_sup_left (sup_le (le_trans h0 le_sup_left) ?_)
        refine iSup₂_le fun i hi => le_sup_of_le_right ?_
        exact le_iSup₂_of_le (f := fun (i : Fin C.g) (_ : i ≠ j) => C.ptF L (P i)) i
          (fun h => hj (h ▸ hi)) (pointField_mono₂ C hk0L _)
      have hGp : C.IsGenericPointOver (L ⊔ E S) (P j) := Gp_antitone C hsub (hP j)
      have hst := freeOverSet_pointField_of_generic hLD hGv hp hU C hC.1 (E S) (L ⊔ E S) le_sup_right (P j) hGp v
        (fun i => (le_sup_left : L ≤ L ⊔ E S) (hvL i)) ih
      have hle : E (insert j S) ≤ C.ptF (E S) (P j) := by
        refine sup_le (le_trans le_sup_left (le_pointField₄ C _ _)) ?_
        refine iSup₂_le fun i hi => ?_
        rcases Finset.mem_insert.1 hi with rfl | hi
        · exact pointField_mono₂ C (hk0E S) _
        · refine le_trans ?_ (le_pointField₄ C _ _)
          exact le_sup_of_le_right (le_iSup₂_of_le (f := fun (i : Fin C.g) (_ : i ∈ S) =>
            C.ptF (k0 K k Ω) (P i)) i hi le_rfl)
      intro s c hc hs i hi
      exact hst s c (fun i => hle (hc i)) hs i hi
  rw [linearIndependent_iff_freeOverSet]
  have hM : ((k0 K k Ω ⊔ T.fl (p • a)) ⊔ ⨆ j, C.ptF (k0 K k Ω) (P j)) ≤ E Finset.univ := by
    refine sup_le le_sup_left (iSup_le fun j => le_sup_of_le_right ?_)
    exact le_iSup₂_of_le (f := fun (i : Fin C.g) (_ : i ∈ Finset.univ) => C.ptF (k0 K k Ω) (P i))
      j (Finset.mem_univ j) le_rfl
  intro s c hc hs i hi
  exact key Finset.univ s c (fun i => hM (hc i)) hs i hi

end PadicSections.G.Mv
