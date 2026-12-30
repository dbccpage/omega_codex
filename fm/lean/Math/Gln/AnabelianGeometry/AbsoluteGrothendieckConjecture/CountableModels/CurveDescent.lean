import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CountableModels.CountableSubfields
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.ConstantExtensionResidues
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DivisorClasses.Defs

namespace AbsoluteGrothendieck.CurveSpreadingOut.CountableModels₂
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurvePicardCorrespondences Polynomial IntermediateField
noncomputable section

theorem desc {k₀ k : Type} [Field k₀] [CharZero k₀] [Field k] [CharZero k] [Algebra k₀ k] (X : Cv k) {α : X.F}
    (hα : (RatFunc k)⟮α⟯ = ⊤) (hl : ∀ n : ℕ, (minpoly (RatFunc k) α).coeff n ∈ Set.range (constExt k₀ k)) :
    ∃ (X₀ : Cv k₀) (ι : X₀.F →+* X.F), IsConstExt k₀ k ι ∧ ι.fieldRange = Subfield.closure
      (algebraMap k X.F '' Set.range (algebraMap k₀ k) ∪ {algebraMap (RatFunc k) X.F RatFunc.X, α}) := by
  letI a1 : Algebra (RatFunc k₀) (RatFunc k) := (constExt k₀ k).toAlgebra
  letI a2 : Algebra (RatFunc k₀) X.F := ((algebraMap (RatFunc k) X.F).comp (constExt k₀ k)).toAlgebra
  haveI : IsScalarTower (RatFunc k₀) (RatFunc k) X.F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨d1, d2⟩ := desc0 (K₀ := RatFunc k₀) hα hl
  letI a3 : Algebra k₀ (RatFunc k₀)⟮α⟯ :=
    ((algebraMap (RatFunc k₀) (RatFunc k₀)⟮α⟯).comp (algebraMap k₀ (RatFunc k₀))).toAlgebra
  haveI a4 : IsScalarTower k₀ (RatFunc k₀) (RatFunc k₀)⟮α⟯ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have e1 : ∀ c : k₀, algebraMap (RatFunc k₀) X.F (algebraMap k₀ (RatFunc k₀) c) =
      algebraMap k X.F (algebraMap k₀ k c) := fun c => by
    rw [IsScalarTower.algebraMap_apply k (RatFunc k) X.F, ← ext_constExt_C]
    rfl
  have e2 : algebraMap (RatFunc k₀) X.F RatFunc.X = algebraMap (RatFunc k) X.F RatFunc.X := by
    rw [← constExtResidue_constExt_X (k := k₀) (k' := k)]
    rfl
  refine ⟨{ F := (RatFunc k₀)⟮α⟯ }, ((RatFunc k₀)⟮α⟯).toSubfield.subtype, ⟨fun _ => rfl, e1, d2⟩, ?_⟩
  refine (Subfield.fieldRange_subtype _).trans (le_antisymm ?_ (Subfield.closure_le.mpr ?_))
  · rw [adjoin_toSubfield, Subfield.closure_le]
    rintro _ (⟨g, rfl⟩ | rfl)
    · refine rat_mem (algebraMap (RatFunc k₀) X.F) _ (fun c => ?_) ?_ g
      · rw [e1]
        exact Subfield.subset_closure (Or.inl ⟨_, ⟨c, rfl⟩, rfl⟩)
      · rw [e2]
        exact Subfield.subset_closure (Or.inr (Or.inl rfl))
    · exact Subfield.subset_closure (Or.inr (Or.inr rfl))
  · rintro _ (⟨_, ⟨c, rfl⟩, rfl⟩ | rfl | rfl)
    · rw [← e1]
      exact ((RatFunc k₀)⟮α⟯).algebraMap_mem _
    · rw [← e2]
      exact ((RatFunc k₀)⟮α⟯).algebraMap_mem _
    · exact mem_adjoin_simple_self _ _

theorem model {k : Type} [Field k] [CharZero k] [IsAlgClosed k] (X : Cv k) {n : ℕ} (w : Fin n → X.F) (R : Set X.F)
    (hR : ∀ y : X.F, y ∈ Subfield.closure (Set.range (algebraMap k X.F) ∪ R)) :
    ∃ k₀ : Subfield k, Countable k₀ ∧ IsAlgClosed k₀ ∧ ∃ (X₀ : Cv k₀) (ι : X₀.F →+* X.F) (f : Fin n → X₀.F),
      IsConstExt k₀ k ι ∧ (∀ i : Fin n, ι (f i) = w i) ∧
      ∀ z : X₀.F, ι z ∈ Subfield.closure (algebraMap k X.F '' (k₀ : Set k) ∪ R) := by
  haveI : CharZero (RatFunc k) := algebraRat.charZero _
  obtain ⟨α, hα⟩ := Field.exists_primitive_element (RatFunc k) X.F
  obtain ⟨c1, h1, g1⟩ := cnt_c (algebraMap k (RatFunc k)) {RatFunc.X} (fun m : ℕ => (minpoly (RatFunc k) α).coeff m)
    (rat_mem (RingHom.id _) _ (fun c => Subfield.subset_closure (Or.inl ⟨c, rfl⟩))
      (Subfield.subset_closure (Or.inr rfl)))
  obtain ⟨c2, h2, g2⟩ := cnt_c (algebraMap k X.F) {algebraMap (RatFunc k) X.F RatFunc.X, α} w fun y => by
    have : (⊤ : IntermediateField (RatFunc k) X.F) ≤ (Subfield.closure (Set.range (algebraMap k X.F) ∪
        {algebraMap (RatFunc k) X.F RatFunc.X, α})).toIntermediateField (rat_mem _ _ (fun c =>
          Subfield.subset_closure (Or.inl ⟨c, IsScalarTower.algebraMap_apply k (RatFunc k) X.F c⟩))
          (Subfield.subset_closure (Or.inr (Or.inl rfl)))) := by
      rw [← hα, adjoin_simple_le_iff]
      exact Subfield.subset_closure (Or.inr (Or.inr rfl))
    exact this mem_top
  obtain ⟨c3, h3, g3⟩ := cnt_c (algebraMap k X.F) R ![algebraMap (RatFunc k) X.F RatFunc.X, α] hR
  obtain ⟨k₀, p1, p2, p3⟩ := ex_sub ((h1.union h2).union h3)
  have er : Set.range (algebraMap k₀ k) = (k₀ : Set k) := Subtype.range_coe
  obtain ⟨X₀, ι, q1, q2⟩ := desc (k₀ := k₀) X hα fun m => by
    have hle : Subfield.closure (algebraMap k (RatFunc k) '' (k₀ : Set k) ∪ {RatFunc.X}) ≤
        (constExt k₀ k).fieldRange := by
      rw [Subfield.closure_le]
      rintro _ (⟨c, hc, rfl⟩ | rfl)
      · exact ⟨_, ext_constExt_C k₀ k ⟨c, hc⟩⟩
      · exact ⟨_, constExtResidue_constExt_X⟩
    exact hle (g1 _ (fun x hx => p3 (Or.inl (Or.inl hx))) m)
  rw [er] at q2
  have hw : ∀ i : Fin n, w i ∈ ι.fieldRange := fun i => by
    rw [q2]
    exact g2 _ (fun x hx => p3 (Or.inl (Or.inr hx))) i
  choose f hf using hw
  refine ⟨k₀, p1, p2, X₀, ι, f, q1, hf, fun z => ?_⟩
  have hz : ι z ∈ ι.fieldRange := ⟨z, rfl⟩
  rw [q2] at hz
  refine Subfield.closure_le.mpr ?_ hz
  rintro y (hy | rfl | rfl)
  · exact Subfield.subset_closure (Or.inl hy)
  · exact g3 _ (fun x hx => p3 (Or.inr hx)) 0
  · exact g3 _ (fun x hx => p3 (Or.inr hx)) 1

end
end AbsoluteGrothendieck.CurveSpreadingOut.CountableModels₂
