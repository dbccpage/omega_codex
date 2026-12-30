import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.PlaceDivisors
import Gln.AnabelianGeometry.Foundations.Curves.AutomorphismAction.ConstantFieldExtension
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.FunctionField
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerBaseChange.ConstantExtensionField
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.PlaceExtension
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.RiemannRochDimension
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.Uniformizer
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PlacesDegreeOne

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem functionFieldBaseExtension_holds : FunctionFieldBaseExtension := by
  intro p k Ω _ _ _ _hp hU Fk _ _ g hF hg hg1 v₀ κ₀ hκ
  have hk : IsAlgClosed k := hU.2.1.isAlgClosed
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  obtain ⟨F, _, _, _, _, _, _, hli, htop, lift, hlift⟩ := ConstantFieldExtensionLift.cons k Ω Fk
  have hc : ∀ c : k, algebraMap Ω F (algebraMap k Ω c) = algebraMap Fk F (algebraMap k Fk c) := by
    intro c; rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  obtain ⟨x, hx, hFF, -, -⟩ := constantExtension_isFunField_finrank_eq hc hli htop hF
  have hM : UltralimitFunctionField.IsModel k Ω Fk F := ⟨hk, hΩ, hF, hFF, htop, x, GenBCConsA.transc_map hli hx⟩
  obtain ⟨hex, hcases⟩ := place_extension_of_linearDisjoint hli hM
  choose e he using fun y => (hex y).exists
  have hC2 := finrank_and_genus_eq_of_constant_extension (k1 := k) (KK := Ω) (F1 := Fk) (F := F) hM e he
  have hLSp : ∀ D : B.HDiv k Fk, B.LSp (Finsupp.mapDomain e D) =
      Submodule.span Ω (algebraMap Fk F '' (B.LSp D : Set Fk)) := fun D =>
    le_antisymm (riemannRochSpace_mapDomain_le_span hM e he D) (span_image_le_riemannRochSpace_mapDomain hM e he D)
  let j : Fk →ₐ[k] F := IsScalarTower.toAlgHom k Fk F
  have hj : ∀ a, j a = algebraMap Fk F a := fun a => rfl
  let C : Cv k Ω := Cv.mk F j.fieldRange.toSubfield g (e v₀) (Finsupp.mapDomain e κ₀) lift
  have hF₀ : ∀ f : F, f ∈ C.F₀ ↔ ∃ a, algebraMap Fk F a = f := fun f => AlgHom.mem_fieldRange
  have hFL : C.FunctionSubfieldOver ⊥ = C.F₀ := by
    apply le_antisymm
    · refine Subfield.closure_le.2 (Set.union_subset (fun _ h => h) ?_)
      rintro _ ⟨a, ha, rfl⟩
      obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.1 ha
      exact (hF₀ _).2 ⟨algebraMap k Fk c, (hc c).symm⟩
    · exact fun z hz => Subfield.subset_closure (Or.inl hz)
  have hPt : ∀ V : C.CurvePlace₂, C.IsRationalPointOver ⊥ V ↔ V ∈ Set.range e := by
    intro V
    constructor
    · rintro ⟨⟨t, ht, hu⟩, -⟩
      rw [hFL] at ht
      obtain ⟨s, rfl⟩ := (hF₀ t).1 ht
      rcases hcases V with hoff | ⟨y, hy⟩
      · exfalso
        have hs0 : s ≠ 0 := by
          rintro rfl
          exact B.Voc_unif_ne_zero V hu (by simp)
        have h1 : V.1.valuation (algebraMap Fk F s) = 1 :=
          valuation_eq_one_of_mem_of_inv_mem₄ V.1 ((map_ne_zero _).2 hs0) (hoff s) (by rw [← map_inv₀]; exact hoff s⁻¹)
        have := hu.1
        rw [h1] at this
        exact lt_irrefl _ this
      · exact ⟨y, (hex y).unique (he y) hy⟩
    · rintro ⟨y, rfl⟩
      refine ⟨?_, ?_⟩
      · obtain ⟨π, hπ⟩ := (PadicSections.V.CBaseT_base k Fk hF).2.1 y
        exact ⟨algebraMap Fk F π, hFL ▸ (hF₀ _).2 ⟨π, rfl⟩, isUnif_algebraMap hF htop y (e y) (he y) hπ⟩
      · intro f hf hfV
        rw [hFL] at hf
        obtain ⟨a, rfl⟩ := (hF₀ f).1 hf
        have ha : a ∈ y.1 := by
          rw [← he y]; exact hfV
        obtain ⟨c, hc'⟩ := PadicSections.V.CPDeg1_value hF y ha
        refine ⟨algebraMap k Ω c, IntermediateField.algebraMap_mem _ c, ?_⟩
        rw [hc, ← map_sub]
        exact valuation_algebraMap_lt_one y (e y) (he y) hc'
  have hdeg : ∀ D : B.HDiv k Fk, B.HDiv.deg (Finsupp.mapDomain e D) = D.deg :=
    deg_mapDomain_of_deg_eq_one e (PadicSections.V.CBaseT_base k Fk hF).2.2.2.2.2.1 (PadicSections.V.CBaseT_base Ω F hFF).2.2.2.2.2.1
  have hsub : ∀ D : B.HDiv k Fk, algebraMap Fk F '' (B.LSp D : Set Fk) ⊆
      (B.LSp (Finsupp.mapDomain e D) : Set F) ∩ C.F₀ := by
    rintro D _ ⟨f, hf, rfl⟩
    refine ⟨?_, (hF₀ _).2 ⟨f, rfl⟩⟩
    rw [hLSp]
    exact Submodule.subset_span ⟨f, hf, rfl⟩
  refine ⟨C, j, e, ?_, rfl, rfl, rfl, rfl, ?_, hPt, ?_, ?_⟩
  · refine ⟨hFF, (hC2.2 g).1 hg, hg1, fun c => (hF₀ _).2 ⟨algebraMap k Fk c, ?_⟩, ?_, ?_, ?_,
      (hPt _).2 ⟨v₀, rfl⟩, ?_, ?_, ?_⟩
    · rw [← IsScalarTower.algebraMap_apply]
    · rw [eq_top_iff]
      intro z _
      have hz : z ∈ (IntermediateField.adjoin Ω (Set.range (algebraMap Fk F))).toSubfield := by
        rw [htop]; trivial
      rw [IntermediateField.adjoin_toSubfield] at hz
      refine Subfield.closure_mono ?_ hz
      rintro _ (⟨a, rfl⟩ | ⟨b, rfl⟩)
      · exact Or.inr ⟨a, trivial, rfl⟩
      · exact Or.inl ((hF₀ _).2 ⟨b, rfl⟩)
    · intro n y hy hyli
      choose z hz using fun i => (hF₀ _).1 (hy i)
      have hyz : y = fun i => algebraMap Fk F (z i) := funext fun i => (hz i).symm
      subst hyz
      refine hli (Fin n) z ?_
      exact (show LinearIndependent k (j.toLinearMap ∘ z) from hyli).of_comp
    · intro σ
      refine ⟨(hlift σ).1, fun f hf => ?_⟩
      obtain ⟨a, rfl⟩ := (hF₀ f).1 hf
      exact (hlift σ).2 a
    · intro V hV
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hV)
      exact (hPt _).2 ⟨v, rfl⟩
    · show B.HDiv.deg (Finsupp.mapDomain e κ₀) = _
      rw [hdeg, hκ]
    · intro N
      have hm : C.nInf N = Finsupp.mapDomain e ((N : ℤ) • Finsupp.single v₀ 1) := by
        rw [Finsupp.mapDomain_smul, Finsupp.mapDomain_single]; rfl
      rw [hm]
      apply le_antisymm
      · conv_lhs => rw [hLSp]
        exact Submodule.span_mono (hsub _)
      · exact Submodule.span_le.2 Set.inter_subset_left
  · intro v V
    constructor
    · rintro rfl; exact he v
    · intro h; exact (hex v).unique h (he v)
  · intro v t ht
    exact isUnif_algebraMap hF htop v (e v) (he v) ht
  · intro D
    exact hLSp D

end PadicSections.G.ThetaVarieties
