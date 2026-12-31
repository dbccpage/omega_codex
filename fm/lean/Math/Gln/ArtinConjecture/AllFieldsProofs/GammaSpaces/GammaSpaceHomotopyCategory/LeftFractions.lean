import Gln.ArtinConjecture.AllFields.GammaSpaces.StableHomology.Properties
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.GammaSpaceWeakPushout
open ArtinAllFields ArtinAllFields.GammaSpaceModel CategoryTheory Limits Simplicial Opposite AlgebraicTopology MonoidalCategory

variable {p : ℕ} [Fact p.Prime] {I : Type} [SmallCategory I]

omit [Fact p.Prime] in
theorem stableHomologyEquivalences_of_isPushout {A B C E : I ⥤ GSp} {f : A ⟶ B} {g : A ⟶ C} {u : B ⟶ E} {v : C ⟶ E} [Mono f]
    (s : IsPushout f g u v) (hf : stableHomologyEquivalences p I f) : stableHomologyEquivalences p I v := by
  intro i
  have hs : IsPushout (f.app i) (g.app i) (u.app i) (v.app i) := s.map ((evaluation I GSp).obj i)
  exact ((isEqv_pushout (ZMod p) hs).1).1 (hf i)

theorem mono_of_mono_desc {X Y Z : I ⥤ GSp} (f : X ⟶ Z) (s : Y ⟶ Z) (h : Mono (coprod.desc f s)) : Mono s := by
  have e : coprod.inr ≫ coprod.desc f s = s := coprod.inr_desc f s
  rw [← e]
  exact mono_comp _ _

theorem exists_monic_roof_of_weak_roof
    (hcyl : ∀ {X Y : I ⥤ GSp} (f : X ⟶ Y), ∃ (Z : I ⥤ GSp) (i : X ⟶ Z) (j : Y ⟶ Z) (r : Z ⟶ Y),
      Mono (coprod.desc i j) ∧ i ≫ r = f ∧ j ≫ r = 𝟙 Y ∧ ∀ a, IsEqv ℤ (r.app a))
    [(stableHomologyEquivalences p I).HasTwoOutOfThreeProperty]
    {X Y : I ⥤ GSp} (φ : (toHo p I).obj X ⟶ (toHo p I).obj Y) {Z : I ⥤ GSp} (f : X ⟶ Z) (s : Y ⟶ Z)
    (hs : stableHomologyEquivalences p I s) (h : φ ≫ (toHo p I).map s = (toHo p I).map f) :
    ∃ (Z : I ⥤ GSp) (f : X ⟶ Z) (s : Y ⟶ Z),
      Mono (coprod.desc f s) ∧ stableHomologyEquivalences p I s ∧ φ ≫ (toHo p I).map s = (toHo p I).map f := by
  obtain ⟨W, i, j, r, hm, hir, -, hr⟩ := hcyl (coprod.desc f s)
  have hrw : stableHomologyEquivalences p I r := fun a => IsEqv.of_algebra ℤ (ZMod p) (hr a)
  refine ⟨W, coprod.inl ≫ i, coprod.inr ≫ i, ?_, ?_, ?_⟩
  · have e : coprod.desc (coprod.inl ≫ i) (coprod.inr ≫ i) = coprod.inl ≫ coprod.desc i j := by
      apply coprod.hom_ext
      · rw [coprod.inl_desc, coprod.inl_desc]
      · rw [coprod.inr_desc, coprod.inl_desc]
    rw [e]
    exact mono_comp _ _
  · have e : (coprod.inr ≫ i) ≫ r = s := by rw [Category.assoc, hir]; exact coprod.inr_desc f s
    exact (stableHomologyEquivalences p I).of_postcomp _ _ hrw (e ▸ hs)
  · have : IsIso ((toHo p I).map r) := MorphismProperty.Q_inverts (stableHomologyEquivalences p I) r hrw
    rw [← cancel_mono ((toHo p I).map r)]
    simp only [Category.assoc, ← Functor.map_comp, hir, coprod.inr_desc, coprod.inl_desc]
    exact h

omit [Fact p.Prime] in
theorem exists_roof_comp [(stableHomologyEquivalences p I).HasTwoOutOfThreeProperty]
    {A B C : I ⥤ GSp} (φ : (toHo p I).obj A ⟶ (toHo p I).obj B) (ψ : (toHo p I).obj B ⟶ (toHo p I).obj C)
    {Z₁ : I ⥤ GSp} (f₁ : A ⟶ Z₁) (s₁ : B ⟶ Z₁) (hm₁ : Mono (coprod.desc f₁ s₁)) (hs₁ : stableHomologyEquivalences p I s₁)
    (h₁ : φ ≫ (toHo p I).map s₁ = (toHo p I).map f₁)
    {Z₂ : I ⥤ GSp} (f₂ : B ⟶ Z₂) (s₂ : C ⟶ Z₂) (hs₂ : stableHomologyEquivalences p I s₂)
    (h₂ : ψ ≫ (toHo p I).map s₂ = (toHo p I).map f₂) :
    ∃ (Z : I ⥤ GSp) (f : A ⟶ Z) (s : C ⟶ Z), stableHomologyEquivalences p I s ∧ (φ ≫ ψ) ≫ (toHo p I).map s = (toHo p I).map f := by
  have : Mono s₁ := mono_of_mono_desc f₁ s₁ hm₁
  have hpo : IsPushout s₁ f₂ (pushout.inl s₁ f₂) (pushout.inr s₁ f₂) := IsPushout.of_hasPushout s₁ f₂
  have hv : stableHomologyEquivalences p I (pushout.inr s₁ f₂) := stableHomologyEquivalences_of_isPushout hpo hs₁
  refine ⟨pushout s₁ f₂, f₁ ≫ pushout.inl s₁ f₂, s₂ ≫ pushout.inr s₁ f₂, (stableHomologyEquivalences p I).comp_mem _ _ hs₂ hv, ?_⟩
  have e : (toHo p I).map f₂ ≫ (toHo p I).map (pushout.inr s₁ f₂)
      = (toHo p I).map s₁ ≫ (toHo p I).map (pushout.inl s₁ f₂) := by
    rw [← Functor.map_comp, ← Functor.map_comp, pushout.condition]
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, reassoc_of% h₂, e, reassoc_of% h₁]

theorem exists_monic_roof
    (hcyl : ∀ {X Y : I ⥤ GSp} (f : X ⟶ Y), ∃ (Z : I ⥤ GSp) (i : X ⟶ Z) (j : Y ⟶ Z) (r : Z ⟶ Y),
      Mono (coprod.desc i j) ∧ i ≫ r = f ∧ j ≫ r = 𝟙 Y ∧ ∀ a, IsEqv ℤ (r.app a))
    [(stableHomologyEquivalences p I).HasTwoOutOfThreeProperty] [(stableHomologyEquivalences p I).ContainsIdentities]
    {X Y : I ⥤ GSp} (φ : (toHo p I).obj X ⟶ (toHo p I).obj Y) :
    ∃ (Z : I ⥤ GSp) (f : X ⟶ Z) (s : Y ⟶ Z),
      Mono (coprod.desc f s) ∧ stableHomologyEquivalences p I s ∧ φ ≫ (toHo p I).map s = (toHo p I).map f := by
  let P : MorphismProperty (HomotopyCategoryOfSpectra p I) := fun X' Y' ψ =>
    ∃ (Z : I ⥤ GSp) (f : X'.as.obj ⟶ Z) (s : Y'.as.obj ⟶ Z),
      Mono (coprod.desc f s) ∧ stableHomologyEquivalences p I s ∧ ψ ≫ (toHo p I).map s = (toHo p I).map f
  have : P.IsStableUnderComposition := ⟨fun φ ψ hφ hψ => by
    obtain ⟨Z₁, f₁, s₁, hm₁, hs₁, h₁⟩ := hφ
    obtain ⟨Z₂, f₂, s₂, -, hs₂, h₂⟩ := hψ
    obtain ⟨Z, f, s, hs, h⟩ := exists_roof_comp φ ψ f₁ s₁ hm₁ hs₁ h₁ f₂ s₂ hs₂ h₂
    exact exists_monic_roof_of_weak_roof hcyl (φ ≫ ψ) f s hs h⟩
  have hP := Localization.Construction.morphismProperty_eq_top P
    (fun X Y f => exists_monic_roof_of_weak_roof hcyl ((toHo p I).map f) f (𝟙 Y) ((stableHomologyEquivalences p I).id_mem Y) (by simp))
    (fun X Y w hw => exists_monic_roof_of_weak_roof hcyl (Localization.Construction.wInv w hw) (𝟙 Y) w hw
      (by rw [CategoryTheory.Functor.map_id]; exact (Localization.Construction.wIso w hw).inv_hom_id))
  have hφ : P φ := by rw [hP]; exact MorphismProperty.top_apply φ
  exact hφ

end ArtinAllFieldsProofs.GammaSpaceWeakPushout
