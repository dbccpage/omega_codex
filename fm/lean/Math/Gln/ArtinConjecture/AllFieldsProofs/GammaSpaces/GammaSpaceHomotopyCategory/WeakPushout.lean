import Gln.ArtinConjecture.AllFieldsProofs.GammaSpaces.GammaSpaceHomotopyCategory.LeftFractions
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.GammaSpaceWeakPushout
open ArtinAllFields ArtinAllFields.GammaSpaceModel CategoryTheory Limits Simplicial Opposite AlgebraicTopology MonoidalCategory

variable {p : ℕ} [Fact p.Prime] {I : Type} [SmallCategory I]

theorem exists_desc_of
    (hcyl : ∀ {X Y : I ⥤ GSp} (f : X ⟶ Y), ∃ (Z : I ⥤ GSp) (i : X ⟶ Z) (j : Y ⟶ Z) (r : Z ⟶ Y),
      Mono (coprod.desc i j) ∧ i ≫ r = f ∧ j ≫ r = 𝟙 Y ∧ ∀ a, IsEqv ℤ (r.app a))
    (hbrown : ∀ {X Y : I ⥤ GSp} (f g : X ⟶ Y), (toHo p I).map f = (toHo p I).map g →
      ∃ (C Z : I ⥤ GSp) (i j : X ⟶ C) (r : C ⟶ X) (s : Y ⟶ Z) (h : C ⟶ Z), Mono (coprod.desc i j) ∧ i ≫ r = 𝟙 X ∧
        j ≫ r = 𝟙 X ∧ stableHomologyEquivalences p I r ∧ stableHomologyEquivalences p I s ∧ Mono s ∧ i ≫ h = f ≫ s ∧ j ≫ h = g ≫ s)
    (hroof : ∀ {X Y : I ⥤ GSp} (φ : (toHo p I).obj X ⟶ (toHo p I).obj Y), ∃ (Z : I ⥤ GSp) (f : X ⟶ Z) (s : Y ⟶ Z),
      Mono (coprod.desc f s) ∧ stableHomologyEquivalences p I s ∧ φ ≫ (toHo p I).map s = (toHo p I).map f)
    [(stableHomologyEquivalences p I).HasTwoOutOfThreeProperty] [(stableHomologyEquivalences p I).ContainsIdentities]
    {A B C E : I ⥤ GSp} {f : A ⟶ B} {g : A ⟶ C} {u : B ⟶ E} {v : C ⟶ E} [Mono f] (s : IsPushout f g u v)
    {Z : HomotopyCategoryOfSpectra p I} (b : (toHo p I).obj B ⟶ Z) (c : (toHo p I).obj C ⟶ Z)
    (h : (toHo p I).map f ≫ b = (toHo p I).map g ≫ c) :
    ∃ e, (toHo p I).map u ≫ e = b ∧ (toHo p I).map v ≫ e = c := by
  obtain ⟨Z₀, rfl⟩ : ∃ Z₀ : I ⥤ GSp, (toHo p I).obj Z₀ = Z := ⟨Z.as.obj, rfl⟩
  have hinv : ∀ {X Y : I ⥤ GSp} (w : X ⟶ Y), stableHomologyEquivalences p I w → IsIso ((toHo p I).map w) :=
    fun w hw => MorphismProperty.Q_inverts (stableHomologyEquivalences p I) w hw
  obtain ⟨Zb, βb, sb, hmb, hsb, hb⟩ := hroof b
  obtain ⟨Zc, γc, sc, -, hsc, hc⟩ := hroof c
  have : Mono sb := mono_of_mono_desc βb sb hmb
  have hinr₁ : stableHomologyEquivalences p I (pushout.inr sb sc) := stableHomologyEquivalences_of_isPushout (IsPushout.of_hasPushout sb sc) hsb
  have ht : stableHomologyEquivalences p I (sb ≫ pushout.inl sb sc) := by
    rw [pushout.condition]; exact (stableHomologyEquivalences p I).comp_mem _ _ hsc hinr₁
  have hbt : b ≫ (toHo p I).map (sb ≫ pushout.inl sb sc) = (toHo p I).map (βb ≫ pushout.inl sb sc) := by
    rw [Functor.map_comp, reassoc_of% hb, Functor.map_comp]
  have hct : c ≫ (toHo p I).map (sb ≫ pushout.inl sb sc) = (toHo p I).map (γc ≫ pushout.inr sb sc) := by
    rw [pushout.condition, Functor.map_comp, reassoc_of% hc, Functor.map_comp]
  have hA : (toHo p I).map (f ≫ βb ≫ pushout.inl sb sc) = (toHo p I).map (g ≫ γc ≫ pushout.inr sb sc) := by
    rw [CategoryTheory.Functor.map_comp (toHo p I) f, CategoryTheory.Functor.map_comp (toHo p I) g, ← hbt, ← hct,
      ← Category.assoc, h, Category.assoc]
  obtain ⟨C', Z₂, i, j, r, s', H', hij, hir, hjr, hr, hs', -, hiH, hjH⟩ := hbrown _ _ hA
  have : Mono i := by
    have e : coprod.inl ≫ coprod.desc i j = i := coprod.inl_desc i j
    rw [← e]; exact mono_comp _ _
  have hi : stableHomologyEquivalences p I i := (stableHomologyEquivalences p I).of_postcomp _ _ hr (by rw [hir]; exact (stableHomologyEquivalences p I).id_mem A)
  have hPc : i ≫ r ≫ f = f ≫ 𝟙 B := by simp [reassoc_of% hir]
  let ρP : pushout i f ⟶ B := pushout.desc (r ≫ f) (𝟙 B) hPc
  have hQc : (j ≫ pushout.inl i f) ≫ ρP = f ≫ 𝟙 B := by
    simp only [ρP, Category.assoc, pushout.inl_desc, reassoc_of% hjr, Category.comp_id]
  let ρ : pushout (j ≫ pushout.inl i f) f ⟶ B := pushout.desc ρP (𝟙 B) hQc
  have hql : Mono (pushout.inl (j ≫ pushout.inl i f) f) :=
    Adhesive.mono_of_isPushout_of_mono_right (IsPushout.of_hasPushout (j ≫ pushout.inl i f) f)
  obtain ⟨Cyl, ι, κ, rB, hmι, hιr, -, hrB⟩ := hcyl ρ
  have hrBw : stableHomologyEquivalences p I rB := fun a => IsEqv.of_algebra ℤ (ZMod p) (hrB a)
  have : Mono ι := by
    have e : coprod.inl ≫ coprod.desc ι κ = ι := coprod.inl_desc ι κ
    rw [← e]; exact mono_comp _ _
  let m : pushout i f ⟶ Cyl := pushout.inl (j ≫ pushout.inl i f) f ≫ ι
  have : Mono m := mono_comp _ _
  let iB : B ⟶ Cyl := pushout.inr i f ≫ m
  let jB : B ⟶ Cyl := pushout.inr (j ≫ pushout.inl i f) f ≫ ι
  have hiB : iB ≫ rB = 𝟙 B := by
    simp only [iB, m, Category.assoc, hιr, ρ, pushout.inl_desc, ρP, pushout.inr_desc]
  have hjB : jB ≫ rB = 𝟙 B := by
    simp only [jB, Category.assoc, hιr, ρ, pushout.inr_desc]
  have hpr : stableHomologyEquivalences p I (pushout.inr i f) := stableHomologyEquivalences_of_isPushout (IsPushout.of_hasPushout i f) hi
  have hiBw : stableHomologyEquivalences p I iB := (stableHomologyEquivalences p I).of_postcomp _ _ hrBw (by rw [hiB]; exact (stableHomologyEquivalences p I).id_mem B)
  have hmw : stableHomologyEquivalences p I m := (stableHomologyEquivalences p I).of_precomp _ _ hpr hiBw
  have hQij : (toHo p I).map iB = (toHo p I).map jB := by
    have := hinv rB hrBw
    rw [← cancel_mono ((toHo p I).map rB), ← Functor.map_comp, ← Functor.map_comp, hiB, hjB]
  have hHc : i ≫ H' = f ≫ (βb ≫ pushout.inl sb sc) ≫ s' := by rw [hiH, Category.assoc]
  let Hx : pushout i f ⟶ Z₂ := pushout.desc H' ((βb ≫ pushout.inl sb sc) ≫ s') hHc
  have hn₂ : stableHomologyEquivalences p I (pushout.inr m Hx) := stableHomologyEquivalences_of_isPushout (IsPushout.of_hasPushout m Hx) hmw
  let t₃ := (sb ≫ pushout.inl sb sc) ≫ s' ≫ pushout.inr m Hx
  have ht₃ : stableHomologyEquivalences p I t₃ := (stableHomologyEquivalences p I).comp_mem _ _ ht ((stableHomologyEquivalences p I).comp_mem _ _ hs' hn₂)
  let β₃ : B ⟶ pushout m Hx := jB ≫ pushout.inl m Hx
  let γ₃ : C ⟶ pushout m Hx := (γc ≫ pushout.inr sb sc) ≫ s' ≫ pushout.inr m Hx
  have hstrict : f ≫ β₃ = g ≫ γ₃ := by
    have e1 : f ≫ jB = j ≫ pushout.inl i f ≫ m := by
      simp only [jB, m, ← Category.assoc, pushout.condition]
    have e2 : pushout.inl i f ≫ m ≫ pushout.inl m Hx = pushout.inl i f ≫ Hx ≫ pushout.inr m Hx := by
      rw [pushout.condition]
    simp only [β₃, γ₃, ← Category.assoc] at e1 ⊢
    rw [e1]
    simp only [Category.assoc] at e2 ⊢
    rw [e2, ← Category.assoc (pushout.inl i f) Hx, pushout.inl_desc, ← Category.assoc j H', hjH]
    simp only [Category.assoc]
  have hbβ : b ≫ (toHo p I).map t₃ = (toHo p I).map β₃ := by
    have e : (βb ≫ pushout.inl sb sc) ≫ s' ≫ pushout.inr m Hx = iB ≫ pushout.inl m Hx := by
      have e3 : pushout.inr i f ≫ Hx = (βb ≫ pushout.inl sb sc) ≫ s' := pushout.inr_desc _ _ _
      simp only [iB, Category.assoc]
      rw [pushout.condition (f := m) (g := Hx), ← Category.assoc (pushout.inr i f) Hx, e3]
      simp only [Category.assoc]
    have e4 : b ≫ (toHo p I).map t₃
        = (b ≫ (toHo p I).map (sb ≫ pushout.inl sb sc)) ≫ (toHo p I).map (s' ≫ pushout.inr m Hx) := by
      simp only [t₃, Functor.map_comp, Category.assoc]
    rw [e4, hbt, ← Functor.map_comp, e, Functor.map_comp, hQij, ← Functor.map_comp]
  have hcγ : c ≫ (toHo p I).map t₃ = (toHo p I).map γ₃ := by
    have e4 : c ≫ (toHo p I).map t₃
        = (c ≫ (toHo p I).map (sb ≫ pushout.inl sb sc)) ≫ (toHo p I).map (s' ≫ pushout.inr m Hx) := by
      simp only [t₃, Functor.map_comp, Category.assoc]
    rw [e4, hct, ← Functor.map_comp]
  have := hinv t₃ ht₃
  refine ⟨(toHo p I).map (s.desc β₃ γ₃ hstrict) ≫ inv ((toHo p I).map t₃), ?_, ?_⟩
  · rw [← Category.assoc, ← Functor.map_comp, s.inl_desc, ← hbβ, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  · rw [← Category.assoc, ← Functor.map_comp, s.inr_desc, ← hcγ, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

end ArtinAllFieldsProofs.GammaSpaceWeakPushout
