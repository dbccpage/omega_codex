import Gln.ArtinConjecture.AllFields.GammaSpaces.HomotopyCategory.EilenbergMacLane
import Gln.ArtinConjecture.AllFields.GammaSpaces.StableCategory.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
open CategoryTheory Limits Simplicial Opposite AlgebraicTopology MonoidalCategory
noncomputable section
namespace ArtinAllFieldsProofs.StableLifting
open ArtinAllFields.GammaSpaceModel Pretriangulated

variable {p : ℕ} [Fact p.Prime] {I : Type} [SmallCategory I]

omit [Fact p.Prime] in
lemma chains_stableHull_isLE_zero (S : Stab p I) (X : I ⥤ GSp) :
    (S.ch.obj (S.ι.obj ((toHo p I).obj X))).IsLE 0 :=
  (S.connective _).2 ⟨X, ⟨Iso.refl _⟩⟩

theorem exists_lift_of_stab (S : Stab p I) {A B C E : I ⥤ GSp} {f : A ⟶ B} {g : A ⟶ C} {u : B ⟶ E} {v : C ⟶ E}
    [Mono f] (s : IsPushout f g u v)
    {Z : HomotopyCategoryOfSpectra p I} (b : Z ⟶ (toHo p I).obj B) (c : Z ⟶ (toHo p I).obj C) (h : b ≫ (toHo p I).map u = c ≫ (toHo p I).map v) :
    ∃ a, a ≫ (toHo p I).map f = b ∧ a ≫ (toHo p I).map g = c := by
  let ι := S.ι
  let H := toHo p I
  have hpush : ∀ (W : S.T) (_ : (S.ch.obj W).IsLE 0) (b' : ι.obj (H.obj B) ⟶ W) (c' : ι.obj (H.obj C) ⟶ W),
      ι.map (H.map f) ≫ b' = ι.map (H.map g) ≫ c' →
      ∃ e, ι.map (H.map u) ≫ e = b' ∧ ι.map (H.map v) ≫ e = c' := by
    intro W hW b' c' hbc
    obtain ⟨X, ⟨eX⟩⟩ := (S.connective W).1 hW
    obtain ⟨e0, h1, h2⟩ := exists_desc s (ι.preimage (b' ≫ eX.inv)) (ι.preimage (c' ≫ eX.inv))
      (ι.map_injective (by simp only [Functor.map_comp, Functor.map_preimage]; rw [reassoc_of% hbc]))
    refine ⟨ι.map e0 ≫ eX.hom, ?_, ?_⟩
    · rw [← Functor.map_comp_assoc, h1, Functor.map_preimage, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    · rw [← Functor.map_comp_assoc, h2, Functor.map_preimage, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  obtain ⟨P, q, δ, hT⟩ := distinguished_cocone_triangle (biprod.lift (ι.map (H.map f)) (ι.map (H.map g)))
  have hP : (S.ch.obj P).IsLE 0 := by
    have hA := chains_stableHull_isLE_zero S A
    have hB := chains_stableHull_isLE_zero S B
    have hC := chains_stableHull_isLE_zero S C
    have hBC : (S.ch.obj (ι.obj (H.obj B) ⊞ ι.obj (H.obj C))).IsLE 0 :=
      DerivedCategory.TStructure.t.isLE₂ _ (S.ch.map_distinguished _ (binaryBiproductTriangle_distinguished _ _)) 0 hB hC
    have hA1 : (S.ch.obj ((ι.obj (H.obj A))⟦(1 : ℤ)⟧)).IsLE 0 := by
      have : DerivedCategory.TStructure.t.IsLE ((S.ch.obj (ι.obj (H.obj A)))⟦(1 : ℤ)⟧) (-1) :=
        DerivedCategory.TStructure.t.isLE_shift _ 0 1 (-1)
      have : DerivedCategory.TStructure.t.IsLE ((S.ch.obj (ι.obj (H.obj A)))⟦(1 : ℤ)⟧) 0 :=
        DerivedCategory.TStructure.t.isLE_of_le _ (-1) 0
      exact DerivedCategory.TStructure.t.isLE_of_iso (X := (S.ch.obj (ι.obj (H.obj A)))⟦(1 : ℤ)⟧)
        ((S.ch.commShiftIso (1 : ℤ)).app _).symm 0
    exact DerivedCategory.TStructure.t.isLE₂ _ (S.ch.map_distinguished _ (rot_of_distTriang _ hT)) 0 hBC hA1
  have hq : ι.map (H.map f) ≫ (biprod.inl ≫ q) = ι.map (H.map g) ≫ (-(biprod.inr ≫ q)) := by
    have h0 : biprod.lift (ι.map (H.map f)) (ι.map (H.map g)) ≫ q = 0 := comp_distTriang_mor_zero₁₂ _ hT
    rw [biprod.lift_eq, Preadditive.add_comp, Category.assoc, Category.assoc] at h0
    rw [Preadditive.comp_neg, eq_neg_iff_add_eq_zero, h0]
  obtain ⟨e, he1, he2⟩ := hpush P hP _ _ hq
  let x : ι.obj Z ⟶ ι.obj (H.obj B) ⊞ ι.obj (H.obj C) := biprod.lift (ι.map b) (ι.map c)
  have hx : x ≫ q = 0 := by
    have hbc : ι.map b ≫ ι.map (H.map u) = ι.map c ≫ ι.map (H.map v) := by
      rw [← Functor.map_comp, h, Functor.map_comp]
    have hr : biprod.inr ≫ q = -(ι.map (H.map v) ≫ e) := by rw [he2, neg_neg]
    simp only [x, biprod.lift_eq, Preadditive.add_comp, Category.assoc]
    rw [← he1, hr, Preadditive.comp_neg, reassoc_of% hbc, add_neg_cancel]
  obtain ⟨a', ha'⟩ := Triangle.coyoneda_exact₂ _ hT x hx
  let a : ι.obj Z ⟶ ι.obj (H.obj A) := a'
  have ha : x = a ≫ biprod.lift (ι.map (H.map f)) (ι.map (H.map g)) := ha'
  refine ⟨ι.preimage a, ι.map_injective ?_, ι.map_injective ?_⟩
  · have h1 : x ≫ biprod.fst = (a ≫ biprod.lift (ι.map (H.map f)) (ι.map (H.map g))) ≫ biprod.fst := by rw [← ha]
    simp only [x, Category.assoc, biprod.lift_fst] at h1
    rw [Functor.map_comp, Functor.map_preimage]; exact h1.symm
  · have h1 : x ≫ biprod.snd = (a ≫ biprod.lift (ι.map (H.map f)) (ι.map (H.map g))) ≫ biprod.snd := by rw [← ha]
    simp only [x, Category.assoc, biprod.lift_snd] at h1
    rw [Functor.map_comp, Functor.map_preimage]; exact h1.symm

end ArtinAllFieldsProofs.StableLifting
