import Mathlib
import Gln.AlgebraicGeometry.Resolution.ForMathlib.CoprodBaseChange

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace Hironaka

private def pairFam (X₁ X₂ : Scheme.{u}) : ULift.{u} Bool → Scheme.{u} :=
  fun i => cond i.down X₁ X₂

private def pairMap {X₁ X₂ Y₁ Y₂ : Scheme.{u}} (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) :
    ∀ i, pairFam X₁ X₂ i ⟶ pairFam Y₁ Y₂ i
  | ⟨true⟩ => f₁
  | ⟨false⟩ => f₂

private def pairDesc {X₁ X₂ Y : Scheme.{u}} (f₁ : X₁ ⟶ Y) (f₂ : X₂ ⟶ Y) :
    ∀ i, pairFam X₁ X₂ i ⟶ Y
  | ⟨true⟩ => f₁
  | ⟨false⟩ => f₂

private noncomputable def pairInl (X₁ X₂ : Scheme.{u}) : X₁ ⟶ ∐ pairFam X₁ X₂ :=
  Limits.Sigma.ι (pairFam X₁ X₂) ⟨true⟩

private noncomputable def pairInr (X₁ X₂ : Scheme.{u}) : X₂ ⟶ ∐ pairFam X₁ X₂ :=
  Limits.Sigma.ι (pairFam X₁ X₂) ⟨false⟩

private theorem pairInl_comp_desc {X₁ X₂ Y : Scheme.{u}} (f₁ : X₁ ⟶ Y) (f₂ : X₂ ⟶ Y) :
    pairInl X₁ X₂ ≫ Limits.Sigma.desc (pairDesc f₁ f₂) = f₁ :=
  Limits.Sigma.ι_desc (pairDesc f₁ f₂) ⟨true⟩

private theorem pairInr_comp_desc {X₁ X₂ Y : Scheme.{u}} (f₁ : X₁ ⟶ Y) (f₂ : X₂ ⟶ Y) :
    pairInr X₁ X₂ ≫ Limits.Sigma.desc (pairDesc f₁ f₂) = f₂ :=
  Limits.Sigma.ι_desc (pairDesc f₁ f₂) ⟨false⟩

private theorem pairInl_comp_map {X₁ X₂ P₁ P₂ : Scheme.{u}} (a₁ : P₁ ⟶ X₁) (a₂ : P₂ ⟶ X₂) :
    pairInl P₁ P₂ ≫ Limits.Sigma.map (pairMap a₁ a₂) = a₁ ≫ pairInl X₁ X₂ :=
  Limits.Sigma.ι_map (pairMap a₁ a₂) ⟨true⟩

private theorem pairInr_comp_map {X₁ X₂ P₁ P₂ : Scheme.{u}} (a₁ : P₁ ⟶ X₁) (a₂ : P₂ ⟶ X₂) :
    pairInr P₁ P₂ ≫ Limits.Sigma.map (pairMap a₁ a₂) = a₂ ≫ pairInr X₁ X₂ :=
  Limits.Sigma.ι_map (pairMap a₁ a₂) ⟨false⟩

private theorem sigmaPair_hom_ext {X₁ X₂ Z : Scheme.{u}} (f g : (∐ pairFam X₁ X₂) ⟶ Z)
    (ht : pairInl X₁ X₂ ≫ f = pairInl X₁ X₂ ≫ g)
    (hf : pairInr X₁ X₂ ≫ f = pairInr X₁ X₂ ≫ g) : f = g := by
  apply Limits.Sigma.hom_ext
  rintro ⟨(_ | _)⟩
  · exact hf
  · exact ht

private noncomputable def pairCoprodIso (X₁ X₂ : Scheme.{u}) : (X₁ ⨿ X₂) ≅ ∐ pairFam X₁ X₂ where
  hom := coprod.desc (pairInl X₁ X₂) (pairInr X₁ X₂)
  inv := Limits.Sigma.desc (pairDesc (coprod.inl : X₁ ⟶ X₁ ⨿ X₂) (coprod.inr : X₂ ⟶ X₁ ⨿ X₂))
  hom_inv_id := by
    apply coprod.hom_ext
    · rw [coprod.inl_desc_assoc, pairInl_comp_desc, Category.comp_id]
    · rw [coprod.inr_desc_assoc, pairInr_comp_desc, Category.comp_id]
  inv_hom_id := by
    apply sigmaPair_hom_ext
    · rw [← Category.assoc, pairInl_comp_desc, coprod.inl_desc, Category.comp_id]
    · rw [← Category.assoc, pairInr_comp_desc, coprod.inr_desc, Category.comp_id]

private theorem pairCoprodIso_hom (X₁ X₂ : Scheme.{u}) :
    (pairCoprodIso X₁ X₂).hom = coprod.desc (pairInl X₁ X₂) (pairInr X₁ X₂) := rfl

private noncomputable def coprodInitialIsoRight (P : Scheme.{u}) : P ≅ P ⨿ (⊥_ Scheme.{u}) where
  hom := coprod.inl
  inv := coprod.desc (𝟙 P) (initial.to P)
  hom_inv_id := coprod.inl_desc (𝟙 P) (initial.to P)
  inv_hom_id := by
    apply coprod.hom_ext
    · rw [← Category.assoc, coprod.inl_desc, Category.id_comp, Category.comp_id]
    · exact initial.hom_ext _ _

private theorem coprodInitialIsoRight_hom (P : Scheme.{u}) :
    (coprodInitialIsoRight P).hom = (coprod.inl : P ⟶ P ⨿ (⊥_ Scheme.{u})) := rfl

private noncomputable def coprodInitialIsoLeft (P : Scheme.{u}) : P ≅ (⊥_ Scheme.{u}) ⨿ P where
  hom := coprod.inr
  inv := coprod.desc (initial.to P) (𝟙 P)
  hom_inv_id := coprod.inr_desc (initial.to P) (𝟙 P)
  inv_hom_id := by
    apply coprod.hom_ext
    · exact initial.hom_ext _ _
    · rw [← Category.assoc, coprod.inr_desc, Category.id_comp, Category.comp_id]

private theorem coprodInitialIsoLeft_hom (P : Scheme.{u}) :
    (coprodInitialIsoLeft P).hom = (coprod.inr : P ⟶ (⊥_ Scheme.{u}) ⨿ P) := rfl

private noncomputable def isInitialOfEmpty {X : Scheme.{u}} (h : IsEmpty X) : IsInitial X := by
  haveI := h
  exact isInitialOfIsEmpty

private theorem isPullback_transport {P X Y Z P' X' : Scheme.{u}}
    {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    {fst' : P' ⟶ X'} {snd' : P' ⟶ Y} {f' : X' ⟶ Z}
    (h : IsPullback fst snd f g) (eP : P' ≅ P) (eX : X' ≅ X)
    (h1 : fst' ≫ eX.hom = eP.hom ≫ fst) (h2 : eX.hom ≫ f = f')
    (h3 : eP.hom ≫ snd = snd') : IsPullback fst' snd' f' g := by
  have sq2 : CommSq eX.inv f f' (𝟙 Z) := by
    refine ⟨?_⟩
    rw [← h2, Iso.inv_hom_id_assoc, Category.comp_id]
  have hX : IsPullback eX.inv f f' (𝟙 Z) := IsPullback.of_horiz_isIso sq2
  have step1 := h.paste_horiz hX
  have sq1 : CommSq eP.hom (eP.hom ≫ snd) snd (𝟙 Y) := by
    refine ⟨?_⟩
    rw [Category.comp_id]
  have hP : IsPullback eP.hom (eP.hom ≫ snd) snd (𝟙 Y) := IsPullback.of_horiz_isIso sq1
  have step2 := hP.paste_horiz step1
  have hfst : fst' = eP.hom ≫ fst ≫ eX.inv := by
    rw [← Category.assoc, ← h1, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [hfst, ← h3]
  simpa using step2

theorem isPullback_coprodMap_coprodDesc {X₁ X₂ P₁ P₂ Y Y' : Scheme.{u}}
    (a₁ : P₁ ⟶ X₁) (a₂ : P₂ ⟶ X₂) (b₁ : P₁ ⟶ Y') (b₂ : P₂ ⟶ Y')
    (f₁ : X₁ ⟶ Y) (f₂ : X₂ ⟶ Y) (u : Y' ⟶ Y)
    (h₁ : IsPullback a₁ b₁ f₁ u) (h₂ : IsPullback a₂ b₂ f₂ u) :
    IsPullback (coprod.map a₁ a₂) (coprod.desc b₁ b₂) (coprod.desc f₁ f₂) u := by
  have hsq : ∀ i : ULift.{u} Bool,
      IsPullback (pairMap a₁ a₂ i) (pairDesc b₁ b₂ i) (pairDesc f₁ f₂ i) u := by
    rintro ⟨(_ | _)⟩
    · exact h₂
    · exact h₁
  have key := isPullback_sigmaMap_sigmaDesc u (pairFam X₁ X₂) (pairFam P₁ P₂)
      (pairMap a₁ a₂) (pairDesc b₁ b₂) (pairDesc f₁ f₂) hsq
  have E1 : coprod.map a₁ a₂ ≫ (pairCoprodIso X₁ X₂).hom
      = (pairCoprodIso P₁ P₂).hom ≫ Limits.Sigma.map (pairMap a₁ a₂) := by
    simp only [pairCoprodIso_hom]
    apply coprod.hom_ext
    · rw [coprod.inl_map_assoc, coprod.inl_desc, coprod.inl_desc_assoc, pairInl_comp_map]
    · rw [coprod.inr_map_assoc, coprod.inr_desc, coprod.inr_desc_assoc, pairInr_comp_map]
  have E2 : (pairCoprodIso X₁ X₂).hom ≫ Limits.Sigma.desc (pairDesc f₁ f₂)
      = coprod.desc f₁ f₂ := by
    simp only [pairCoprodIso_hom]
    apply coprod.hom_ext
    · rw [coprod.inl_desc_assoc, pairInl_comp_desc, coprod.inl_desc]
    · rw [coprod.inr_desc_assoc, pairInr_comp_desc, coprod.inr_desc]
  have E3 : (pairCoprodIso P₁ P₂).hom ≫ Limits.Sigma.desc (pairDesc b₁ b₂)
      = coprod.desc b₁ b₂ := by
    simp only [pairCoprodIso_hom]
    apply coprod.hom_ext
    · rw [coprod.inl_desc_assoc, pairInl_comp_desc, coprod.inl_desc]
    · rw [coprod.inr_desc_assoc, pairInr_comp_desc, coprod.inr_desc]
  exact isPullback_transport key (pairCoprodIso P₁ P₂) (pairCoprodIso X₁ X₂) E1 E2 E3

theorem isPullback_coprodDesc_coprodMap {X₁ X₂ P₁ P₂ Y Y' : Scheme.{u}}
    (a₁ : P₁ ⟶ X₁) (a₂ : P₂ ⟶ X₂) (b₁ : P₁ ⟶ Y') (b₂ : P₂ ⟶ Y')
    (f₁ : X₁ ⟶ Y) (f₂ : X₂ ⟶ Y) (u : Y' ⟶ Y)
    (h₁ : IsPullback a₁ b₁ f₁ u) (h₂ : IsPullback a₂ b₂ f₂ u) :
    IsPullback (coprod.desc b₁ b₂) (coprod.map a₁ a₂) u (coprod.desc f₁ f₂) :=
  (isPullback_coprodMap_coprodDesc a₁ a₂ b₁ b₂ f₁ f₂ u h₁ h₂).flip

theorem isPullback_initial_of_isEmpty {X Y Y' : Scheme.{u}} (f : X ⟶ Y) (u : Y' ⟶ Y)
    (h : ∀ (P : Scheme.{u}) (a : P ⟶ X) (b : P ⟶ Y'), a ≫ f = b ≫ u → IsEmpty P) :
    IsPullback (initial.to X) (initial.to Y') f u := by
  have hw : CommSq (initial.to X) (initial.to Y') f u := ⟨initial.hom_ext _ _⟩
  refine IsPullback.of_isLimit' hw (PullbackCone.isLimitAux' _ (fun s => ?_))
  have hinit : IsInitial s.pt := isInitialOfEmpty (h s.pt s.fst s.snd s.condition)
  refine ⟨hinit.to _, hinit.hom_ext _ _, hinit.hom_ext _ _, ?_⟩
  intro m _ _
  exact hinit.hom_ext _ _

theorem isPullback_comp_inl_coprodDesc {P X Y Y' F : Scheme.{u}}
    (a : P ⟶ X) (b : P ⟶ Y') (q : X ⟶ Y) (u : Y' ⟶ Y) (r : F ⟶ Y)
    (hsq : IsPullback a b q u)
    (hF : ∀ (Q : Scheme.{u}) (c : Q ⟶ F) (d : Q ⟶ Y'), c ≫ r = d ≫ u → IsEmpty Q) :
    IsPullback (a ≫ coprod.inl) b (coprod.desc q r) u := by
  have hFpb : IsPullback (initial.to F) (initial.to Y') r u :=
    isPullback_initial_of_isEmpty r u hF
  have key := isPullback_coprodMap_coprodDesc a (initial.to F) b (initial.to Y') q r u hsq hFpb
  have E1 : (a ≫ coprod.inl) ≫ (Iso.refl (X ⨿ F)).hom
      = (coprodInitialIsoRight P).hom ≫ coprod.map a (initial.to F) := by
    rw [Iso.refl_hom, Category.comp_id, coprodInitialIsoRight_hom, coprod.inl_map]
  have E2 : (Iso.refl (X ⨿ F)).hom ≫ coprod.desc q r = coprod.desc q r := by
    rw [Iso.refl_hom, Category.id_comp]
  have E3 : (coprodInitialIsoRight P).hom ≫ coprod.desc b (initial.to Y') = b := by
    rw [coprodInitialIsoRight_hom, coprod.inl_desc]
  exact isPullback_transport key (coprodInitialIsoRight P) (Iso.refl (X ⨿ F)) E1 E2 E3

theorem isPullback_comp_inr_coprodDesc {P X Y Y' F : Scheme.{u}}
    (a : P ⟶ X) (b : P ⟶ Y') (q : X ⟶ Y) (u : Y' ⟶ Y) (r : F ⟶ Y)
    (hsq : IsPullback a b q u)
    (hF : ∀ (Q : Scheme.{u}) (c : Q ⟶ F) (d : Q ⟶ Y'), c ≫ r = d ≫ u → IsEmpty Q) :
    IsPullback (a ≫ coprod.inr) b (coprod.desc r q) u := by
  have hFpb : IsPullback (initial.to F) (initial.to Y') r u :=
    isPullback_initial_of_isEmpty r u hF
  have key := isPullback_coprodMap_coprodDesc (initial.to F) a (initial.to Y') b r q u hFpb hsq
  have E1 : (a ≫ coprod.inr) ≫ (Iso.refl (F ⨿ X)).hom
      = (coprodInitialIsoLeft P).hom ≫ coprod.map (initial.to F) a := by
    rw [Iso.refl_hom, Category.comp_id, coprodInitialIsoLeft_hom, coprod.inr_map]
  have E2 : (Iso.refl (F ⨿ X)).hom ≫ coprod.desc r q = coprod.desc r q := by
    rw [Iso.refl_hom, Category.id_comp]
  have E3 : (coprodInitialIsoLeft P).hom ≫ coprod.desc (initial.to Y') b = b := by
    rw [coprodInitialIsoLeft_hom, coprod.inr_desc]
  exact isPullback_transport key (coprodInitialIsoLeft P) (Iso.refl (F ⨿ X)) E1 E2 E3

end Hironaka
