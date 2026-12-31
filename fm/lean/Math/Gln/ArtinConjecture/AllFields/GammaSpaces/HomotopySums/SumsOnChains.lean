import Gln.ArtinConjecture.AllFields.GammaSpaces.HomotopySums.ChainsAdditive
set_option autoImplicit false
set_option maxSynthPendingDepth 3
open CategoryTheory Limits Simplicial Opposite AlgebraicTopology MonoidalCategory CartesianMonoidalCategory
noncomputable section
namespace ArtinAllFields.GammaSpaceDiagramSums
open ArtinAllFields.GammaSpaceModel

variable {p : ℕ} {I : Type} [SmallCategory I]

def chainBinaryCofanIsColimit (X Y : I ⥤ GSp) :
    IsColimit (BinaryCofan.mk ((chD (ZMod p) I).map (coprod.inl : X ⟶ X ⨿ Y))
      ((chD (ZMod p) I).map (coprod.inr : Y ⟶ X ⨿ Y))) :=
  have := preservesCoproducts_derivedChains (I := I) (ZMod p) WalkingPair
  isColimitOfHasBinaryCoproductOfPreservesColimit (chD (ZMod p) I) X Y

theorem derivedChains_coprod_hom_ext {X Y : I ⥤ GSp} {T : D (ZMod p) I} {u v : (chD (ZMod p) I).obj (X ⨿ Y) ⟶ T}
    (hl : (chD _ I).map coprod.inl ≫ u = (chD _ I).map coprod.inl ≫ v)
    (hr : (chD _ I).map coprod.inr ≫ u = (chD _ I).map coprod.inr ≫ v) : u = v :=
  BinaryCofan.IsColimit.hom_ext (chainBinaryCofanIsColimit (p := p) X Y) hl hr

theorem derivedChains_map_toUnit_comp {X Y : I ⥤ GSp} (e : 𝟙_ (I ⥤ GSp) ⟶ Y) :
    (chD (ZMod p) I).map (toUnit X ≫ e) = 0 := by
  rw [Functor.map_comp, isZero_derivedChains_unit.eq_of_tgt ((chD (ZMod p) I).map (toUnit X)) 0, zero_comp]

theorem chMap_delta {X N : I ⥤ GSp} {η : X ⟶ N} {e : 𝟙_ (I ⥤ GSp) ⟶ N} (hη : stableHomologyEquivalences p I η)
    {δ : (toHo p I).obj X ⟶ (toHo p I).obj (X ⨿ X)}
    (hl : δ ≫ (toHo p I).map (coprod.desc η (toUnit X ≫ e)) = (toHo p I).map η)
    (hr : δ ≫ (toHo p I).map (coprod.desc (toUnit X ≫ e) η) = (toHo p I).map η) :
    chMap δ = (chD _ I).map coprod.inl + (chD _ I).map coprod.inr := by
  have := isIso_derivedChains_map hη
  have hc := chainBinaryCofanIsColimit (p := p) X X
  have h1 := chMap_cancel hl
  have h2 := chMap_cancel hr
  let q1 := (chD (ZMod p) I).map (coprod.desc η (toUnit X ≫ e)) ≫ inv ((chD (ZMod p) I).map η)
  let q2 := (chD (ZMod p) I).map (coprod.desc (toUnit X ≫ e) η) ≫ inv ((chD (ZMod p) I).map η)
  have a1 : chMap δ ≫ q1 = 𝟙 _ := by simp only [q1]; rw [← Category.assoc, h1, IsIso.hom_inv_id]
  have a2 : chMap δ ≫ q2 = 𝟙 _ := by simp only [q2]; rw [← Category.assoc, h2, IsIso.hom_inv_id]
  have total : q1 ≫ (chD _ I).map coprod.inl + q2 ≫ (chD _ I).map coprod.inr = 𝟙 _ := by
    have l1 : (chD _ I).map coprod.inl ≫ q1 = 𝟙 _ := by
      simp only [q1]; rw [← Category.assoc, ← Functor.map_comp, coprod.inl_desc, IsIso.hom_inv_id]
    have l2 : (chD _ I).map coprod.inl ≫ q2 = 0 := by
      simp only [q2]; rw [← Category.assoc, ← Functor.map_comp, coprod.inl_desc, derivedChains_map_toUnit_comp, zero_comp]
    have r1 : (chD _ I).map coprod.inr ≫ q1 = 0 := by
      simp only [q1]; rw [← Category.assoc, ← Functor.map_comp, coprod.inr_desc, derivedChains_map_toUnit_comp, zero_comp]
    have r2 : (chD _ I).map coprod.inr ≫ q2 = 𝟙 _ := by
      simp only [q2]; rw [← Category.assoc, ← Functor.map_comp, coprod.inr_desc, IsIso.hom_inv_id]
    apply derivedChains_coprod_hom_ext
    · rw [Preadditive.comp_add, reassoc_of% l1, reassoc_of% l2, zero_comp, add_zero, Category.comp_id]
    · rw [Preadditive.comp_add, reassoc_of% r1, reassoc_of% r2, zero_comp, zero_add, Category.comp_id]
  calc chMap δ = chMap δ ≫ (q1 ≫ (chD _ I).map coprod.inl + q2 ≫ (chD _ I).map coprod.inr) := by
        rw [total, Category.comp_id]
    _ = _ := by rw [Preadditive.comp_add, reassoc_of% a1, reassoc_of% a2]

theorem exists_chMap_add {X Y : I ⥤ GSp} {φ ψ : (chD (ZMod p) I).obj X ⟶ (chD (ZMod p) I).obj Y}
    (h : Spherical X Y φ) (h' : Spherical X Y ψ) : ∃ k, chMap k = φ + ψ := by
  obtain ⟨Z, f, s, hs, hφ⟩ := h
  obtain ⟨Z', g, t, ht, hψ⟩ := h'
  obtain ⟨δ, N, η, e, hη, -, hl, hr⟩ := exists_delta (p := p) (I := I)
  have hst := stableHomologyEquivalences_coprodMap hs ht
  have := isIso_toHo hst
  have := isIso_derivedChains_map hst
  refine ⟨δ X ≫ (toHo p I).map (coprod.map f g) ≫ inv ((toHo p I).map (coprod.map s t)) ≫
    (toHo p I).map (coprod.desc (𝟙 Y) (𝟙 Y)), ?_⟩
  have hinv : chMap (inv ((toHo p I).map (coprod.map s t))) = inv ((chD (ZMod p) I).map (coprod.map s t)) := by
    rw [← cancel_mono ((chD (ZMod p) I).map (coprod.map s t)), IsIso.inv_hom_id, ← chMap_Q, ← chMap_comp,
      IsIso.inv_hom_id, ← CategoryTheory.Functor.map_id, chMap_Q, CategoryTheory.Functor.map_id]
  simp only [chMap_comp, chMap_Q, hinv, chMap_delta (hη X) (hl X) (hr X), Preadditive.add_comp]
  have k1 : (chD (ZMod p) I).map (coprod.inl ≫ coprod.map f g) ≫ inv ((chD (ZMod p) I).map (coprod.map s t)) =
      φ ≫ (chD _ I).map coprod.inl := by
    rw [IsIso.comp_inv_eq, Category.assoc, ← Functor.map_comp, coprod.inl_map, coprod.inl_map, Functor.map_comp,
      Functor.map_comp, ← hφ, Category.assoc]
  have k2 : (chD (ZMod p) I).map (coprod.inr ≫ coprod.map f g) ≫ inv ((chD (ZMod p) I).map (coprod.map s t)) =
      ψ ≫ (chD _ I).map coprod.inr := by
    rw [IsIso.comp_inv_eq, Category.assoc, ← Functor.map_comp, coprod.inr_map, coprod.inr_map, Functor.map_comp,
      Functor.map_comp, ← hψ, Category.assoc]
  rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, reassoc_of% k1, reassoc_of% k2, ← Functor.map_comp,
    ← Functor.map_comp, coprod.inl_desc, coprod.inr_desc, CategoryTheory.Functor.map_id, Category.comp_id, Category.comp_id]

theorem isIso_of_roof_of_isIso_chMap {X Y Z : I ⥤ GSp} {φ : (toHo p I).obj X ⟶ (toHo p I).obj Y} {f : X ⟶ Z} {s : Y ⟶ Z}
    (hs : stableHomologyEquivalences p I s) (h : φ ≫ (toHo p I).map s = (toHo p I).map f) (hφ : IsIso (chMap φ)) : IsIso φ := by
  have := isIso_derivedChains_map hs
  have hf : IsIso ((chD (ZMod p) I).map f) := by rw [← chMap_cancel h]; infer_instance
  have := isIso_toHo hs
  have := isIso_toHo (of_isIso_chD hf)
  exact IsIso.of_isIso_fac_right h

theorem isIso_chMap_shear {X : I ⥤ GSp} {τ : (toHo p I).obj (X ⨿ X) ⟶ (toHo p I).obj (X ⨿ X)}
    {δ : (toHo p I).obj X ⟶ (toHo p I).obj (X ⨿ X)}
    (hδ : chMap δ = (chD _ I).map coprod.inl + (chD _ I).map coprod.inr)
    (h1 : (toHo p I).map coprod.inl ≫ τ = δ) (h2 : (toHo p I).map coprod.inr ≫ τ = (toHo p I).map coprod.inr) :
    IsIso (chMap τ) := by
  have hc := chainBinaryCofanIsColimit (p := p) X X
  have e1 : (chD _ I).map coprod.inl ≫ chMap τ = (chD _ I).map coprod.inl + (chD _ I).map coprod.inr := by
    rw [← chMap_Q, ← chMap_comp, h1, hδ, chMap_Q]
  have e2 : (chD _ I).map coprod.inr ≫ chMap τ = (chD _ I).map coprod.inr := by
    rw [← chMap_Q, ← chMap_comp, h2]
  obtain ⟨U, u1, u2⟩ : ∃ U : (chD (ZMod p) I).obj (X ⨿ X) ⟶ (chD (ZMod p) I).obj (X ⨿ X),
      (chD _ I).map coprod.inl ≫ U = (chD _ I).map coprod.inl - (chD _ I).map coprod.inr ∧
      (chD _ I).map coprod.inr ≫ U = (chD _ I).map coprod.inr := by
    obtain ⟨U, h, h'⟩ := BinaryCofan.IsColimit.desc' hc
      ((chD (ZMod p) I).map (coprod.inl : X ⟶ X ⨿ X) - (chD _ I).map coprod.inr) ((chD _ I).map coprod.inr)
    exact ⟨U, h, h'⟩
  refine ⟨U, ?_, ?_⟩ <;> apply derivedChains_coprod_hom_ext
  all_goals simp [reassoc_of% e1, reassoc_of% e2, reassoc_of% u1, reassoc_of% u2, e1, e2, u1, u2]

end ArtinAllFields.GammaSpaceDiagramSums
