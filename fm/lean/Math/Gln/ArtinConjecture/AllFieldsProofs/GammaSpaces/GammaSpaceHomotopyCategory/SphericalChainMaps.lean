import Gln.ArtinConjecture.AllFields.GammaSpaces.Foundations.Operations
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.GammaSpaceWeakPushout
open ArtinAllFields ArtinAllFields.GammaSpaceModel CategoryTheory Limits Simplicial Opposite AlgebraicTopology MonoidalCategory

variable {p : ℕ} {I : Type} [SmallCategory I]

theorem chMap_comp {X Y Z : I ⥤ GSp} (a : (toHo p I).obj X ⟶ (toHo p I).obj Y)
    (b : (toHo p I).obj Y ⟶ (toHo p I).obj Z) : chMap (a ≫ b) = chMap a ≫ chMap b := by
  simp [chMap, conjMap]

theorem chMap_id (X : I ⥤ GSp) : chMap (𝟙 ((toHo p I).obj X)) = 𝟙 _ := by
  simp [chMap, conjMap]

theorem spherical_iff_of
    (hmap : ∀ {X Y : I ⥤ GSp} (f : X ⟶ Y), chMap ((toHo p I).map f) = (chD _ I).map f)
    (hroof : ∀ {X Y : I ⥤ GSp} (φ : (toHo p I).obj X ⟶ (toHo p I).obj Y), ∃ (Z : I ⥤ GSp) (f : X ⟶ Z) (s : Y ⟶ Z),
      Mono (coprod.desc f s) ∧ stableHomologyEquivalences p I s ∧ φ ≫ (toHo p I).map s = (toHo p I).map f)
    {X Y : I ⥤ GSp} (φ : (chD (ZMod p) I).obj X ⟶ (chD (ZMod p) I).obj Y) :
    Spherical X Y φ ↔ ∃ f, chMap f = φ := by
  constructor
  · rintro ⟨Z, f, s, hs, h⟩
    have : IsIso ((toHo p I).map s) := MorphismProperty.Q_inverts (stableHomologyEquivalences p I) s hs
    refine ⟨(toHo p I).map f ≫ inv ((toHo p I).map s), ?_⟩
    have hsplit : chMap ((toHo p I).map s) ≫ chMap (inv ((toHo p I).map s)) = 𝟙 _ := by
      rw [← chMap_comp, IsIso.hom_inv_id, chMap_id]
    have hm : Mono ((chD (ZMod p) I).map s) := by
      rw [← hmap s]
      exact SplitMono.mono ⟨_, hsplit⟩
    rw [← cancel_mono ((chD (ZMod p) I).map s), h, ← hmap s, ← chMap_comp, Category.assoc, IsIso.inv_hom_id,
      Category.comp_id, hmap f]
  · rintro ⟨g, rfl⟩
    obtain ⟨Z, f, s, -, hs, h⟩ := hroof g
    exact ⟨Z, f, s, hs, by rw [← hmap s, ← hmap f, ← chMap_comp, h]⟩

end ArtinAllFieldsProofs.GammaSpaceWeakPushout
