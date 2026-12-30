import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.EtaleSheaves
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.LongExactSequence
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.ProjectiveObjects
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Y' Z : SmallScheme₂}
theorem res_eq_zero {f : X ⟶ Y} {n : ℤ} {K : D Λ X} {L : D Λ Y} (φ : DerivedArrowOver f n K L)
    (h : IsZero ((derivedEtalePullback Λ f).obj L)) : φ = 0 := h.eq_of_src (f := φ.hom) (g := 0)
theorem res_isZero_src {f : X ⟶ Y} {n : ℤ} {K : D Λ X} {L : D Λ Y} {φ : DerivedArrowOver f n K L} (hφ : φ.IsCartesianOfDegree)
    (h : IsZero ((derivedEtalePullback Λ f).obj L)) : IsZero K := by
  have : IsIso φ.hom := hφ
  have hz : IsZero (K⟦n⟧) := h.of_iso (asIso φ.hom).symm
  rw [IsZero.iff_id_eq_zero]
  apply (shiftFunctor (D Λ X) n).map_injective
  exact hz.eq_of_src _ _
theorem res_isZero_tgt {f : X ⟶ Y} {n : ℤ} {K : D Λ X} {L : D Λ Y} {φ : DerivedArrowOver f n K L} (hφ : φ.IsCartesianOfDegree)
    (h : IsZero K) : IsZero ((derivedEtalePullback Λ f).obj L) := by
  have : IsIso φ.hom := hφ
  have hz : IsZero (K⟦n⟧) := (shiftFunctor (D Λ X) n).map_isZero h
  exact hz.of_iso (asIso φ.hom)
theorem res_isCartesianOfDegree_of_isZero {f : X ⟶ Y} {n : ℤ} {K : D Λ X} {L : D Λ Y} (φ : DerivedArrowOver f n K L)
    (h₁ : IsZero K) (h₂ : IsZero ((derivedEtalePullback Λ f).obj L)) : φ.IsCartesianOfDegree := by
  have hz : IsZero (K⟦n⟧) := (shiftFunctor (D Λ X) n).map_isZero h₁
  exact ⟨⟨0, h₂.eq_of_src _ _, hz.eq_of_src _ _⟩⟩
theorem GPt.res_map_pt (x : GPt Y') (g : Y' ⟶ Y) : (x.map g).pt = g x.pt := rfl
theorem VanOn.res_isZero {K : D Λ Y} {S : Set Y} (h : VanOn K S) (e : W ⟶ Y) (he : ∀ w, e w ∈ S) :
    IsZero ((derivedEtalePullback Λ e).obj K) := by
  refine isZero_of_small _ fun x _ => ?_
  have := h (x.map e) (by rw [GPt.res_map_pt]; exact he _)
  exact this.of_iso ((derivedPullbackCompIso Λ x.x e _ rfl).app K)
theorem res_comp_iff {e : W ⟶ Y} {m : ℤ} {A : D Λ W} {P K : D Λ Y} {ρ : DerivedArrowOver (𝟙 Y) 0 P K}
    (c : ((DerivedArrowOver.cartesianArrow e P).comp ρ e 0).IsCartesianOfDegree) (α : DerivedArrowOver e m A P) : α.IsCartesianOfDegree ↔ (α.comp ρ e m).IsCartesianOfDegree := by
  obtain ⟨β, rfl⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree e P).bij (𝟙 W) e (by simp) m m (by simp) A).2 α
  have hb : (β.comp ((DerivedArrowOver.cartesianArrow e P).comp ρ e 0) e m).IsCartesianOfDegree ↔ β.IsCartesianOfDegree :=
    ⟨fun h => DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ h c, fun h => DerivedArrowOver.IsCartesianOfDegree.comp h c (by simp) (by simp)⟩
  rw [DerivedArrowOver.comp_assoc β (DerivedArrowOver.cartesianArrow e P) ρ (Category.id_comp e) (Category.comp_id e) (Category.comp_id e) (add_zero m) (add_zero 0) (add_zero m), hb]
  exact ⟨fun h => DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ h (DerivedArrowOver.cart_isCartesianOfDegree e P),
    fun h => DerivedArrowOver.IsCartesianOfDegree.comp h (DerivedArrowOver.cart_isCartesianOfDegree e P) (by simp) (by simp)⟩
theorem res_of_comp_left {e : W ⟶ Y} {m : ℤ} {A B : D Λ W} {P : D Λ Y} {a : DerivedArrowOver (𝟙 W) 0 A B} (ha : a.IsCartesianOfDegree)
    {α : DerivedArrowOver e m B P} (h : (a.comp α e m).IsCartesianOfDegree) : α.IsCartesianOfDegree := by
  obtain ⟨b, hb⟩ := (ha.bij (𝟙 W) (𝟙 W) (by simp) 0 0 (by simp) B).2 (DerivedArrowOver.id B)
  simp only at hb
  have hbc : b.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (hb ▸ DerivedArrowOver.id_isCartesianOfDegree B) ha
  have : α = b.comp (a.comp α e m) e m := by
    rw [← DerivedArrowOver.comp_assoc b a α (Category.id_comp _) (Category.id_comp e) (Category.id_comp e) (add_zero 0) (zero_add m) (zero_add m), hb, DerivedArrowOver.id_comp]
  rw [this]
  exact DerivedArrowOver.IsCartesianOfDegree.comp hbc h (by simp) (by simp)
section tri
variable {J K P : D Λ Y}
theorem res_tri_a (R : Tri J K P) (f : W ⟶ Y) :
    ((DerivedArrowOver.cartesianArrow f K).comp R.a f 0).IsCartesianOfDegree ↔ IsZero ((derivedEtalePullback Λ f).obj P) := by
  obtain ⟨T, A⟩ := Tri.exists_pull R f (DerivedArrowOver.cartesianArrow f J) (DerivedArrowOver.cartesianArrow f K) (DerivedArrowOver.cartesianArrow f P) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  rw [← A.a, ← T.isCartesianOfDegree_a_iff]
  exact ⟨fun h => DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ h (DerivedArrowOver.cart_isCartesianOfDegree f J),
    fun h => DerivedArrowOver.IsCartesianOfDegree.comp h (DerivedArrowOver.cart_isCartesianOfDegree f J) (by simp) (by simp)⟩
theorem res_tri_b (R : Tri J K P) (f : W ⟶ Y) :
    ((DerivedArrowOver.cartesianArrow f P).comp R.b f 0).IsCartesianOfDegree ↔ IsZero ((derivedEtalePullback Λ f).obj J) := by
  obtain ⟨T, A⟩ := Tri.exists_pull R f (DerivedArrowOver.cartesianArrow f J) (DerivedArrowOver.cartesianArrow f K) (DerivedArrowOver.cartesianArrow f P) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  rw [← A.b, ← T.isCartesianOfDegree_b_iff]
  exact ⟨fun h => DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ h (DerivedArrowOver.cart_isCartesianOfDegree f K),
    fun h => DerivedArrowOver.IsCartesianOfDegree.comp h (DerivedArrowOver.cart_isCartesianOfDegree f K) (by simp) (by simp)⟩
end tri
theorem res_isGE_zero {K : D Λ Y} (h : IsZero K) (a : ℤ) : K.IsGE a := DerivedCategory.TStructure.t.isGE_of_isZero h a
theorem res_isLE_zero {K : D Λ Y} (h : IsZero K) (a : ℤ) : K.IsLE a := DerivedCategory.TStructure.t.isLE_of_isZero h a
end EtaleCohomologyTheory
