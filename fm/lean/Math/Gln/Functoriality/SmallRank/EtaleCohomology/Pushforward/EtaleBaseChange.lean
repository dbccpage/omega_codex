import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.EtaleSheaves
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.ExtAsArrows
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.DerivedAdjunction
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z : SmallScheme₂}
theorem DerivedArrowOver.isPush_iff_univ3f {f : X ⟶ Y} {n : ℤ} {K : D Λ X} {L : D Λ Y} (φ : DerivedArrowOver f n K L) :
    φ.IsPush ↔ Univ3f (derivedEtalePullback Λ f) φ.hom := by
  have ofD_bij : ∀ (K L : D Λ Y) (n : ℤ), Function.Bijective (ofD : ShiftedHom L K n → DerivedArrowOver (𝟙 Y) n K L) :=
    fun K L n => (ofDEquiv K L n).bijective
  constructor
  · intro h M
    have hb := h 0 n (add_zero n) M
    have e : (fun b : M ⟶ L => (derivedEtalePullback Λ f).map b ≫ φ.hom) =
        (fun ψ : DerivedArrowOver (𝟙 Y) 0 L M => φ.comp ψ f n) ∘ (fun b : M ⟶ L => ofD (ShiftedHom.mk₀ 0 rfl b)) := by
      funext b
      simp only [Function.comp_apply]
      have := comp_ofD_hom φ (ShiftedHom.mk₀ 0 rfl b) (add_zero n)
      rw [ShiftedHom.map_mk₀, ShiftedHom.mk₀_comp] at this
      exact this.symm
    rw [e]
    exact hb.comp ((ofD_bij L M 0).comp (ShiftedHom.homEquiv 0 rfl).bijective)
  · intro h m k hk M
    have hu := universal_comp_iso_hom _ (univ_shift3f _ h m) ((shiftFunctorAdd' (D Λ X) n m k hk).symm.app K) M
    rw [← Function.Bijective.of_comp_iff _ (ofD_bij L M m)]
    have e2 : ((fun ψ : DerivedArrowOver (𝟙 Y) m L M => φ.comp ψ f k) ∘ ofD) = (fun b : ShiftedHom M L m =>
        (derivedEtalePullback Λ f).map b ≫ (((derivedEtalePullback Λ f).commShiftIso m).hom.app L ≫ φ.hom⟦m⟧') ≫
          ((shiftFunctorAdd' (D Λ X) n m k hk).symm.app K).hom) := by
      funext b
      simp only [Function.comp_apply]
      refine (comp_ofD_hom φ b hk).trans ?_
      simp only [ShiftedHom.comp, ShiftedHom.map, Category.assoc, Iso.app_hom, Iso.symm_hom]
    rw [e2]; exact hu
theorem univ_glue3f {A A' B B' : Type*} [Category* A] [Category* B] [Category* A'] [Category* B']
    [HasShift A ℤ] [HasShift B ℤ] [HasShift A' ℤ] [HasShift B' ℤ] {P : A ⥤ B} {P' : A' ⥤ B'} {G : A ⥤ A'}
    {G' : B ⥤ B'} {T : A ⥤ B'} [P'.CommShift ℤ] [G'.CommShift ℤ] (c₁ : G ⋙ P' ≅ T) (c₂ : P ⋙ G' ≅ T) {n : ℤ}
    {K : B} {L : A} {K' : B'} {L' : A'} (φ' : ShiftedHom (P'.obj L') K' n) (φ : ShiftedHom (P.obj L) K n)
    (ψ : ShiftedHom (G'.obj K) K' (0 : ℤ)) (χ : ShiftedHom (G.obj L) L' (0 : ℤ))
    (hψ : IsIso (show G'.obj K ⟶ K'⟦(0 : ℤ)⟧ from ψ)) (hχ : IsIso (show G.obj L ⟶ L'⟦(0 : ℤ)⟧ from χ))
    (w : (ShiftedHom.mk₀ 0 rfl (c₁.inv.app L)).comp ((χ.map P').comp φ' (add_zero n)) (add_zero n) =
      (ShiftedHom.mk₀ 0 rfl (c₂.inv.app L)).comp ((φ.map G').comp ψ (zero_add n)) (add_zero n))
    (H : Univ3f P' (c₁.hom.app L ≫ c₂.inv.app L ≫ G'.map φ)) : Univ3f P' φ' := by
  obtain ⟨ψ₀, rfl⟩ := (ShiftedHom.homEquiv (0 : ℤ) rfl).surjective ψ
  obtain ⟨χ₀, rfl⟩ := (ShiftedHom.homEquiv (0 : ℤ) rfl).surjective χ
  have : IsIso ψ₀ := @IsIso.of_isIso_comp_right _ _ _ _ _ ψ₀ ((shiftFunctorZero' B' (0 : ℤ) rfl).inv.app K') _ hψ
  have : IsIso χ₀ := @IsIso.of_isIso_comp_right _ _ _ _ _ χ₀ ((shiftFunctorZero' A' (0 : ℤ) rfl).inv.app L') _ hχ
  simp only [ShiftedHom.homEquiv_apply] at w
  rw [ShiftedHom.map_mk₀, ShiftedHom.mk₀_comp, ShiftedHom.mk₀_comp, ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀,
    ShiftedHom.map] at w
  have U := univ_iso_comp3f _ (asIso χ₀).symm (universal_comp_iso_hom _ H
    ((G'.commShiftIso n).app K ≪≫ (shiftFunctor B' n).mapIso (asIso ψ₀)))
  convert U using 1
  simp only [Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, asIso_hom, Iso.symm_hom, asIso_inv, Category.assoc] at w ⊢
  rw [← w, Iso.hom_inv_id_app_assoc, ← P'.map_comp_assoc, IsIso.inv_hom_id, P'.map_id, Category.id_comp]
theorem baseChangeAlong_etale {S S' : SmallScheme₂} (p : X ⟶ S) (g : S' ⟶ S) [Etale g] : BCAlong Λ p g := by
  intro X' p' g' n K L K' L' φ' φ ψ χ h hK hφ
  have : Etale g' := MorphismProperty.of_isPullback (P := @Etale) h.sq.flip inferInstance
  obtain ⟨a, ha⟩ := hK
  have : (K⟦n⟧).IsGE (a - n) := DerivedCategory.TStructure.t.isGE_shift K a n (a - n) (by omega)
  rw [DerivedArrowOver.isPush_iff_univ3f] at hφ ⊢
  exact univ_glue3f (derivedPullbackCompIso Λ p' g (g' ≫ p) h.sq.w.symm) (derivedPullbackCompIso Λ g' p (g' ≫ p) rfl) φ'.hom φ.hom ψ.hom χ.hom
    h.c₁ h.c₂ h.w (universal_mapDerivedCategory_baseChange (etalePullbackPushAdj Λ p) (etalePullbackPushAdj Λ p') (pbComp Λ p' g (g' ≫ p) h.sq.w.symm)
      (pbComp Λ g' p (g' ≫ p) rfl) (adjunctionBaseChangeMap_isIso Λ h.sq) (injective_pullback_obj Λ) (K⟦n⟧) (a - n) φ.hom hφ)
end EtaleCohomologyTheory
