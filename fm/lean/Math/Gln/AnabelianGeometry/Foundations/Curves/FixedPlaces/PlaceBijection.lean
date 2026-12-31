import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FixedPlaces.PlaceExtension

noncomputable section

namespace PadicSections
namespace G

open IntermediateField B

theorem fixedField_zpowers_places {K F E : Type} [Field K] [Field F] [Algebra K F] [Field E]
    [Algebra F E] [Algebra K E] [IsScalarTower K F E] [FiniteDimensional F E] [IsGalois F E]
    (σ : E ≃ₐ[F] E) {l b : ℕ} (ho : orderOf σ = l ^ (b + 1)) :
    letI : Algebra K (IntermediateField.fixedField (Subgroup.zpowers σ)) :=
      ((algebraMap F (IntermediateField.fixedField (Subgroup.zpowers σ))).comp (algebraMap K F)).toAlgebra
    letI : Algebra K (IntermediateField.fixedField (Subgroup.zpowers (σ ^ l))) :=
      ((algebraMap F (IntermediateField.fixedField (Subgroup.zpowers (σ ^ l)))).comp (algebraMap K F)).toAlgebra
    letI : Algebra (IntermediateField.fixedField (Subgroup.zpowers σ)) (IntermediateField.fixedField (Subgroup.zpowers (σ ^ l))) :=
      (IntermediateField.inclusion (fixedField_zpowers_le_fixedField_zpowers_pow σ l)).toRingHom.toAlgebra
    ((galoisFixedPlaces (K := K) σ).Finite ↔
        (placesWithUniqueExtension K (IntermediateField.fixedField (Subgroup.zpowers σ)) (IntermediateField.fixedField (Subgroup.zpowers (σ ^ l)))).Finite) ∧
      (galoisFixedPlaces (K := K) σ).ncard =
        (placesWithUniqueExtension K (IntermediateField.fixedField (Subgroup.zpowers σ)) (IntermediateField.fixedField (Subgroup.zpowers (σ ^ l)))).ncard := by
  let M := IntermediateField.fixedField (Subgroup.zpowers σ)
  let M' := IntermediateField.fixedField (Subgroup.zpowers (σ ^ l))
  let _ : Algebra K M := ((algebraMap F M).comp (algebraMap K F)).toAlgebra
  let _ : Algebra K M' := ((algebraMap F M').comp (algebraMap K F)).toAlgebra
  let _ : Algebra M M' := (IntermediateField.inclusion (fixedField_zpowers_le_fixedField_zpowers_pow σ l)).toRingHom.toAlgebra
  have hcM : ∀ (P : HPlace K E) (c : K), algebraMap K M c ∈ P.1.comap (algebraMap M E) := by
    intro P c
    rw [ValuationSubring.mem_comap]
    change algebraMap F E (algebraMap K F c) ∈ P.1
    rw [← IsScalarTower.algebraMap_apply]
    exact P.2.1 c
  have hcM' : ∀ (P : HPlace K E) (c : K), algebraMap K M' c ∈ P.1.comap (algebraMap M' E) := by
    intro P c
    rw [ValuationSubring.mem_comap]
    change algebraMap F E (algebraMap K F c) ∈ P.1
    rw [← IsScalarTower.algebraMap_apply]
    exact P.2.1 c
  let r : HPlace K E → HPlace K M := fun P =>
    ⟨P.1.comap (algebraMap M E), hcM P, comap_ne_top_of_isAlgebraic₂ P.1 P.2.2⟩
  let r' : HPlace K E → HPlace K M' := fun P =>
    ⟨P.1.comap (algebraMap M' E), hcM' P, comap_ne_top_of_isAlgebraic₂ P.1 P.2.2⟩
  have hcomp : ∀ W : ValuationSubring E,
      (W.comap (algebraMap M' E)).comap (algebraMap M M') = W.comap (algebraMap M E) :=
    fun W => by ext y; exact Iff.rfl
  have hstab : ∀ (P : HPlace K E) (τ : E ≃ₐ[F] E), τ ∈ galoisPlaceStabilizer (F := F) P →
      ∀ y, y ∈ P.1 ↔ τ.symm y ∈ P.1 := by
    intro P τ hτ y
    have := hτ (τ.symm y)
    rw [AlgEquiv.apply_symm_apply] at this
    exact this
  have fixEq : ∀ P ∈ galoisFixedPlaces (K := K) σ, ∀ W : ValuationSubring E,
      W.comap (algebraMap M E) = P.1.comap (algebraMap M E) → W = P.1 := by
    intro P hP W hW
    obtain ⟨τ, hτ, hy⟩ := exists_mem_conj_of_comap_fixedField_eq (Subgroup.zpowers σ) P.1 W hW.symm
    have hτP : τ ∈ galoisPlaceStabilizer (F := F) P := (Subgroup.zpowers_le.2 hP) hτ
    ext y
    rw [hy y, ← hstab P τ hτP y]
  have hi : ∀ P ∈ galoisFixedPlaces (K := K) σ, r P ∈ placesWithUniqueExtension K M M' := by
    intro P hP
    show {Q : HPlace K M' | Q.1.comap (algebraMap M M') = (r P).1}.ncard = 1
    have : {Q : HPlace K M' | Q.1.comap (algebraMap M M') = (r P).1} = {r' P} := by
      ext Q
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · intro hQ
        obtain ⟨W, -, -, hW⟩ := intermediatePlace_ext (K := K) M' Q
        have h1 : W.comap (algebraMap M E) = P.1.comap (algebraMap M E) := by
          rw [← hcomp W, hW]; exact hQ
        have h2 := fixEq P hP W h1
        apply Subtype.ext
        rw [← hW, h2]
      · rintro rfl
        exact hcomp P.1
    rw [this, Set.ncard_singleton]
  have hinj : Set.InjOn r (galoisFixedPlaces (K := K) σ) := by
    intro P₁ h₁ P₂ _ h
    have h' : P₂.1.comap (algebraMap M E) = P₁.1.comap (algebraMap M E) :=
      (congrArg Subtype.val h).symm
    exact (Subtype.ext (fixEq P₁ h₁ P₂.1 h')).symm
  have hsurj : placesWithUniqueExtension K M M' ⊆ r '' galoisFixedPlaces (K := K) σ := by
    intro x hx
    obtain ⟨W, hWt, hWc, hW⟩ := intermediatePlace_ext (K := K) M x
    let P : HPlace K E := ⟨W, hWc, hWt⟩
    have hrP : r P = x := Subtype.ext hW
    refine ⟨P, ?_, hrP⟩
    let W' : ValuationSubring E := W.comap σ.symm.toRingEquiv.toRingHom
    have hW'c : ∀ c : K, algebraMap K E c ∈ W' := by
      intro c
      rw [ValuationSubring.mem_comap]
      change σ.symm (algebraMap K E c) ∈ W
      rw [IsScalarTower.algebraMap_apply K F E, AlgEquiv.commutes]
      rw [← IsScalarTower.algebraMap_apply]
      exact hWc c
    let P' : HPlace K E := ⟨W', hW'c, valuationSubring_comap_ringEquiv_ne_top₂ _ W hWt⟩
    have hfixM : ∀ y : M, σ.symm (y : E) = y := by
      intro y
      rw [AlgEquiv.symm_apply_eq]
      exact ((mem_fixedField_iff _ _).1 y.2 σ (Subgroup.mem_zpowers σ)).symm
    have hrP' : r P' = x := by
      apply Subtype.ext
      rw [← hW]
      ext y
      change σ.symm (y : E) ∈ W ↔ (y : E) ∈ W
      rw [hfixM y]
    have hx' : {Q : HPlace K M' | Q.1.comap (algebraMap M M') = x.1}.ncard = 1 := hx
    obtain ⟨q, hq⟩ := Set.ncard_eq_one.1 hx'
    have hA : r' P ∈ {Q : HPlace K M' | Q.1.comap (algebraMap M M') = x.1} := by
      show (W.comap (algebraMap M' E)).comap (algebraMap M M') = x.1
      rw [hcomp W, hW]
    have hB : r' P' ∈ {Q : HPlace K M' | Q.1.comap (algebraMap M M') = x.1} := by
      show (W'.comap (algebraMap M' E)).comap (algebraMap M M') = x.1
      rw [hcomp W']
      exact congrArg Subtype.val hrP'
    rw [hq] at hA hB
    have hAB : W.comap (algebraMap M' E) = W'.comap (algebraMap M' E) :=
      congrArg Subtype.val ((Set.mem_singleton_iff.1 hA).trans (Set.mem_singleton_iff.1 hB).symm)
    obtain ⟨ρ, hρ, hy⟩ := exists_mem_conj_of_comap_fixedField_eq (Subgroup.zpowers (σ ^ l)) W W' hAB
    apply mem_of_inv_mul_mem_of_orderOf_pow σ ρ (galoisPlaceStabilizer (F := F) P) ho hρ
    intro z
    have h1 := hy (ρ z)
    rw [AlgEquiv.symm_apply_apply] at h1
    rw [AlgEquiv.mul_apply, AlgEquiv.aut_inv]
    have h2 : ρ z ∈ W' ↔ σ.symm (ρ z) ∈ W := Iff.rfl
    change σ.symm (ρ z) ∈ W ↔ z ∈ W
    exact h2.symm.trans h1
  have hset : placesWithUniqueExtension K M M' = r '' galoisFixedPlaces (K := K) σ :=
    Set.Subset.antisymm hsurj (Set.image_subset_iff.2 hi)
  refine ⟨?_, ?_⟩
  · rw [hset, Set.finite_image_iff hinj]
  · rw [hset, hinj.ncard_image]

end G
end PadicSections
