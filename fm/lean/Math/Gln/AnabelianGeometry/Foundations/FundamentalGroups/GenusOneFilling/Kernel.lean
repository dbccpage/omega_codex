import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusOneFilling.Substatements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Transitivity
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AddingPlace.PlaceTranslate

noncomputable section

namespace PadicSections
namespace G
namespace GenusOneFreeBasis

open HR B
open Pointwise

theorem markingMapsStabilizerClosure_holds : MarkingMapsStabilizerClosure := by
  intro k L A _ _ _ _ _ l hb E _ _ _ _ F hFn hFc n c S al hS hM hcls I
  classical
  set φ : towerGaloisGroup₂ k L A l (Set.range S) →* E := F.subtype.comp al.toMulEquiv.toMonoidHom with hφ
  have hφc : Continuous φ := continuous_subtype_val.comp al.continuous
  set X : Set (towerGaloisGroup₂ k L A l (Set.range S)) := ⋃ (i : Fin n) (_ : i ∈ I) (W : towerPlace k L A l (Set.range S))
      (_ : W.1.comap (algebraMap L _) = (S i).1), (twStab W : Set _) with hX
  set R : Subgroup E :=
    (Subgroup.normalClosure ((fun j => (c j : E)) '' (I : Set (Fin n)))).topologicalClosure with hR
  have hRc : IsClosed (R : Set E) := Subgroup.isClosed_topologicalClosure _
  have hRn : R.Normal := Subgroup.is_normal_topologicalClosure _
  have hZR : ∀ j ∈ I, ∀ w ∈ (Subgroup.zpowers (c j)).topologicalClosure, ((w : F) : E) ∈ R := by
    intro j hj w hw
    have hle : (Subgroup.zpowers (c j)).topologicalClosure ≤ R.comap F.subtype := by
      apply Subgroup.topologicalClosure_minimal
      · rw [Subgroup.zpowers_le]
        show ((c j : F) : E) ∈ R
        apply Subgroup.le_topologicalClosure
        apply Subgroup.subset_normalClosure
        exact ⟨j, by simpa using hj, rfl⟩
      · exact hRc.preimage continuous_subtype_val
    exact hle hw
  apply le_antisymm
  · rw [Subgroup.map_le_iff_le_comap]
    apply Subgroup.topologicalClosure_minimal
    · apply Subgroup.normalClosure_le_normal
      intro x hx
      simp only [hX, Set.mem_iUnion] at hx
      obtain ⟨i, hi, W, hW, hx⟩ := hx
      obtain ⟨W₀, ⟨V, hV, hV0⟩, f, hf⟩ := hM i
      rw [Set.mem_singleton_iff] at hV
      subst hV
      obtain ⟨g, hg⟩ := towerTransitiveOnPlaces_holds k L A l (Set.range S) hb W₀ W (hV0.trans hW.symm)
      have hWe := towerPlaceTranslate_of_trans W₀ W g hg
      rw [hWe, towerPlaceTranslate_stab] at hx
      obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.1 hx
      have hy' : al y ∈ MulAut.conj f • (Subgroup.zpowers (c i)).topologicalClosure := by
        rw [← hf]; exact Subgroup.mem_map_of_mem _ hy
      rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hy'
      have hz := hZR i hi _ hy'
      show φ _ ∈ R
      have e1 : φ ((MulAut.conj g).toMonoidHom y) = (φ g * (f : E)) *
          ((((MulAut.conj f)⁻¹ • al y : F)) : E) * (φ g * (f : E))⁻¹ := by
        simp [φ, MulAut.smul_def, MulAut.conj_apply]
        group
        rfl
      rw [e1]
      exact hRn.conj_mem _ hz _
    · exact hRc.preimage hφc
  · have hHc : IsClosed (((Subgroup.normalClosure X).topologicalClosure.map φ : Subgroup E) : Set E) := by
      rw [Subgroup.coe_map]
      have h1 : IsClosed (al '' ((Subgroup.normalClosure X).topologicalClosure : Set _)) :=
        al.toHomeomorph.isClosedMap _ (Subgroup.isClosed_topologicalClosure _)
      have h2 := hFc.isClosedMap_subtype_val _ h1
      convert h2 using 1
      rw [Set.image_image]
      rfl
    apply Subgroup.topologicalClosure_minimal _ _ hHc
    rw [Subgroup.normalClosure, Subgroup.closure_le]
    intro x hx
    obtain ⟨a, ⟨j, hj, rfl⟩, hconj⟩ := Group.mem_conjugatesOfSet_iff.1 hx
    obtain ⟨e, rfl⟩ := isConj_iff.1 hconj
    obtain ⟨f, hf⟩ := hcls e j
    have hmem : MulAut.conj e • (c j : E) ∈
        MulAut.conj e • ((Subgroup.zpowers (c j)).topologicalClosure.map F.subtype) := by
      apply Subgroup.smul_mem_pointwise_smul
      exact Subgroup.mem_map_of_mem _ (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _))
    rw [hf, Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hmem
    obtain ⟨w, hw, hwe⟩ := Subgroup.mem_map.1 hmem
    obtain ⟨W₀, ⟨V, hV, hV0⟩, f₀, hf₀⟩ := hM j
    rw [Set.mem_singleton_iff] at hV
    subst hV
    have hw' : MulAut.conj f₀ • w ∈ (twStab W₀).map al.toMulEquiv.toMonoidHom := by
      rw [hf₀]; exact Subgroup.smul_mem_pointwise_smul _ _ _ hw
    obtain ⟨σ, hσ, hσe⟩ := Subgroup.mem_map.1 hw'
    have hσX : σ ∈ X := by
      simp only [hX, Set.mem_iUnion]
      exact ⟨j, by simpa using hj, W₀, hV0, hσ⟩
    set h := al.symm (f * f₀⁻¹)
    refine Subgroup.mem_map.2 ⟨h * σ * h⁻¹, Subgroup.le_topologicalClosure _
      ((Subgroup.normalClosure_normal).conj_mem _ (Subgroup.subset_normalClosure hσX) h), ?_⟩
    have hσe' : al σ = f₀ * w * f₀⁻¹ := by
      have := hσe
      rw [MulAut.smul_def, MulAut.conj_apply] at this
      exact this
    have hwe' : (w : E) = (f : E)⁻¹ * (e * (c j : E) * e⁻¹) * (f : E) := by
      have := hwe
      simp [MulAut.smul_def, MulAut.conj_apply] at this
      rw [this]
      group
    have hal : al (h * σ * h⁻¹) = f * w * f⁻¹ := by
      rw [map_mul, map_mul, map_inv, show al h = f * f₀⁻¹ from al.apply_symm_apply _, hσe']
      group
    show ((al (h * σ * h⁻¹) : F) : E) = _
    rw [hal, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, hwe']
    group

end GenusOneFreeBasis
end G
end PadicSections
