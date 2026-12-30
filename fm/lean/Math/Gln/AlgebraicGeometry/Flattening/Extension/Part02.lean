import Gln.AlgebraicGeometry.Flattening.NagataStatements

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u

namespace FlatteningTheory

namespace Ext2

lemma top_of {P : Scheme.{u}} (I : P.IdealSheafData) (B : P.affineOpens)
    (h : ∀ x ∈ B.1, x ∉ I.support) : I.ideal B = ⊤ := by
  have h1 := B.2.fromSpec_image_zeroLocus (I.ideal B : Set Γ(P, B.1))
  rw [← I.coe_support_inter B, Set.eq_empty_of_forall_notMem
    (s := (I.support : Set P) ∩ _) (fun x hx => h x hx.2 hx.1)] at h1
  exact PrimeSpectrum.zeroLocus_empty_iff_eq_top.1 (Set.image_eq_empty.1 h1)

lemma comap_map {P W : Scheme.{u}} (w : W ⟶ P) [IsOpenImmersion w] [QuasiCompact w]
    (J : W.IdealSheafData) : (J.map w).comap w = J := by
  refine le_antisymm (J.comap_map_le w) fun A => ?_
  have H : IsAffineOpen (w ⁻¹ᵁ w ''ᵁ A.1) := by rw [w.preimage_image_eq]; exact A.2
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion,
    J.ideal_map w ⟨w ''ᵁ A.1, A.2.image_of_isOpenImmersion w⟩ H, Ideal.comap_comap,
    ← CommRingCat.hom_comp, Scheme.Hom.appIso_inv_app, ← Ideal.map_le_iff_le_comap]
  exact (J.map_ideal' (U := ⟨_, H⟩) (V := A) _).le

end Ext2

open Ext2 in
theorem rowExt2 (hE : RowExt.{u}) : RowExt2.{u} := by
  intro P W _ _ _ w _ V J hV hJ hs
  have hc := comap_map w J
  have hM : ∀ x ∈ V, x ∉ (J.map w).support := by
    intro x hx h
    rw [Scheme.IdealSheafData.support_map] at h
    refine closure_minimal (t := (V : Set P)ᶜ) ?_ V.2.isClosed_compl h hx
    rintro _ ⟨y, hy, rfl⟩
    rw [hs] at hy
    exact hy
  obtain ⟨I, hI⟩ : ∃ I : P.IdealSheafData,
      (I.support : Set P) = ((w.opensRange ⊔ V : P.Opens) : Set P)ᶜ :=
    ⟨Scheme.IdealSheafData.vanishingIdeal (w.opensRange ⊔ V).compl, rfl⟩
  have h0 : ∀ B : P.affineOpens, B.1 ≤ w.opensRange ⊔ V →
      (J.map w ⊓ I).ideal B = (J.map w).ideal B := fun B hB => by
    rw [Scheme.IdealSheafData.ideal_inf, Pi.inf_apply, top_of I B fun x hx h => ?_, inf_top_eq]
    rw [← SetLike.mem_coe, hI] at h
    exact h (hB hx)
  have him : ∀ A : W.affineOpens, w ''ᵁ A.1 ≤ w.opensRange ⊔ V := fun A =>
    le_sup_of_le_left (by rintro _ ⟨y, -, rfl⟩; exact ⟨y, rfl⟩)
  obtain ⟨K, hK, hle, hKe⟩ := hE P (J.map w ⊓ I) (w.opensRange ⊔ V)
    ((isCompact_range w.continuous).union hV) (by
      rintro x (⟨y, rfl⟩ | hx)
      · obtain ⟨A, hA, hy, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := y) trivial
        refine ⟨⟨w ''ᵁ A, hA.image_of_isOpenImmersion w⟩, ⟨y, hy, rfl⟩, ?_⟩
        rw [h0 _ (him ⟨A, hA⟩)]
        have h1 := (hJ ⟨A, hA⟩).map (w.appIso A).inv.hom
        rw [← hc, Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion,
          Ideal.map_comap_of_surjective _
            (ConcreteCategory.bijective_of_isIso (w.appIso A).inv).2] at h1
        exact h1
      · obtain ⟨B, hB, hxB, hBV⟩ := exists_isAffineOpen_mem_and_subset (U := V) (x := x) hx
        refine ⟨⟨B, hB⟩, hxB, ?_⟩
        rw [h0 ⟨B, hB⟩ (le_sup_of_le_right hBV), top_of _ ⟨B, hB⟩ fun y hy => hM y (hBV hy)]
        exact ⟨{1}, by simp⟩)
  have hKw : K.comap w = J := by
    refine Eq.trans (Scheme.IdealSheafData.ext (funext fun A => ?_)) hc
    rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion,
      Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, hKe _ (him A), h0 _ (him A)]
  refine ⟨K, hK, Set.Subset.antisymm (fun x hx hxV => ?_) (fun x hx => ?_), hKw⟩
  · obtain ⟨B, hB, hxB, hBV⟩ := exists_isAffineOpen_mem_and_subset (U := V) (x := x) hxV
    refine hM x hxV ?_
    rw [SetLike.mem_coe, Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨B, hB⟩) hxB,
      hKe ⟨B, hB⟩ (le_sup_of_le_right hBV), h0 ⟨B, hB⟩ (le_sup_of_le_right hBV)] at hx
    exact (Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨B, hB⟩) hxB).2 hx
  · by_cases h : x ∈ Set.range w
    · obtain ⟨y, rfl⟩ := h
      have : y ∈ (J.support : Set W) := by rw [hs]; exact hx
      rwa [← hKw, Scheme.IdealSheafData.support_comap] at this
    · have : x ∈ (I.support : Set P) := by
        rw [hI]; exact fun h' => h'.elim h hx
      exact Scheme.IdealSheafData.support_antitone (hle.trans inf_le_right) this

end FlatteningTheory
