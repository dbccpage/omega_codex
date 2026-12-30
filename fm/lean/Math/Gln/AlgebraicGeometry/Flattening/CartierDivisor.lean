import Gln.AlgebraicGeometry.Flattening.BlowupStatements

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open scoped nonZeroDivisors

universe u

namespace FlatteningTheory

namespace CartierDivisorLocal

lemma bij {Y Z : Scheme.{u}} (j : Z ⟶ Y) [IsOpenImmersion j] (V : Y.Opens) (W : Z.Opens)
    (h : j ''ᵁ W = V) (e : W ≤ j ⁻¹ᵁ V) : Function.Bijective (j.appLE V W e).hom := by
  subst h
  rw [← Scheme.Hom.appIso_hom']
  exact ConcreteCategory.bijective_of_isIso (j.appIso W).hom

lemma shrink {Y : Scheme.{u}} (K : Y.IdealSheafData) (h : IsCartier K) (y : Y) (W : Y.Opens)
    (hy : y ∈ W) : ∃ V : Y.affineOpens, y ∈ V.1 ∧ V.1 ≤ W ∧
      ∃ a ∈ (Γ(Y, V.1))⁰, K.ideal V = Ideal.span {a} := by
  obtain ⟨V, hV, a, ha, hK⟩ := h y
  obtain ⟨f, hf, hyf⟩ := V.2.exists_basicOpen_le ⟨y, hy⟩ hV
  have := V.2.isLocalization_basicOpen f
  refine ⟨Y.affineBasicOpen f, hyf, hf, algebraMap Γ(Y, V.1) Γ(Y, Y.basicOpen f) a,
    IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers f) Γ(Y, Y.basicOpen f) ha, ?_⟩
  rw [← K.map_ideal_basicOpen V f, hK, Ideal.map_span, Set.image_singleton]
  rfl

end CartierDivisorLocal

open CartierDivisorLocal in
theorem rowCart (hC : RowComap.{u}) : CartierLocalCriterion.{u} := by
  intro Y K
  refine ⟨shrink K, fun Z j _ h z => ?_, fun h y => ?_⟩
  · obtain ⟨V, hV, hle, a, ha, hK⟩ := shrink K h (j z) j.opensRange ⟨z, rfl⟩
    have hb := bij j V.1 (j ⁻¹ᵁ V.1)
      (by rw [Scheme.Hom.image_preimage_eq_opensRange_inf, inf_eq_right.2 hle]) le_rfl
    refine ⟨⟨j ⁻¹ᵁ V.1, V.2.preimage_of_isOpenImmersion j hle⟩, hV,
      (j.appLE V.1 (j ⁻¹ᵁ V.1) le_rfl).hom a, ?_, ?_⟩
    · refine mem_nonZeroDivisors_of_injective (RingEquiv.ofBijective _ hb).symm.injective ?_
      have := (RingEquiv.ofBijective _ hb).symm_apply_apply a
      rw [RingEquiv.ofBijective_apply] at this
      rw [this]; exact ha
    · rw [hC Y Z K j V ⟨j ⁻¹ᵁ V.1, V.2.preimage_of_isOpenImmersion j hle⟩ le_rfl, hK,
        Ideal.map_span, Set.image_singleton]
  · obtain ⟨Z, j, _, ⟨z, rfl⟩, hj⟩ := h y
    obtain ⟨W, hW, a', ha, hK⟩ := hj z
    have e : W.1 ≤ j ⁻¹ᵁ j ''ᵁ W.1 := (j.preimage_image_eq W.1).ge
    have hb := bij j _ W.1 rfl e
    obtain ⟨a, rfl⟩ := hb.2 a'
    refine ⟨⟨j ''ᵁ W.1, W.2.image_of_isOpenImmersion j⟩, ⟨z, hW, rfl⟩, a,
      mem_nonZeroDivisors_of_injective hb.1 ha, ?_⟩
    rw [hC Y Z K j ⟨j ''ᵁ W.1, W.2.image_of_isOpenImmersion j⟩ W e, ← Set.image_singleton,
      ← Ideal.map_span] at hK
    rw [← Ideal.comap_map_of_bijective _ hb (I := K.ideal ⟨_, W.2.image_of_isOpenImmersion j⟩),
      hK, Ideal.comap_map_of_bijective _ hb]

end FlatteningTheory
