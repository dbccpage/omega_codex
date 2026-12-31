import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.GaussFields.OpenSubgroups

noncomputable section

namespace AbsoluteGrothendieck.W71.GaussFieldEmbeddings

open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Polynomial
open scoped IntermediateField

variable {p : ℕ} [Fact p.Prime] {g : ℕ} (G : GaussField₂ p g)

theorem exists_genOver_fixer_eq_natDegree_eq_index (hE : GaussFieldAbelConverse.ExtensionStatement) (hD : GaussFieldAbelConverse.IntegralGeneratorDifferentBound) (W : Subgroup G.De) (hW : G.HoldsOnOpenGaussSubgroup (· ∈ W)) :
    W.index ≠ 0 ∧ ∃ (L : Subfield G.CC) (x : G.CC) (F : Polynomial G.CC), GaussFieldAbelConverse.GenOver G.FF L x F ∧
      F.natDegree = W.index ∧ ∀ σ : G.De, (∀ a ∈ L, σ.1 a = a) ↔ σ ∈ W := by
  classical
  obtain ⟨T, hT, hTW⟩ := hW
  obtain ⟨N, hfin, hgal, hTN⟩ := GaussFieldAbelConverse.KummerKrasner.exists_finite_galois_containing_finset₂ G.FF T hT
  let r : G.De →* (N ≃ₐ[G.FF] N) := (AlgEquiv.restrictNormalHom N).comp (toGaussFieldAlgEquiv G)
  have hr : ∀ σ (z : N), ((r σ z : N) : G.CC) = σ.1 z := fun σ z =>
    AlgEquiv.restrictNormalHom_apply N _ z
  have hsurj : Function.Surjective r := fun τ => by
    obtain ⟨σ, hσ⟩ := exists_lift_algEquiv_of_finiteDimensional G hE N τ
    exact ⟨σ, AlgEquiv.ext fun z => Subtype.ext (by rw [hr, hσ])⟩
  have hker : ∀ σ, r σ = 1 → σ ∈ W := fun σ h1 => hTW σ fun s hs => by
    have := hr σ ⟨s, hTN s hs⟩
    rw [h1] at this
    exact this.symm
  set H := W.map r
  have hWH : ∀ σ, σ ∈ W ↔ r σ ∈ H := fun σ => ⟨fun h => ⟨σ, h, rfl⟩, fun ⟨w, hw, he⟩ => by
    have h2 : w⁻¹ * σ ∈ W := hker _ (by rw [map_mul, map_inv, he, inv_mul_cancel])
    simpa using W.mul_mem hw h2⟩
  have hWc : W = H.comap r := Subgroup.ext fun σ => hWH σ
  have hidx : W.index = H.index := by rw [hWc, Subgroup.index_comap_of_surjective H hsurj]
  refine ⟨by rw [hidx]; exact Subgroup.index_ne_zero_of_finite, ?_⟩
  set L' := IntermediateField.fixedField H
  have hfr : Module.finrank G.FF L' = H.index := by
    rw [IntermediateField.finrank_eq_fixingSubgroup_index, IntermediateField.fixingSubgroup_fixedField]
  obtain ⟨α, hαL, hL'⟩ : ∃ α : N, α ∈ L' ∧ L' = G.FF⟮α⟯ := by
    obtain ⟨α, hα⟩ := Field.exists_primitive_element G.FF L'
    exact ⟨α, α.2, by rw [← IntermediateField.lift_adjoin_simple, hα, IntermediateField.lift_top]⟩
  set x0 : G.CC := (α : G.CC) with hx0d
  have hx0i : IsIntegral G.FF x0 :=
    (Algebra.IsIntegral.isIntegral (R := G.FF) α).map (IsScalarTower.toAlgHom G.FF N G.CC)
  have hx0 : isAlgebraicOverSubfield G.FF x0 := isAlgebraicOverSubfield_iff_isIntegral.2 hx0i
  obtain ⟨x, F, hG, -⟩ := hD p G.CC G.C' G.FF x0 G.norm_p G.C'_alg (constants_le_FF G) (isClosed_FF₂ G)
    G.dense hx0
  set L := Subfield.closure ((G.FF : Set G.CC) ∪ {x0})
  have e2 : (G.FF⟮α⟯).map N.val = G.FF⟮x0⟯ := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]; rfl
  have hyL : ∀ y : N, y ∈ L' → (y : G.CC) ∈ L := fun y hy => by
    have h1 : (y : G.CC) ∈ (G.FF⟮x0⟯).toSubfield := by
      rw [← e2]; exact ⟨y, hL' ▸ hy, rfl⟩
    rwa [GaussFieldAbelConverse.KummerKrasner.adjoin_simple_toSubfield_eq_closure] at h1
  have hfixL : ∀ σ : G.De, σ.1 x0 = x0 → ∀ a ∈ L, σ.1 a = a := by
    intro σ h0 a ha
    have hle : L ≤ (σ.1 : G.CC →+* G.CC).eqLocusField (RingHom.id G.CC) := by
      rw [Subfield.closure_le]
      rintro b (hb | hb)
      · exact σ.2.2 b hb
      · rw [Set.mem_singleton_iff.1 hb]; exact h0
    exact hle ha
  refine ⟨L, x, F, hG, ?_, fun σ => ⟨fun hσ => ?_, fun hσ => ?_⟩⟩
  · have hxi := GaussFieldAbelConverse.KummerKrasner.isIntegral_of_genOver hG
    rw [GaussFieldAbelConverse.KummerKrasner.natDegree_eq_minpoly_of_genOver hG, ← IntermediateField.adjoin.finrank hxi, hidx, ← hfr]
    have e1 : G.FF⟮x⟯ = G.FF⟮x0⟯ := by
      rw [← IntermediateField.toSubfield_inj, GaussFieldAbelConverse.KummerKrasner.adjoin_simple_toSubfield_eq_closure, GaussFieldAbelConverse.KummerKrasner.adjoin_simple_toSubfield_eq_closure,
        ← hG.2.2.2.2]
    rw [e1, ← e2, hL']
    exact (LinearEquiv.finrank_eq ((G.FF⟮α⟯).equivMap N.val).toLinearEquiv).symm
  · have h0 : σ.1 x0 = x0 := hσ x0 (Subfield.subset_closure (Or.inr rfl))
    rw [hWH, ← IntermediateField.fixingSubgroup_fixedField H]
    refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun y hy => Subtype.ext ?_
    rw [hr]
    exact hfixL σ h0 _ (hyL y hy)
  · rw [hWH, ← IntermediateField.fixingSubgroup_fixedField H] at hσ
    have h1 := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ α hαL
    have h0 : σ.1 x0 = x0 := by
      rw [hx0d, ← hr σ α]
      exact congrArg Subtype.val h1
    exact hfixL σ h0

end AbsoluteGrothendieck.W71.GaussFieldEmbeddings
