import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.AlgebraicBaseChange.Sections

noncomputable section

open Classical

namespace PadicSections.G.BaseChangeAdjoin

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.BaseChangeConstants PadicSections.G.BaseChangeSections₂

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem adjoin_coe_adjoin_eq_adjoin (t : Set Ω) :
    IntermediateField.adjoin k (IntermediateField.adjoin K t : Set Ω) = IntermediateField.adjoin k t := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    have : IntermediateField.adjoin K t ≤ (IntermediateField.adjoin k t).restrictScalars K := by
      rw [IntermediateField.adjoin_le_iff]; intro y hy; exact IntermediateField.subset_adjoin k t hy
    exact fun x hx => this hx
  · exact IntermediateField.adjoin.mono _ _ _ (IntermediateField.subset_adjoin K t)

theorem fg_up (S : IntermediateField K Ω) (h : S.FG) : (IntermediateField.adjoin k (S : Set Ω)).FG := by
  obtain ⟨t, ht⟩ := h
  exact ⟨t, by rw [← ht, adjoin_coe_adjoin_eq_adjoin]⟩

theorem bot_up : IntermediateField.adjoin k ((⊥ : IntermediateField K Ω) : Set Ω) = ⊥ := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    intro x hx
    rw [SetLike.mem_coe, IntermediateField.mem_bot] at hx
    obtain ⟨c, rfl⟩ := hx
    rw [SetLike.mem_coe, IntermediateField.mem_bot]
    exact ⟨algebraMap K k c, (IsScalarTower.algebraMap_apply K k Ω c).symm⟩
  · exact bot_le

def fixF (σ : Ω ≃ₐ[k] Ω) : IntermediateField k Ω where
  carrier := {a | σ a = a}
  mul_mem' := by intro a b ha hb; simp only [Set.mem_ofPred_eq] at *; rw [map_mul, ha, hb]
  add_mem' := by intro a b ha hb; simp only [Set.mem_ofPred_eq] at *; rw [map_add, ha, hb]
  algebraMap_mem' := fun c => σ.commutes c
  inv_mem' := by intro a ha; simp only [Set.mem_ofPred_eq] at *; rw [map_inv₀, ha]

theorem fix_adj (σ : Ω ≃ₐ[k] Ω) (S : Set Ω) (h : ∀ a ∈ S, σ a = a) :
    ∀ a ∈ IntermediateField.adjoin k S, σ a = a := by
  have : IntermediateField.adjoin k S ≤ fixF σ := by
    rw [IntermediateField.adjoin_le_iff]; exact fun a ha => h a ha
  exact fun a ha => this ha

theorem map_up (σ : Ω ≃ₐ[k] Ω) (S : IntermediateField K Ω) :
    IntermediateField.adjoin k ((S.map (restrictScalarsAutHom K k Ω σ).toAlgHom : IntermediateField K Ω) : Set Ω) =
      (IntermediateField.adjoin k (S : Set Ω)).map σ.toAlgHom := by
  rw [IntermediateField.adjoin_map, IntermediateField.coe_map]
  rfl

theorem le_up (S : IntermediateField K Ω) : S ≤ (IntermediateField.adjoin k (S : Set Ω)).restrictScalars K :=
  fun x hx => IntermediateField.subset_adjoin k _ hx

theorem le_up_iff (S : IntermediateField K Ω) (L : IntermediateField k Ω) :
    IntermediateField.adjoin k (S : Set Ω) ≤ L ↔ S ≤ L.restrictScalars K := by
  rw [IntermediateField.adjoin_le_iff]
  exact Iff.rfl

theorem specialization_over_iff_restrictScalars (s : Sp Ω) (L : IntermediateField k Ω) : s.IsSpecializationOver L ↔ s.IsSpecializationOver (L.restrictScalars K) := Iff.rfl

theorem ov_k0_self_iff (s : Sp Ω) : s.IsSpecializationOver (k0 k k Ω) ↔ s.IsSpecializationOver (k0 K k Ω) := by
  rw [specialization_over_iff_restrictScalars (K := K), restrictScalars_base_field]

theorem fx_upk_k0_iff (T : ThetaVarietyData K Ω) (X : T.M) : (ThetaDataBaseChange.thetaDataAlgebraicBaseChange k T).IsFixedOverSubfield (k0 k k Ω) X ↔ T.IsFixedOverSubfield (k0 K k Ω) X := by
  rw [fixed_algebraicBaseChange_iff, restrictScalars_base_field]

theorem sec_k0 (T : ThetaVarietyData K Ω) (n : ℕ) (A : T.M) :
    (ThetaDataBaseChange.thetaDataAlgebraicBaseChange k T).Sec (k0 k k Ω) n A = T.Sec (k0 K k Ω) n A := by
  rw [sec_eq, restrictScalars_base_field]

theorem gen_k0 (T : ThetaVarietyData K Ω) (h : ℕ) (X : T.M) : (ThetaDataBaseChange.thetaDataAlgebraicBaseChange k T).Gen h (k0 k k Ω) X ↔ T.Gen h (k0 K k Ω) X := by
  rw [gen_iff, restrictScalars_base_field]

theorem sections_algebraicBaseChange_eq (T : ThetaVarietyData K Ω) (L : IntermediateField k Ω) (A : T.M) :
    (ThetaDataBaseChange.thetaDataAlgebraicBaseChange k T).LevelOneThetaSections L A = T.LevelOneThetaSections (L.restrictScalars K) A := by
  ext f
  simp only [ThetaVarietyData.LevelOneThetaSections, Set.mem_ofPred_eq]
  refine forall_congr' fun B => ?_
  refine imp_congr (fixed_algebraicBaseChange_iff T L B) ?_
  exact Iff.of_eq (congrArg (fun S : Set (T.M → Ω) => (fun X : T.M => f X * T.ϑ (X + (show T.M from B))) ∈ S) (sec_eq T L 2 (A + (show T.M from B))))

theorem sup_up (S S' : IntermediateField K Ω) :
    S ⊔ S' ≤ (IntermediateField.adjoin k (S : Set Ω) ⊔ IntermediateField.adjoin k (S' : Set Ω)).restrictScalars K :=
  sup_le (fun x hx => (le_sup_left : _ ≤ IntermediateField.adjoin k (S : Set Ω) ⊔ _) (le_up S hx))
    (fun x hx => (le_sup_right : _ ≤ _ ⊔ IntermediateField.adjoin k (S' : Set Ω)) (le_up S' hx))

theorem iSup_up {r : ℕ} (S : Fin r → IntermediateField K Ω) :
    (⨆ j, S j) ≤ (⨆ j, IntermediateField.adjoin k (S j : Set Ω)).restrictScalars K :=
  iSup_le fun j x hx =>
    (le_iSup (fun j => IntermediateField.adjoin k (S j : Set Ω)) j) (le_up (S j) hx)

end PadicSections.G.BaseChangeAdjoin
