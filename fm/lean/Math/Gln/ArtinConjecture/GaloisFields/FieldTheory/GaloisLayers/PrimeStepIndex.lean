import Gln.ArtinConjecture.GaloisFields.FieldTheory.GaloisLayers.IntermediateChains
set_option autoImplicit false
open DworkFamily.St
noncomputable section
namespace ArtinGaloisProofs.layer

theorem gal_anti {A B : Fld} (h : A ≤ B) : DworkFamily.St.Gal B ≤ DworkFamily.St.Gal A :=
  IntermediateField.fixingSubgroup_antitone h

theorem gal_sup (A B : Fld) : DworkFamily.St.Gal (A ⊔ B) = DworkFamily.St.Gal A ⊓ DworkFamily.St.Gal B :=
  IntermediateField.fixingSubgroup_sup

theorem le_of_gal {A B : Fld} (h : DworkFamily.St.Gal B ≤ DworkFamily.St.Gal A) : A ≤ B :=
  calc A = IntermediateField.fixedField (DworkFamily.St.Gal A) := (InfiniteGalois.fixedField_fixingSubgroup A).symm
    _ ≤ IntermediateField.fixedField (DworkFamily.St.Gal B) := IntermediateField.fixedField_antitone h
    _ = B := InfiniteGalois.fixedField_fixingSubgroup B

theorem le_normalizer {k' L : Fld} (h : k' ≤ L) (hg : letI := ArtinGalois.alg h; IsGalois k' L) :
    DworkFamily.St.Gal k' ≤ Subgroup.normalizer (DworkFamily.St.Gal L : Set AbsGaloisRat) :=
  (Subgroup.normal_subgroupOf_iff_le_normalizer (gal_anti h)).1
    (ArtinGaloisProofs.layerMult.gal_normal h hg le_rfl h)

theorem decomp {k' L E : Fld} [FiniteDimensional ℚ L] (h : k' ≤ L) (hg : letI := ArtinGalois.alg h; IsGalois k' L)
    (hE : k' ≤ E) {σ : AbsGaloisRat} (hσ : σ ∈ DworkFamily.St.Gal (L ⊓ E)) :
    ∃ τ ∈ DworkFamily.St.Gal E, ∃ l ∈ DworkFamily.St.Gal L, τ * l = σ := by
  have hN : DworkFamily.St.Gal E ≤ Subgroup.normalizer (DworkFamily.St.Gal L : Set AbsGaloisRat) := (gal_anti hE).trans (le_normalizer h hg)
  have h1 := ArtinGaloisProofs.layerMult.gal_fixedField (L := L) (DworkFamily.St.Gal E ⊔ DworkFamily.St.Gal L) le_sup_right
  have h2 : IntermediateField.fixedField (DworkFamily.St.Gal E ⊔ DworkFamily.St.Gal L) = L ⊓ E := by
    apply le_antisymm
    · refine le_inf ?_ ?_
      · calc _ ≤ IntermediateField.fixedField (DworkFamily.St.Gal L) := IntermediateField.fixedField_antitone le_sup_right
          _ = L := InfiniteGalois.fixedField_fixingSubgroup L
      · calc _ ≤ IntermediateField.fixedField (DworkFamily.St.Gal E) := IntermediateField.fixedField_antitone le_sup_left
          _ = E := InfiniteGalois.fixedField_fixingSubgroup E
    · rw [IntermediateField.le_iff_le]
      exact sup_le (gal_anti inf_le_right) (gal_anti inf_le_left)
  have hK : DworkFamily.St.Gal (L ⊓ E) = DworkFamily.St.Gal E ⊔ DworkFamily.St.Gal L := by rw [← h2]; exact h1
  have hσ' : σ ∈ ((DworkFamily.St.Gal E ⊔ DworkFamily.St.Gal L : Subgroup AbsGaloisRat) : Set AbsGaloisRat) := hK ▸ hσ
  rw [Subgroup.coe_mul_of_left_le_normalizer_right _ _ hN] at hσ'
  obtain ⟨τ, hτ, l, hl, e⟩ := hσ'
  exact ⟨τ, hτ, l, hl, e⟩

theorem lcs_le {Q P N : Subgroup AbsGaloisRat} (hPQ : P ≤ Q) (hn : (N.subgroupOf Q).Normal)
    (hdec : ∀ σ ∈ Q, ∃ τ ∈ P, ∃ l ∈ N, τ * l = σ) (m : ℕ) (hm : P.lowerCentralSeries m ≤ N) :
    Q.lowerCentralSeries m ≤ N := by
  have := hn
  have hP : (P.subgroupOf Q).map (QuotientGroup.mk' (N.subgroupOf Q)) = ⊤ := by
    rw [eq_top_iff]
    rintro x -
    obtain ⟨q, rfl⟩ := QuotientGroup.mk'_surjective (N.subgroupOf Q) x
    obtain ⟨τ, hτ, l, hl, e⟩ := hdec q q.2
    refine ⟨⟨τ, hPQ hτ⟩, Subgroup.mem_subgroupOf.2 hτ, ?_⟩
    rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq, Subgroup.mem_subgroupOf]
    have : (((⟨τ, hPQ hτ⟩ : Q)⁻¹ * q : Q) : AbsGaloisRat) = l := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, ← e, inv_mul_cancel_left]
    rw [this]; exact hl
  have hP2 : (P.subgroupOf Q).lowerCentralSeries m ≤ N.subgroupOf Q := by
    intro x hx
    rw [Subgroup.mem_subgroupOf]
    apply hm
    have := Subgroup.mem_map_of_mem Q.subtype hx
    rw [Subgroup.map_lowerCentralSeries, Subgroup.subgroupOf_map_subtype, inf_eq_left.2 hPQ] at this
    exact this
  have e1 : ((⊤ : Subgroup Q).lowerCentralSeries m).map (QuotientGroup.mk' (N.subgroupOf Q)) = ⊥ := by
    rw [Subgroup.map_lowerCentralSeries,
      Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _), ← hP,
      ← Subgroup.map_lowerCentralSeries, eq_bot_iff]
    refine (Subgroup.map_mono hP2).trans ?_
    rintro _ ⟨y, hy, rfl⟩
    rw [Subgroup.mem_bot, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    exact hy
  intro x hx
  rw [← Subgroup.top_subtype_lowerCentralSeries] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  have hy' : QuotientGroup.mk' (N.subgroupOf Q) y ∈ (⊥ : Subgroup _) := e1 ▸ Subgroup.mem_map_of_mem _ hy
  rw [Subgroup.mem_bot, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hy'
  exact Subgroup.mem_subgroupOf.1 hy'

theorem eq_sup {k' L F M'' : Fld} [FiniteDimensional ℚ L] (h : k' ≤ L) (hg : letI := ArtinGalois.alg h; IsGalois k' L)
    (hk : k' ≤ M'') (hF : F ≤ M'') (hM : M'' ≤ L ⊔ F) : M'' = (L ⊓ M'') ⊔ F := by
  refine le_antisymm ?_ (sup_le inf_le_right hF)
  apply le_of_gal
  intro σ hσ
  rw [gal_sup, Subgroup.mem_inf] at hσ
  obtain ⟨τ, hτ, l, hl, rfl⟩ := decomp h hg hk hσ.1
  have hτF : τ ∈ DworkFamily.St.Gal F := gal_anti hF hτ
  have hlF : l ∈ DworkFamily.St.Gal F := by
    have := mul_mem (inv_mem hτF) hσ.2
    simpa only [inv_mul_cancel_left] using this
  have hl' : l ∈ DworkFamily.St.Gal M'' := gal_anti hM (by rw [gal_sup]; exact ⟨hl, hlF⟩)
  exact mul_mem hτ hl'

theorem step_index {B C E : Fld} [NumberField B] [NumberField C] (hBC : B ≤ C) (hBE : B ≤ E)
    (hg : letI := ArtinGalois.alg hBC; IsGalois B C) (hp : (letI := ArtinGalois.alg hBC; Module.finrank B C).Prime) :
    ((DworkFamily.St.Gal (E ⊔ C)).subgroupOf (DworkFamily.St.Gal E)).Normal ∧
      ((DworkFamily.St.Gal (E ⊔ C)).relIndex (DworkFamily.St.Gal E) = 1 ∨
        ((DworkFamily.St.Gal (E ⊔ C)).relIndex (DworkFamily.St.Gal E)).Prime) := by
  have hEB : DworkFamily.St.Gal E ≤ DworkFamily.St.Gal B := gal_anti hBE
  have hnorm := le_normalizer hBC hg
  rw [gal_sup]
  refine ⟨?_, ?_⟩
  · rw [Subgroup.normal_subgroupOf_iff_le_normalizer inf_le_left]
    intro g hgE
    rw [Subgroup.mem_normalizer_iff]
    intro x
    have a1 := (Subgroup.mem_normalizer_iff.1 (Subgroup.le_normalizer hgE)) x
    have a2 := (Subgroup.mem_normalizer_iff.1 (hnorm (hEB hgE))) x
    rw [Subgroup.mem_inf, Subgroup.mem_inf, a1, a2]
  · rw [inf_comm, Subgroup.inf_relIndex_right]
    have hpr : ((DworkFamily.St.Gal C).relIndex (DworkFamily.St.Gal B)).Prime := (ArtinGaloisProofs.layerMult.finrank_eq hBC) ▸ hp
    have : ((DworkFamily.St.Gal C).subgroupOf (DworkFamily.St.Gal B)).Normal := ArtinGaloisProofs.layerMult.gal_normal hBC hg le_rfl hBC
    have hd : (DworkFamily.St.Gal C).relIndex (DworkFamily.St.Gal E) ∣ (DworkFamily.St.Gal C).relIndex (DworkFamily.St.Gal B) := by
      rw [← Subgroup.relIndex_subgroupOf hEB]
      exact Subgroup.relIndex_dvd_index_of_normal _ _
    rcases hpr.eq_one_or_self_of_dvd _ hd with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (h1 ▸ hpr)

end ArtinGaloisProofs.layer
