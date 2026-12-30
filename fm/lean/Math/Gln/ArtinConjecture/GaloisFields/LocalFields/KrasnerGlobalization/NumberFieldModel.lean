import Gln.ArtinConjecture.GaloisFields.LocalFields.KrasnerGlobalization.UniquePlace
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField Polynomial
open scoped IntermediateField
noncomputable section
namespace ArtinGaloisProofs.KrasnerLocalFields
open LocalCorrespondence LocalCorrespondence.LF

theorem field_of (F : DworkFamily.St.Fld) [NumberField F] (v : RamanujanSelberg.Pl F) (a0 : (lf v).Kb) :
    ∃ (K : DworkFamily.St.Fld) (_ : NumberField K) (h : F ≤ K) (σ : K →+* (lf v).Kb) (k0 : K),
      (letI := ArtinGalois.Top.alg h; ArtinGalois.InducedFamilyCharacter.IsEmbeddingOver v σ) ∧
      (∀ w : (lf v).W, w.1.1 a0 = a0 ↔ ∀ k, w.1.1 (σ k) = σ k) ∧
      (letI := ArtinGalois.Top.alg h; Module.finrank F K ≤ Module.finrank (lf v).K (lf v).K⟮σ k0⟯) := by
  have := LocalCorrespondence.KrasnerRootRange.charZero (lf v)
  obtain ⟨g₀, hm, hdeg, β, hβ, hadj⟩ := krasner_exists_root_adjoin_eq (lf v) a0
  let ι : DworkFamily.St.Qb →ₐ[F] (lf v).Kb := IsAlgClosed.lift
  obtain ⟨yb, hyb⟩ := LocalCorrespondence.KrasnerRootRange.root_range (lf v) (ι : DworkFamily.St.Qb →+* (lf v).Kb) hm.ne_zero hβ
  have hyb' : ι yb = β := hyb
  let s : Set DworkFamily.St.Qb := (F : Set DworkFamily.St.Qb) ∪ {yb}
  let K : DworkFamily.St.Fld := IntermediateField.adjoin ℚ s
  have hle : F ≤ K := fun z hz => IntermediateField.subset_adjoin ℚ s (Or.inl hz)
  have hyK : yb ∈ K := IntermediateField.subset_adjoin ℚ s (Or.inr rfl)
  have fdK : FiniteDimensional ℚ K := by
    show FiniteDimensional ℚ (IntermediateField.adjoin ℚ s)
    rw [IntermediateField.adjoin_union, IntermediateField.adjoin_self]
    have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {yb}) :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral yb)
    exact IntermediateField.finiteDimensional_sup _ _
  have nfK : NumberField K := @NumberField.mk K _ inferInstance fdK
  letI := ArtinGalois.Top.alg hle
  let σ : K →+* (lf v).Kb := (ι : DworkFamily.St.Qb →+* (lf v).Kb).comp (algebraMap K DworkFamily.St.Qb)
  have hσk : σ ⟨yb, hyK⟩ = β := hyb'
  have hιF : ∀ (z : DworkFamily.St.Qb) (hz : z ∈ F), ι z = algebraMap (lf v).K (lf v).Kb (algebraMap F (lf v).K ⟨z, hz⟩) := by
    intro z hz
    have h := ι.commutes (⟨z, hz⟩ : F)
    rw [IsScalarTower.algebraMap_apply F (lf v).K (lf v).Kb] at h
    exact h
  refine ⟨K, nfK, hle, σ, ⟨yb, hyK⟩, ?_, ?_, ?_⟩
  · intro a
    exact hιF a.1 a.2
  · intro w
    have hCZ : CharZero (lf v).Kb := charZero_of_injective_algebraMap (algebraMap (lf v).K (lf v).Kb).injective
    constructor
    · intro ha
      have hb : w.1.1 β = β := fix_adjoin w.1.1 a0 ha (by rw [hadj]; exact IntermediateField.mem_adjoin_simple_self _ _)
      have e : ((w.1.1 : (lf v).Kb →+* (lf v).Kb).comp (ι : DworkFamily.St.Qb →+* (lf v).Kb)).toRatAlgHom.comp
          (IntermediateField.adjoin ℚ s).val = (ι : DworkFamily.St.Qb →+* (lf v).Kb).toRatAlgHom.comp (IntermediateField.adjoin ℚ s).val :=
        IntermediateField.adjoin_algHom_ext _ fun z hz => by
          show w.1.1 (ι z) = ι z
          rcases hz with hz | hz
          · rw [hιF z hz]; exact w.1.1.commutes _
          · rw [Set.mem_singleton_iff.1 hz, hyb']; exact hb
      intro k
      exact DFunLike.congr_fun e k
    · intro hk
      have hb : w.1.1 β = β := by rw [← hσk]; exact hk ⟨yb, hyK⟩
      exact fix_adjoin w.1.1 β hb (by rw [← hadj]; exact IntermediateField.mem_adjoin_simple_self _ _)
  · rw [hσk]
    have hia : IsIntegral (lf v).K a0 := Algebra.IsIntegral.isIntegral a0
    have h1 : Module.finrank (lf v).K (lf v).K⟮β⟯ = g₀.natDegree := by
      rw [← hadj, IntermediateField.adjoin.finrank hia, hdeg]
    rw [h1]
    have hy0 : aeval yb g₀ = 0 := by
      apply ι.toRingHom.injective
      rw [map_zero]
      show ι (aeval yb g₀) = 0
      rw [← Polynomial.aeval_algHom_apply, hyb', ← Polynomial.aeval_map_algebraMap (lf v).K]
      exact hβ
    have hiy : IsIntegral F yb := Algebra.IsIntegral.isIntegral yb
    have hle2 : IntermediateField.extendScalars hle ≤ IntermediateField.adjoin F {yb} := by
      rw [IntermediateField.extendScalars_adjoin hle, IntermediateField.adjoin_le_iff]
      rintro z (hz | hz)
      · exact IntermediateField.algebraMap_mem _ (⟨z, hz⟩ : F)
      · rw [Set.mem_singleton_iff.1 hz]; exact IntermediateField.mem_adjoin_simple_self _ _
    have : FiniteDimensional F (IntermediateField.adjoin F {yb}) := IntermediateField.adjoin.finiteDimensional hiy
    have h2 := IntermediateField.finrank_le_of_le_right hle2
    rw [IntermediateField.adjoin.finrank hiy] at h2
    have h3 : (minpoly F yb).natDegree ≤ g₀.natDegree := natDegree_le_of_dvd (minpoly.dvd F yb hy0) hm.ne_zero
    let L : K ≃ₗ[F] IntermediateField.extendScalars hle :=
      { toFun := fun k => ⟨k.1, k.2⟩
        invFun := fun k => ⟨k.1, k.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have h4 : Module.finrank F K = Module.finrank F (IntermediateField.extendScalars hle) := L.finrank_eq
    omega

end ArtinGaloisProofs.KrasnerLocalFields
