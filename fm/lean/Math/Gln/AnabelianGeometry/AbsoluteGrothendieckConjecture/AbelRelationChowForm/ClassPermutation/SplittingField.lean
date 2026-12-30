import Mathlib

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.Lx
open Polynomial
noncomputable section

theorem exists_splitting_field_of_permuted_finset {CC : Type} [Field CC] [CharZero CC] (F0 : Type) [Field F0] (ι : F0 →+* CC) (T : Finset CC)
    (Γ : Subgroup (RingAut CC)) (hT : ∀ σ ∈ Γ, ∀ t ∈ T, σ t ∈ T) (hι : ∀ σ ∈ Γ, ∀ f, σ (ι f) = ι f)
    (hfix : ∀ c, (∀ σ ∈ Γ, σ c = c) → c ∈ Set.range ι) :
    ∃ (HH : Type) (_ : Field HH) (_ : Algebra F0 HH) (_ : FiniteDimensional F0 HH) (_ : IsGalois F0 HH)
      (j : HH →+* CC), (∀ f, j (algebraMap F0 HH f) = ι f) ∧ (∀ t ∈ T, ∃ a, j a = t) ∧
      (∀ a, j a ∈ Subfield.closure (Set.range ι ∪ (T : Set CC))) ∧
      ∀ s : HH ≃ₐ[F0] HH, ∃ σ ∈ Γ, ∀ a, j (s a) = σ (j a) := by
  classical
  let _ : Algebra F0 CC := ι.toAlgebra
  have : CharZero F0 := ι.charZero
  have hq : (∏ t ∈ T, (X - C t)) ∈ lifts ι := by
    rw [lifts_iff_coeff_lifts]
    refine fun n => hfix _ fun σ hσ => ?_
    have h1 : (∏ t ∈ T, (X - C t)).map (σ : CC →+* CC) = ∏ t ∈ T, (X - C t) := by
      rw [Polynomial.map_prod]
      simp only [Polynomial.map_sub, map_X, map_C]
      refine Finset.prod_bij (fun t _ => σ t) (hT σ hσ) (fun a _ b _ h => σ.injective h) (fun b hb => ?_)
        fun _ _ => rfl
      exact ⟨σ.symm b, hT σ⁻¹ (Γ.inv_mem hσ) b hb, σ.apply_symm_apply b⟩
    conv_rhs => rw [← h1, coeff_map]
    rfl
  obtain ⟨q, hq1⟩ := (mem_lifts _).1 hq
  have hm : (∏ t ∈ T, (X - C t)).Monic := monic_prod_of_monic _ _ fun t _ => monic_X_sub_C t
  have hq0 : q ≠ 0 := by rintro rfl; exact hm.ne_zero (by rw [← hq1, Polynomial.map_zero])
  have hroot : q.rootSet CC = T := by
    ext t
    rw [mem_rootSet, aeval_def, eval₂_eq_eval_map]
    change _ ∧ eval t (q.map ι) = 0 ↔ _
    simp [hq1, hq0, eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero]
  have hsp : (q.map (algebraMap F0 CC)).Splits := by
    change (q.map ι).Splits
    rw [hq1]
    exact Splits.prod fun t _ => Splits.X_sub_C t
  let HH := IntermediateField.adjoin F0 (q.rootSet CC)
  have hS : IsSplittingField F0 HH q := IntermediateField.adjoin_rootSet_isSplittingField hsp
  have hfd : FiniteDimensional F0 HH := IsSplittingField.finiteDimensional HH q
  have hn : Normal F0 HH := Normal.of_isSplittingField q
  have hG : IsGalois F0 HH := ⟨⟩
  let al : Γ → CC ≃ₐ[F0] CC := fun σ => { σ.1 with commutes' := hι σ.1 σ.2 }
  let r : Γ →* (HH ≃ₐ[F0] HH) :=
    { toFun := fun σ => (al σ).restrictNormal HH
      map_one' := AlgEquiv.ext fun a => Subtype.ext ((al 1).restrictNormal_commutes HH a)
      map_mul' := fun σ τ => AlgEquiv.ext fun a => Subtype.ext (by
        have h1 := (al (σ * τ)).restrictNormal_commutes HH a
        have h2 := (al σ).restrictNormal_commutes HH ((al τ).restrictNormal HH a)
        rw [(al τ).restrictNormal_commutes HH a] at h2
        exact h1.trans h2.symm) }
  have hbot : IntermediateField.fixedField r.range = ⊥ := by
    refine eq_bot_iff.2 fun a ha => ?_
    obtain ⟨f, hf⟩ := hfix a fun σ hσ => by
      have h1 := (al ⟨σ, hσ⟩).restrictNormal_commutes HH a
      have h2 : r ⟨σ, hσ⟩ a = a := ha ⟨_, ⟨σ, hσ⟩, rfl⟩
      exact h1.symm.trans (congrArg Subtype.val h2)
    exact ⟨f, Subtype.ext hf⟩
  have htop : r.range = ⊤ := by
    rw [← IntermediateField.fixingSubgroup_fixedField r.range, hbot, IntermediateField.fixingSubgroup_bot]
  refine ⟨HH, inferInstance, inferInstance, hfd, hG, HH.val.toRingHom, fun _ => rfl,
    fun t ht => ⟨⟨t, IntermediateField.subset_adjoin _ _ (hroot ▸ ht)⟩, rfl⟩, fun a => ?_, fun s => ?_⟩
  · rw [← hroot]; exact a.2
  · obtain ⟨σ, rfl⟩ : s ∈ r.range := htop ▸ Subgroup.mem_top s
    exact ⟨σ.1, σ.2, fun a => (al σ).restrictNormal_commutes HH a⟩
end
end AbsoluteGrothendieck.PointsSpecialisationsForms.Lx
