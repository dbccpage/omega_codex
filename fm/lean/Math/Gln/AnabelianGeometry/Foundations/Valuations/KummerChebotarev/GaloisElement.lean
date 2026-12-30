import Mathlib
import Gln.AnabelianGeometry.Foundations.GroupTheory.SubgroupCovering.Main
import Gln.AnabelianGeometry.Foundations.Valuations.KummerChebotarev.GaloisLargeIndex

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem exists_finite_galois_intermediateField_algEquiv {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω] [IsAlgClosed Ω]
    [Algebra.IsIntegral E Ω]
    (l : ℕ) (hl : l.Prime) (hlΩ : (l : Ω) ≠ 0) (L' : IntermediateField E Ω)
    (h : Ω) (hh0 : h ≠ 0) (hsep : IsSeparable E h) (c₀ : E) (hc0 : c₀ ≠ 0)
    (b m : ℕ) (ω : E) (hω : IsPrimitiveRoot ω (l ^ b))
    (hdeg : (minpoly E h).natDegree < l ^ (b - m))
    (hroots : ∀ r : Ω, aeval r (minpoly E h) = 0 →
      r ∈ L' ∧ ∀ v ∈ L', v ^ (l ^ m) ≠ r / algebraMap E Ω c₀) :
    ∃ K₁ : IntermediateField E Ω, FiniteDimensional E K₁ ∧ IsGalois E K₁ ∧
      ∃ g₀ : K₁, (g₀ : Ω) = h ∧ ∃ σ : K₁ ≃ₐ[E] K₁,
        ∀ τ : K₁ ≃ₐ[E] K₁, σ (τ g₀) = τ g₀ ∧
          ∃ y : K₁, y ^ (l ^ b) * algebraMap E K₁ c₀ = τ g₀ ∧ σ y ≠ y := by
  classical
  set f := minpoly E h with hf
  have hint : IsIntegral E h := hsep.isIntegral
  set s : Finset Ω := (f.rootSet Ω).toFinset with hs
  have hsmem : ∀ r, r ∈ s ↔ aeval r f = 0 := fun r => by
    rw [hs, Set.mem_toFinset, mem_rootSet]
    exact and_iff_right (minpoly.ne_zero hint)
  have hscard : s.card = f.natDegree := by
    rw [hs, Set.toFinset_card]
    exact card_rootSet_eq_natDegree hsep (IsAlgClosed.splits _)
  have hfr : ∀ r ∈ s, f = minpoly E r := fun r hr =>
    minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hint) ((hsmem r).mp hr)
      (minpoly.monic hint)
  have hRsep : ∀ r ∈ s, IsSeparable E r := fun r hr => by
    unfold IsSeparable; rw [← hfr r hr]; exact hsep
  have hRne : ∀ r ∈ s, r ≠ 0 := by
    rintro r hr rfl
    have h1 := hfr 0 hr
    rw [minpoly.zero] at h1
    have h2 := minpoly.aeval E h
    rw [← hf, h1, aeval_X] at h2
    exact hh0 h2
  have hc0' : algebraMap E Ω c₀ ≠ 0 := (_root_.map_ne_zero _).mpr hc0
  have hN : 0 < l ^ b := pow_pos hl.pos b
  choose yf hyf using fun r : Ω => IsAlgClosed.exists_pow_nat_eq (r / algebraMap E Ω c₀) hN
  set F0 := IntermediateField.adjoin E (s : Set Ω) with hF0
  have hF0sep : Algebra.IsSeparable E F0 :=
    (IntermediateField.isSeparable_adjoin_iff_isSeparable E Ω).2 fun x hx => hRsep x hx
  have hysep : ∀ r ∈ s, IsSeparable E (yf r) := by
    intro r hr
    have ha : r / algebraMap E Ω c₀ ∈ F0 :=
      F0.div_mem (IntermediateField.subset_adjoin _ _ hr) (F0.algebraMap_mem c₀)
    have hNF : ((l ^ b : ℕ) : F0) ≠ 0 := by
      intro h0
      apply pow_ne_zero b hlΩ
      have := congrArg (algebraMap F0 Ω) h0
      simpa using this
    have hane : (⟨_, ha⟩ : F0) ≠ 0 := by
      intro h0
      have := congrArg Subtype.val h0
      simp only [ZeroMemClass.coe_zero] at this
      exact div_ne_zero (hRne r hr) hc0' this
    have hS := separable_X_pow_sub_C (⟨_, ha⟩ : F0) hNF hane
    have hdvd : minpoly F0 (yf r) ∣ (X ^ (l ^ b) - C (⟨_, ha⟩ : F0)) := by
      apply minpoly.dvd
      simp [hyf r]
    exact IsSeparable.of_algebra_isSeparable_of_isSeparable E (hS.of_dvd hdvd)
  set T : Finset Ω := s ∪ s.image yf with hT
  set Q : E[X] := ∏ t ∈ T, minpoly E t with hQ
  have hTint : ∀ t : Ω, IsIntegral E t := fun t => Algebra.IsIntegral.isIntegral t
  have hQ0 : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun t _ => minpoly.ne_zero (hTint t)
  set K₁ := IntermediateField.adjoin E (Q.rootSet Ω) with hK₁
  have hspl : IsSplittingField E K₁ Q :=
    IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  have hfd : FiniteDimensional E K₁ := IsSplittingField.finiteDimensional K₁ Q
  have hnorm : Normal E K₁ := Normal.of_isSplittingField Q
  have hTsep : ∀ t ∈ T, IsSeparable E t := by
    intro t ht
    rw [hT, Finset.mem_union, Finset.mem_image] at ht
    rcases ht with ht | ⟨r, hr, rfl⟩
    · exact hRsep t ht
    · exact hysep r hr
  have hKsep : Algebra.IsSeparable E K₁ := by
    refine (IntermediateField.isSeparable_adjoin_iff_isSeparable E Ω).2 fun x hx => ?_
    rw [mem_rootSet, hQ, map_prod, Finset.prod_eq_zero_iff] at hx
    obtain ⟨t, ht, hxt⟩ := hx.2
    have he : minpoly E t = minpoly E x :=
      minpoly.eq_of_irreducible_of_monic (minpoly.irreducible (hTint t)) hxt
        (minpoly.monic (hTint t))
    unfold IsSeparable; rw [← he]; exact hTsep t ht
  have hgal : IsGalois E K₁ := ⟨⟩
  have hTK : ∀ t ∈ T, t ∈ K₁ := by
    intro t ht
    apply IntermediateField.subset_adjoin
    rw [mem_rootSet]
    refine ⟨hQ0, ?_⟩
    rw [hQ, map_prod]
    exact Finset.prod_eq_zero ht (minpoly.aeval E t)
  set Fk : IntermediateField E K₁ := IntermediateField.adjoin E {x : K₁ | (x : Ω) ∈ s} with hFk
  have hFkL : ∀ v ∈ Fk, (v : Ω) ∈ L' := by
    have : Fk ≤ L'.comap K₁.val := IntermediateField.adjoin_le_iff.mpr fun x hx =>
      (hroots _ ((hsmem _).mp hx)).1
    exact fun v hv => this hv
  have hsK : ∀ r ∈ s, r ∈ K₁ := fun r hr => hTK r (Finset.mem_union_left _ hr)
  have hyK : ∀ r ∈ s, yf r ∈ K₁ := fun r hr =>
    hTK _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hr))
  have keyr : ∀ r (hrs : r ∈ s), ∃ H : Subgroup Fk.fixingSubgroup, s.card < H.index ∧
      ∀ σ : Fk.fixingSubgroup, σ ∉ H →
        (σ : K₁ ≃ₐ[E] K₁) ⟨yf r, hyK r hrs⟩ ≠ ⟨yf r, hyK r hrs⟩ := by
    intro r hrs
    have hyk0 : (⟨yf r, hyK r hrs⟩ : K₁) ≠ 0 := by
      intro h0
      have h5 := congrArg Subtype.val h0
      simp only [ZeroMemClass.coe_zero] at h5
      have h3 := hyf r
      rw [h5, zero_pow (by omega)] at h3
      exact div_ne_zero (hRne r hrs) hc0' h3.symm
    have hykF : (⟨yf r, hyK r hrs⟩ : K₁) ^ (l ^ b) ∈ Fk := by
      have heq : (⟨yf r, hyK r hrs⟩ : K₁) ^ (l ^ b) =
          (⟨r, hsK r hrs⟩ : K₁) * (algebraMap E K₁ c₀)⁻¹ := by
        apply Subtype.ext
        simp [hyf r, div_eq_mul_inv]
      rw [heq]
      exact Fk.mul_mem (IntermediateField.subset_adjoin _ _ (show ((⟨r, hsK r hrs⟩ : K₁) : Ω) ∈ s from hrs))
        (Fk.inv_mem (Fk.algebraMap_mem c₀))
    have hnp : ∀ v ∈ Fk, v ^ (l ^ m) ≠ (⟨yf r, hyK r hrs⟩ : K₁) ^ (l ^ b) := by
      intro v hv heq
      have h6 := congrArg Subtype.val heq
      simp only [SubmonoidClass.coe_pow] at h6
      exact (hroots r ((hsmem r).mp hrs)).2 _ (hFkL v hv) (h6.trans (hyf r))
    exact galois_exists_subgroup_index_gt_moving_root Fk l b m s.card hl hω hyk0 hykF hnp (by rw [hscard]; exact hdeg)
  have key : ∀ i : Fin s.card, ∃ H : Subgroup Fk.fixingSubgroup, s.card < H.index ∧
      ∀ σ : Fk.fixingSubgroup, σ ∉ H →
        (σ : K₁ ≃ₐ[E] K₁) ⟨yf (s.equivFin.symm i), hyK _ (s.equivFin.symm i).2⟩ ≠
          ⟨yf (s.equivFin.symm i), hyK _ (s.equivFin.symm i).2⟩ := fun i =>
    keyr _ (s.equivFin.symm i).2
  choose H hH using key
  obtain ⟨σ', hσ'⟩ := finite_group_not_union_of_large_index_subgroups Fk.fixingSubgroup s.card H (fun i => (hH i).1)
  have hcoe : ∀ x : K₁, aeval (x : Ω) f = ((aeval x f : K₁) : Ω) := fun x =>
    aeval_algHom_apply K₁.val x f
  have hhK : h ∈ K₁ := hsK h ((hsmem h).mpr (minpoly.aeval E h))
  have hg0 : aeval (⟨h, hhK⟩ : K₁) f = 0 :=
    Subtype.val_injective (by rw [ZeroMemClass.coe_zero, ← hcoe]; exact minpoly.aeval E h)
  refine ⟨K₁, hfd, hgal, ⟨h, hhK⟩, rfl, σ', fun τ => ?_⟩
  have hτ0 : aeval (τ ⟨h, hhK⟩) f = 0 := by
    have h7 := aeval_algHom_apply (τ : K₁ →ₐ[E] K₁) ⟨h, hhK⟩ f
    rw [hg0, map_zero] at h7
    exact h7
  have hrs : ((τ ⟨h, hhK⟩ : K₁) : Ω) ∈ s := by
    rw [hsmem, hcoe, hτ0, ZeroMemClass.coe_zero]
  refine ⟨(IntermediateField.mem_fixingSubgroup_iff Fk σ').mp σ'.2 _
    (IntermediateField.subset_adjoin _ _ hrs), ⟨yf _, hyK _ hrs⟩, ?_, ?_⟩
  · apply Subtype.ext
    simp [hyf _, div_mul_cancel₀ _ hc0']
  · have h8 := (hH (s.equivFin ⟨_, hrs⟩)).2 σ' (hσ' _)
    simp only [Equiv.symm_apply_apply] at h8
    exact h8

end G
end PadicSections
