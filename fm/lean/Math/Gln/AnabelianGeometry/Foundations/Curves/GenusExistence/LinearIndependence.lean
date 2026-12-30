import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtensionGenus.GenusInequality
import Gln.AnabelianGeometry.Foundations.Valuations.ConstantExtensionPlaces.Main
import Gln.AnabelianGeometry.Foundations.WildCovers.BasePoints.Uniformizer

noncomputable section

namespace PadicSections
namespace G
namespace ConstantExtensionLinearIndependence

open B

attribute [local instance] constantExtensionAlgebra

variable {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K]

theorem cst_fix (hK : IsFunField ka K) (φ : ConstantFieldCompositum₃ ka K ≃ₐ[K] ConstantFieldCompositum₃ ka K)
    (hφ : ∀ y : ConstantFieldCompositum₃ ka K, (∃ n : ℕ, 1 ≤ n ∧ y ^ (Nat.card ka ^ n) = y) → φ y = y ^ Nat.card ka)
    (c : closureConstantSubfield ka K) (hc : c ^ Nat.card ka = c) :
    ∃ e : ka, algebraMap (closureConstantSubfield ka K) (ConstantFieldCompositum₃ ka K) c = algebraMap K (ConstantFieldCompositum₃ ka K) (algebraMap ka K e) := by
  have hfix : φ (algebraMap (closureConstantSubfield ka K) (ConstantFieldCompositum₃ ka K) c) = algebraMap (closureConstantSubfield ka K) (ConstantFieldCompositum₃ ka K) c := by
    obtain ⟨n, hn, hcn⟩ := exists_constant_pow_card_pow_eq_self ka K c
    rw [hφ _ ⟨n, hn, Subtype.ext (by rw [SubmonoidClass.coe_pow]; exact hcn)⟩, ← map_pow, hc]
  obtain ⟨b, hb⟩ := mem_range_algebraMap_of_frobenius_fixed φ hφ _ hfix
  have hbq : b ^ Nat.card ka = b := by
    apply (algebraMap K (ConstantFieldCompositum₃ ka K)).injective
    rw [map_pow, hb, ← map_pow, hc]
  have halg : IsAlgebraic ka b := by
    refine ⟨Polynomial.X ^ Nat.card ka - Polynomial.X,
      FiniteField.X_pow_card_sub_X_ne_zero ka Finite.one_lt_card, ?_⟩
    simp [hbq]
  obtain ⟨e, he⟩ := hK.2.2 b halg
  exact ⟨e, by rw [he, hb]⟩

theorem linIndep (hK : IsFunField ka K) {ι : Type} (a : ι → K) (ha : LinearIndependent ka a) :
    LinearIndependent (closureConstantSubfield ka K) (fun i => algebraMap K (ConstantFieldCompositum₃ ka K) (a i)) := by
  classical
  obtain ⟨φ, hφ⟩ := exists_frobenius_constantFieldCompositum ka K hK.2.2
  rw [linearIndependent_iff']
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
  intro g hg i hi
  by_contra hgi
  let h : ι → closureConstantSubfield ka K := fun j => (g i)⁻¹ * g j
  have hh : ∑ j ∈ s, h j • algebraMap K (ConstantFieldCompositum₃ ka K) (a j) = 0 := by
    have e1 : ∀ j ∈ s, h j • algebraMap K (ConstantFieldCompositum₃ ka K) (a j) =
        (g i)⁻¹ • (g j • algebraMap K (ConstantFieldCompositum₃ ka K) (a j)) := fun j _ => mul_smul _ _ _
    rw [Finset.sum_congr rfl e1, ← Finset.smul_sum, hg, smul_zero]
  have hhi : h i = 1 := inv_mul_cancel₀ hgi
  have hφs : ∑ j ∈ s, (h j ^ Nat.card ka) • algebraMap K (ConstantFieldCompositum₃ ka K) (a j) = 0 := by
    have e2 := congrArg φ hh
    rw [map_sum, map_zero] at e2
    rw [← e2]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [constExt_frobenius_map_smul φ hφ (h j), AlgEquiv.commutes]
  have hd : ∑ j ∈ s.erase i, (h j ^ Nat.card ka - h j) • algebraMap K (ConstantFieldCompositum₃ ka K) (a j) = 0 := by
    have e1 : ∑ j ∈ s, (h j ^ Nat.card ka - h j) • algebraMap K (ConstantFieldCompositum₃ ka K) (a j) = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, hφs, hh, sub_zero]
    rwa [← Finset.sum_erase_add s _ hi, hhi, one_pow, sub_self, zero_smul, add_zero] at e1
  have hfix : ∀ j ∈ s, h j ^ Nat.card ka = h j := by
    intro j hj
    by_cases hji : j = i
    · rw [hji, hhi, one_pow]
    · exact sub_eq_zero.1 (ih (s.erase i) (Finset.erase_ssubset hi) _ hd j
        (Finset.mem_erase.2 ⟨hji, hj⟩))
  choose! e he using fun j hj => cst_fix hK φ hφ (h j) (hfix j hj)
  have hK0 : ∑ j ∈ s, e j • a j = 0 := by
    apply (algebraMap K (ConstantFieldCompositum₃ ka K)).injective
    rw [map_sum, map_zero, ← hh]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, he j hj]
  have h0 := linearIndependent_iff'.1 ha s e hK0 i hi
  have h1 := he i hi
  rw [hhi, h0, map_zero, map_zero, map_one] at h1
  exact one_ne_zero h1

theorem up_mem (hK : IsFunField ka K) (D : HDiv ka K) (f : K) (hf : f ∈ LSp D) :
    algebraMap K (ConstantFieldCompositum₃ ka K) f ∈ LSp (ConormDivisor ka K constExtPlacesCard_holds hK D) := by
  rw [mem_riemannRochSpace_iff_inL₃] at hf ⊢
  intro W s hs
  by_cases htop : W.1.comap (algebraMap K (ConstantFieldCompositum₃ ka K)) = ⊤
  · have h0 : ConormDivisor ka K constExtPlacesCard_holds hK D W = 0 := by
      rw [conormDivisor_apply]
      refine Finset.sum_eq_zero fun V _ => ?_
      rw [if_neg, mul_zero]
      intro h
      exact V.2.2 (h ▸ htop)
    rw [h0, neg_zero, zpow_zero]
    have hm : f ∈ W.1.comap (algebraMap K (ConstantFieldCompositum₃ ka K)) := by rw [htop]; trivial
    exact (W.1.valuation_le_one_iff _).2 hm
  · have hcV : ∀ c : ka, algebraMap ka K c ∈ W.1.comap (algebraMap K (ConstantFieldCompositum₃ ka K)) := fun c => by
      rw [ValuationSubring.mem_comap, ← baseToConstants_coe]
      exact W.2.1 _
    let V : HPlace ka K := ⟨_, hcV, htop⟩
    have hW : W.1.comap (algebraMap K (ConstantFieldCompositum₃ ka K)) = V.1 := rfl
    obtain ⟨t, ht⟩ := PadicSections.Y.exists_isUnif_of_isFunField₆ hK V
    have htW := (constExtPlaceOverUnramified_holds ka K hK V).2 t ht W hW
    rw [conormDivisor_eq constExtPlacesCard_holds hK D V W hW, ← valuation_eq_of_isUnif₉ htW hs]
    exact (valuation_comap_le_zpow_iff (algebraMap K (ConstantFieldCompositum₃ ka K)) W.1 f t (-(D V))).1 (hf V t ht)

end ConstantExtensionLinearIndependence
end G
end PadicSections

end
