import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondenceProL.KummerSumStatements

noncomputable section

namespace PadicSections
namespace G

open Classical

theorem card_filter_quotient_mk_eq {Ga : Type} [Group Ga] [Fintype Ga] (H : Subgroup Ga) (q : Ga ⧸ H) :
    (Finset.univ.filter (fun a : Ga => (QuotientGroup.mk a : Ga ⧸ H) = q)).card = Nat.card H := by
  have h := QuotientGroup.card_preimage_mk H {q}
  have h1 : Nat.card ({q} : Set (Ga ⧸ H)) = 1 := by simp
  rw [h1, mul_one] at h
  rw [← h, Nat.card_eq_card_toFinset]
  congr 1
  ext a
  simp

theorem smul_quotient_eq_iff_conj_out_mem {Ga : Type} [Group Ga] (H : Subgroup Ga) (z : Ga) (q : Ga ⧸ H) :
    z • q = q ↔ (Quotient.out q)⁻¹ * z * Quotient.out q ∈ H := by
  conv_lhs => rw [← QuotientGroup.out_eq' q]
  rw [MulAction.Quotient.smul_mk, QuotientGroup.eq]
  constructor
  · intro h
    have := H.inv_mem h
    simpa [mul_assoc] using this
  · intro h
    have := H.inv_mem h
    simpa [mul_assoc] using this

theorem frobeniusReciprocityCount_holds : FrobeniusReciprocityCount := by
  intro Ga _ _ x ψ z
  let _ := Fintype.ofFinite Ga
  set V : Ga ⧸ (Subgroup.zpowers x) → ℂ := fun q => if h : (Quotient.out q)⁻¹ * z * Quotient.out q ∈ (Subgroup.zpowers x) then
    ((ψ ⟨_, h⟩ : ℂˣ) : ℂ) else 0 with hV
  have step1 : ∀ g : Ga, (if h : g * z * g⁻¹ ∈ (Subgroup.zpowers x) then ((ψ ⟨_, h⟩ : ℂˣ) : ℂ) else 0) =
      V (QuotientGroup.mk g⁻¹) := by
    intro g
    set q : Ga ⧸ (Subgroup.zpowers x) := QuotientGroup.mk g⁻¹ with hq
    set c := Quotient.out q with hcdef
    have hc : c⁻¹ * g⁻¹ ∈ (Subgroup.zpowers x) := QuotientGroup.eq.mp (by rw [hcdef, QuotientGroup.out_eq'])
    set hh := c⁻¹ * g⁻¹ with hhdef
    have hconj : g * z * g⁻¹ = hh⁻¹ * (c⁻¹ * z * c) * hh := by rw [hhdef]; group
    by_cases hm : c⁻¹ * z * c ∈ (Subgroup.zpowers x)
    · have hcomm : hh⁻¹ * (c⁻¹ * z * c) * hh = c⁻¹ * z * c := by
        obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp hc
        obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp hm
        rw [← hi, ← hj, ← zpow_neg, ← zpow_add, ← zpow_add]
        congr 1; ring
      have hm' : g * z * g⁻¹ ∈ (Subgroup.zpowers x) := by rw [hconj, hcomm]; exact hm
      rw [dif_pos hm']
      simp only [V]
      rw [dif_pos hm]
      congr 2
      exact Subtype.ext (hconj.trans hcomm)
    · have hm' : g * z * g⁻¹ ∉ (Subgroup.zpowers x) := by
        intro h'
        apply hm
        have e : c⁻¹ * z * c = hh * (g * z * g⁻¹) * hh⁻¹ := by rw [hconj]; group
        rw [e]
        exact (Subgroup.zpowers x).mul_mem ((Subgroup.zpowers x).mul_mem hc h') ((Subgroup.zpowers x).inv_mem hc)
      rw [dif_neg hm']
      simp only [V]
      rw [dif_neg hm]
  unfold inducedCharacterFromCyclic
  rw [finsum_eq_sum_of_fintype]
  rw [Finset.sum_congr rfl (fun g _ => step1 g)]
  rw [show (∑ g : Ga, V (QuotientGroup.mk g⁻¹)) = ∑ g : Ga, V (QuotientGroup.mk g) from
    Fintype.sum_equiv (Equiv.inv Ga) _ _ (fun g => rfl)]
  rw [Finset.sum_comp, Finset.image_univ_of_surjective QuotientGroup.mk_surjective]
  simp_rw [card_filter_quotient_mk_eq, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  congr 1
  rw [finsum_mem_eq_finite_toFinset_sum V (Set.toFinite _)]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro q _ hq
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hq
  simp only [V]
  rw [dif_neg (fun h => hq ((smul_quotient_eq_iff_conj_out_mem (Subgroup.zpowers x) z q).mpr h))]

end G
end PadicSections

end
