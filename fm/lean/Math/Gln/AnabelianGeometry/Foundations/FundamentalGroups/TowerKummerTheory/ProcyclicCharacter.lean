import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SectionDatum.Axioms
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SectionDatum.GroupDatum

noncomputable section

namespace PadicSections
namespace G

theorem character_zpow_eq_one_of_placeElement {G : Type} [Group G] {n : ℕ} (H : Subgroup G) (si : G)
    (χ : H →* Multiplicative (ZMod n)) (h1 : sdEval H χ (placeElement₂ H si 1) = 0) (m : ℤ)
    (hm : si ^ m ∈ H) : χ ⟨si ^ m, hm⟩ = 1 := by
  by_cases hne : ∃ e : ℕ, 1 ≤ e ∧ 1 * si ^ e * 1⁻¹ ∈ H
  · set e := sInf {e : ℕ | 1 ≤ e ∧ 1 * si ^ e * 1⁻¹ ∈ H} with he_def
    have hmem : e ∈ {e : ℕ | 1 ≤ e ∧ 1 * si ^ e * 1⁻¹ ∈ H} := Nat.sInf_mem hne
    obtain ⟨he1, heH⟩ := hmem
    simp only [one_mul, inv_one, mul_one] at heH
    have hpl : placeElement₂ H si 1 = si ^ e := by simp [placeElement₂, he_def]
    rw [hpl] at h1
    unfold sdEval at h1
    rw [dif_pos heH] at h1
    have hχe : χ ⟨si ^ e, heH⟩ = 1 := toAdd_eq_zero.1 h1
    have hepos : (0 : ℤ) < (e : ℤ) := by exact_mod_cast he1
    have hdec : m % (e : ℤ) + (e : ℤ) * (m / (e : ℤ)) = m := by
      rw [Int.emod_def]; ring
    have hr0 := Int.emod_nonneg m hepos.ne'
    have hrl := Int.emod_lt_of_pos m hepos
    have heq : si ^ (e : ℤ) = si ^ e := zpow_natCast si e
    have hrH : si ^ (m % (e : ℤ)) ∈ H := by
      have h3 : si ^ (m % (e : ℤ)) = si ^ m * ((si ^ e) ^ (m / (e : ℤ)))⁻¹ := by
        rw [← heq, ← zpow_mul, eq_mul_inv_iff_mul_eq, ← zpow_add, hdec]
      rw [h3]
      exact H.mul_mem hm (H.inv_mem (H.zpow_mem heH _))
    have hr : m % (e : ℤ) = 0 := by
      by_contra hr
      have hpos : 0 < m % (e : ℤ) := lt_of_le_of_ne hr0 (Ne.symm hr)
      have hmemr : (m % (e : ℤ)).toNat ∈ {e : ℕ | 1 ≤ e ∧ 1 * si ^ e * 1⁻¹ ∈ H} := by
        have h6 : ((1 : ℕ) : ℤ) ≤ (((m % (e : ℤ)).toNat : ℕ) : ℤ) := by
          rw [Int.toNat_of_nonneg hr0]; exact_mod_cast hpos
        refine ⟨by exact_mod_cast h6, ?_⟩
        simp only [one_mul, inv_one, mul_one]
        rw [← zpow_natCast, Int.toNat_of_nonneg hr0]; exact hrH
      have := Nat.sInf_le hmemr
      rw [← he_def] at this
      have h5 : ((e : ℕ) : ℤ) ≤ (((m % (e : ℤ)).toNat : ℕ) : ℤ) := by exact_mod_cast this
      rw [Int.toNat_of_nonneg hr0] at h5
      exact absurd hrl (not_lt.2 h5)
    have hm' : m = (e : ℤ) * (m / (e : ℤ)) := by
      rw [hr, zero_add] at hdec; exact hdec.symm
    have hx : (⟨si ^ m, hm⟩ : H) = (⟨si ^ e, heH⟩ : H) ^ (m / (e : ℤ)) := by
      apply Subtype.ext
      rw [Subgroup.coe_zpow]
      show si ^ m = (si ^ e) ^ (m / (e : ℤ))
      rw [← heq, ← zpow_mul, ← hm']
    rw [hx, map_zpow, hχe, one_zpow]
  · push Not at hne
    have hm0 : m = 0 := by
      by_contra hm0
      rcases Int.natAbs_eq m with h | h
      · apply hne m.natAbs (by omega)
        simp only [one_mul, inv_one, mul_one]
        rw [← zpow_natCast, ← h]; exact hm
      · apply hne m.natAbs (by omega)
        simp only [one_mul, inv_one, mul_one]
        have : si ^ m.natAbs = (si ^ m)⁻¹ := by
          rw [← zpow_natCast, ← zpow_neg]; congr 1; omega
        rw [this]; exact H.inv_mem hm
    have : (⟨si ^ m, hm⟩ : H) = 1 := Subtype.ext (by simp [hm0])
    rw [this, map_one]

theorem character_eq_one_on_closure_zpowers {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {n : ℕ}
    (H : Subgroup G) (hH : IsOpen (H : Set G)) (si : G) (χ : H →* Multiplicative (ZMod n))
    (hχ : IsOpen {x : H | χ x = 1}) (h1 : sdEval H χ (placeElement₂ H si 1) = 0) (x : H)
    (hx : (x : G) ∈ (Subgroup.zpowers si).topologicalClosure) : χ x = 1 := by
  have hU : IsOpen (Subtype.val '' {y : H | χ y = 1} : Set G) := hH.isOpenMap_subtype_val _ hχ
  have hV : IsOpen ((fun y => (x : G)⁻¹ * y) ⁻¹' (Subtype.val '' {y : H | χ y = 1})) :=
    hU.preimage (continuous_const.mul continuous_id)
  have hxV : (x : G) ∈ (fun y => (x : G)⁻¹ * y) ⁻¹' (Subtype.val '' {y : H | χ y = 1}) :=
    ⟨1, map_one χ, by simp⟩
  have hx' : (x : G) ∈ closure ((Subgroup.zpowers si : Subgroup G) : Set G) := by
    rw [← Subgroup.topologicalClosure_coe]; exact hx
  obtain ⟨y, hyV, hyZ⟩ := mem_closure_iff.1 hx' _ hV hxV
  obtain ⟨w, hw1, hw⟩ := hyV
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.1 hyZ
  have hxw : (x : G) * w = si ^ m := by rw [hw]; exact mul_inv_cancel_left _ _
  have hm : si ^ m ∈ H := by rw [← hxw]; exact H.mul_mem x.2 w.2
  have he : (⟨si ^ m, hm⟩ : H) = x * w := Subtype.ext (by rw [Subgroup.coe_mul, hxw])
  have h2 := character_zpow_eq_one_of_placeElement H si χ h1 m hm
  rw [he, map_mul] at h2
  have hw1' : χ w = 1 := hw1
  rw [hw1', mul_one] at h2
  exact h2

end G
end PadicSections

end
