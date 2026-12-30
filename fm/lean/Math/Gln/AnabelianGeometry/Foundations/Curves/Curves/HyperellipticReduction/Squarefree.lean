import Mathlib

noncomputable section

open Polynomial

namespace PadicSections
namespace K

theorem S1UniqPSq_red {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] (φ : R →+* S)
    (hφ : Function.Injective φ) (ψ : R →+* T) (G : R[X]) (β : R)
    (h : (X - C (φ β)) ^ 2 ∣ G.map φ) : (X - C (ψ β)) ^ 2 ∣ G.map ψ := by
  obtain ⟨q, hq⟩ := h
  have e1 : eval (φ β) (G.map φ) = 0 := by rw [hq]; simp
  have e2 : eval (φ β) (derivative (G.map φ)) = 0 := by
    rw [hq]; simp [derivative_mul, derivative_pow]
  rw [eval_map_apply] at e1
  rw [derivative_map, eval_map_apply] at e2
  have z1 : eval β G = 0 := hφ (by rw [e1, map_zero])
  have z2 : eval β (derivative G) = 0 := hφ (by rw [e2, map_zero])
  by_cases h0 : G.map ψ = 0
  · rw [h0]; exact dvd_zero _
  · rw [← le_rootMultiplicity_iff h0]
    have := (one_lt_rootMultiplicity_iff_isRoot h0).2
      ⟨by rw [IsRoot.def, eval_map_apply, z1, map_zero],
       by rw [IsRoot.def, derivative_map, eval_map_apply, z2, map_zero]⟩
    omega

theorem S1UniqPSq_refl {K : Type*} [Field K] (α : K) (hα : α ≠ 0) :
    reflect 2 ((X - C α) ^ 2) = C (α ^ 2) * (X - C α⁻¹) ^ 2 := by
  have e : (X - C α) ^ 2 = C 1 * X ^ 2 + C (-2 * α) * X ^ 1 + C (α ^ 2) * X ^ 0 := by
    simp only [map_one, map_mul, map_neg, map_pow, map_ofNat]; ring
  rw [e, reflect_add, reflect_add, reflect_C_mul_X_pow, reflect_C_mul_X_pow, reflect_C_mul_X_pow,
    revAt_le (by norm_num : 2 ≤ 2), revAt_le (by norm_num : 1 ≤ 2), revAt_le (by norm_num : 0 ≤ 2)]
  have key : C α * C α⁻¹ = (1 : K[X]) := by rw [← C_mul, mul_inv_cancel₀ hα, C_1]
  simp only [map_one, map_mul, map_neg, map_pow, map_ofNat]
  norm_num
  linear_combination (2 * X * C α - C α * C α⁻¹ - 1) * key

theorem squarefree_map_of_good_reduction {Om : Type*} [Field Om] [IsAlgClosed Om] (O : ValuationSubring Om)
    (fO : O[X]) (g : ℕ) (hd : fO.natDegree ≤ 2 * g + 2)
    (hsq : Squarefree (fO.map (IsLocalRing.residue O)))
    (hd2 : 2 * g + 1 ≤ (fO.map (IsLocalRing.residue O)).natDegree) :
    Squarefree (fO.map (algebraMap O Om)) := by
  have hinj : Function.Injective (algebraMap O Om) := IsFractionRing.injective O Om
  have hfb0 : fO.map (IsLocalRing.residue O) ≠ 0 := by
    intro h; rw [h, natDegree_zero] at hd2; omega
  have hf0 : fO.map (algebraMap O Om) ≠ 0 := by
    intro h; apply hfb0; rw [(Polynomial.map_eq_zero_iff hinj).1 h, Polynomial.map_zero]
  have key : ∀ α : Om, ¬ (X - C α) ^ 2 ∣ fO.map (algebraMap O Om) := by
    intro α hα
    by_cases hO : α ∈ O
    · have h1 := S1UniqPSq_red (algebraMap O Om) hinj (IsLocalRing.residue O) fO ⟨α, hO⟩ hα
      exact not_isUnit_X_sub_C _ (hsq _ (by rw [← sq]; exact h1))
    · have hα0 : α ≠ 0 := fun h => hO (h ▸ O.zero_mem)
      have hO' : α⁻¹ ∈ O := (O.mem_or_inv_mem α).resolve_left hO
      let u : O := ⟨α⁻¹, hO'⟩
      have hu : u ∈ IsLocalRing.maximalIdeal O := by
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        intro hunit
        obtain ⟨v, hv⟩ := hunit.exists_right_inv
        have h' : (α⁻¹ : Om) * v = 1 := by simpa [u] using congrArg Subtype.val hv
        rw [inv_mul_eq_one₀ hα0] at h'
        exact hO (h' ▸ v.2)
      obtain ⟨h, hh⟩ := hα
      have hsq0 : (X - C α) ^ 2 ≠ 0 := pow_ne_zero _ (X_sub_C_ne_zero α)
      have hh0 : h ≠ 0 := by rintro rfl; rw [mul_zero] at hh; exact hf0 hh
      have hn2 : ((X - C α) ^ 2).natDegree = 2 := by rw [natDegree_pow, natDegree_X_sub_C]
      have hdeg : h.natDegree ≤ 2 * g := by
        have := natDegree_mul hsq0 hh0
        rw [← hh, hn2, natDegree_map_eq_of_injective hinj] at this
        omega
      have hr : reflect (2 * g + 2) (fO.map (algebraMap O Om)) =
          C (α ^ 2) * (X - C α⁻¹) ^ 2 * reflect (2 * g) h := by
        rw [hh, show 2 * g + 2 = 2 + 2 * g by ring, reflect_mul _ _ hn2.le hdeg,
          S1UniqPSq_refl α hα0]
      have hd' : (X - C (algebraMap O Om u)) ^ 2 ∣ (reflect (2 * g + 2) fO).map (algebraMap O Om) := by
        rw [← reflect_map, hr, show algebraMap O Om u = α⁻¹ from rfl]
        exact ⟨C (α ^ 2) * reflect (2 * g) h, by ring⟩
      have h2 := S1UniqPSq_red (algebraMap O Om) hinj (IsLocalRing.residue O) _ u hd'
      rw [(IsLocalRing.residue_eq_zero_iff u).2 hu, C_0, sub_zero, ← reflect_map,
        X_pow_dvd_iff] at h2
      have c0 := h2 0 (by norm_num)
      have c1 := h2 1 (by norm_num)
      rw [coeff_reflect, revAt_le (by omega)] at c0 c1
      rw [Nat.sub_zero] at c0
      rw [show 2 * g + 2 - 1 = 2 * g + 1 by omega] at c1
      have hle : (fO.map (IsLocalRing.residue O)).natDegree ≤ 2 * g + 2 :=
        natDegree_map_le.trans hd
      have hlc : (fO.map (IsLocalRing.residue O)).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hfb0
      unfold leadingCoeff at hlc
      rcases (show (fO.map (IsLocalRing.residue O)).natDegree = 2 * g + 1 ∨
          (fO.map (IsLocalRing.residue O)).natDegree = 2 * g + 2 by omega) with e | e <;>
        rw [e] at hlc
      · exact hlc c1
      · exact hlc c0
  intro p hp
  by_contra hu
  have hdeg : p.degree ≠ 0 := fun h => hu (isUnit_iff_degree_eq_zero.2 h)
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root p hdeg
  have hX : X - C α ∣ p := dvd_iff_isRoot.2 hα
  exact key α (by rw [sq]; exact (mul_dvd_mul hX hX).trans hp)

end K
end PadicSections

end
