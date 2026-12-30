import Mathlib

namespace PadicSections
namespace G
namespace ResidueCloseConstant

open Polynomial

variable {Ω : Type} [Field Ω] (kk : Subfield Ω) [IsAlgClosed kk] (W : ValuationSubring Ω)

theorem mem_of_lt {y : Ω} (h : W.valuation y < 1) : y ∈ W :=
  (W.valuation_le_one_iff y).mp h.le

theorem lt_iff (y : W) : W.valuation (y : Ω) < 1 ↔ IsLocalRing.residue W y = 0 := by
  rw [IsLocalRing.residue_eq_zero_iff, W.valuation_lt_one_iff]

theorem exists_close_of_red (hk : ∀ c ∈ kk, c ∈ W) (xW : W) (α : kk)
    (hα : IsLocalRing.residue W xW = IsLocalRing.residue W ⟨α, hk α α.2⟩)
    (zW : W) (n : ℕ) (dd : ℕ → Polynomial kk) (j : ℕ) (hj : j ≤ n) (hdj : (dd j).eval α ≠ 0)
    (hsum : ∑ i ∈ Finset.range (n + 1),
      (dd i).eval₂ (kk.subtype) (xW : Ω) * (zW : Ω) ^ i = 0) :
    ∃ c ∈ kk, W.valuation ((zW : Ω) - c) < 1 := by
  classical
  set ι : kk →+* W := (kk.subtype).codRestrict W.toSubring (fun c => hk c c.2) with hι
  set res := IsLocalRing.residue W with hres
  set φ : kk →+* IsLocalRing.ResidueField W := res.comp ι with hφ
  have hxα : res xW = φ α := hα
  have hev : ∀ d : Polynomial kk, res (d.eval₂ ι xW) = φ (d.eval α) := by
    intro d
    have h1 : res (d.eval₂ ι xW) = (d.map φ).eval (res xW) := by
      rw [Polynomial.eval_map, hφ, ← Polynomial.hom_eval₂]
    rw [h1, hxα, Polynomial.eval_map, Polynomial.eval₂_at_apply]
  have hcoe : ∀ d : Polynomial kk, ((d.eval₂ ι xW : W) : Ω) = d.eval₂ (kk.subtype) (xW : Ω) := by
    intro d
    rw [← W.subtype_apply (d.eval₂ ι xW), Polynomial.hom_eval₂]
    rfl
  have hW : ∑ i ∈ Finset.range (n + 1), (dd i).eval₂ ι xW * zW ^ i = 0 := by
    apply Subtype.ext
    simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, SubmonoidClass.coe_pow,
      hcoe, ZeroMemClass.coe_zero]
    exact hsum
  have hR := congrArg res hW
  rw [map_sum, map_zero] at hR
  simp only [map_mul, map_pow, hev] at hR
  set Q : Polynomial kk := ∑ i ∈ Finset.range (n + 1), C ((dd i).eval α) * X ^ i with hQ
  have hQe : (Q.map φ).eval (res zW) = 0 := by
    rw [hQ, Polynomial.eval_map]
    simp only [Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X_pow]
    exact hR
  have hQ0 : Q ≠ 0 := by
    intro h0
    have := congrArg (fun q => q.coeff j) h0
    simp only [hQ, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_zero] at this
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr (by omega))] at this
    exact hdj this
  have hsp := (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := Q))).symm
  rw [hsp] at hQe
  simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.map_multiset_prod, Polynomial.eval_multiset_prod, Multiset.map_map] at hQe
  rcases mul_eq_zero.mp hQe with h | h
  · exact absurd ((map_eq_zero φ).mp h) (Polynomial.leadingCoeff_ne_zero.mpr hQ0)
  · obtain ⟨β, hβ, hu0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h)
    refine ⟨β, β.2, ?_⟩
    simp only [Function.comp_apply, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hu0
    have : res (zW - ι β) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr (sub_eq_zero.mp hu0)
    have h2 := (lt_iff W (zW - ι β)).mpr this
    exact h2

theorem exists_close (hk : ∀ c ∈ kk, c ∈ W) (x z : Ω) (hxW : x ∈ W) (α : kk)
    (hα : W.valuation (x - α) < 1) (hx : x ≠ α) (hz : z ∈ W) (P : Polynomial (Polynomial kk))
    (hP : P ≠ 0) (hPz : P.eval₂ (eval₂RingHom kk.subtype x) z = 0) :
    ∃ c ∈ kk, W.valuation (z - c) < 1 := by
  classical
  have hne : P.support.Nonempty := Polynomial.support_nonempty.mpr hP
  set k := P.support.inf' hne (fun i => rootMultiplicity α (P.coeff i)) with hkdef
  have hdv : ∀ i, (X - C α) ^ k ∣ P.coeff i := by
    intro i
    by_cases h0 : P.coeff i = 0
    · rw [h0]; exact dvd_zero _
    · have hi : i ∈ P.support := Polynomial.mem_support_iff.mpr h0
      exact (Polynomial.le_rootMultiplicity_iff h0).mp (Finset.inf'_le _ hi)
  choose dd hdd using hdv
  obtain ⟨j, hjS, hjk⟩ := Finset.exists_mem_eq_inf' hne (fun i => rootMultiplicity α (P.coeff i))
  have hj : j ≤ P.natDegree := Polynomial.le_natDegree_of_mem_supp j hjS
  have hcj : P.coeff j ≠ 0 := Polynomial.mem_support_iff.mp hjS
  have hdj : (dd j).eval α ≠ 0 := by
    intro h0
    have h1 : (X - C α) ∣ dd j := Polynomial.dvd_iff_isRoot.mpr h0
    have h2 : (X - C α) ^ (k + 1) ∣ P.coeff j := by
      rw [hdd j, pow_succ]; exact mul_dvd_mul_left _ h1
    have h3 := (Polynomial.le_rootMultiplicity_iff hcj).mpr h2
    rw [← hkdef] at hjk
    omega
  have hxa : x - (α : Ω) ≠ 0 := sub_ne_zero.mpr hx
  have hsum : ∑ i ∈ Finset.range (P.natDegree + 1),
      (dd i).eval₂ (kk.subtype) x * z ^ i = 0 := by
    rw [Polynomial.eval₂_eq_sum_range] at hPz
    have : ∑ i ∈ Finset.range (P.natDegree + 1), (eval₂RingHom kk.subtype x) (P.coeff i) * z ^ i =
        (x - α) ^ k * ∑ i ∈ Finset.range (P.natDegree + 1), (dd i).eval₂ (kk.subtype) x * z ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hdd i]
      simp only [coe_eval₂RingHom, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
        Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C, Subfield.subtype_apply]
      ring
    rw [this] at hPz
    exact (mul_eq_zero.mp hPz).resolve_left (pow_ne_zero _ hxa)
  have hαr : IsLocalRing.residue W ⟨x, hxW⟩ = IsLocalRing.residue W ⟨α, hk α α.2⟩ := by
    rw [← sub_eq_zero, ← map_sub]
    exact (lt_iff W _).mp hα
  exact exists_close_of_red kk W hk ⟨x, hxW⟩ α hαr ⟨z, hz⟩ P.natDegree dd j hj hdj hsum

end ResidueCloseConstant
end G
end PadicSections
