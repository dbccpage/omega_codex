import Mathlib
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

theorem mvPolynomial_coeff_mem_of_eval_mem {Ω : Type} [Field Ω] (O : ValuationSubring Ω) [Infinite (IsLocalRing.ResidueField O)]
    {σ : Type} (P : MvPolynomial σ Ω)
    (h : ∀ x : σ → O, MvPolynomial.eval (fun i => (x i : Ω)) P ∈ O) : ∀ a, P.coeff a ∈ O := by
  by_contra hne
  push Not at hne
  obtain ⟨a, ha⟩ := hne
  have haS : a ∈ P.support := by
    rw [CompatibilityTheory.MvPolynomial.mem_support_iff]; intro h0; rw [h0] at ha; exact ha O.zero_mem
  obtain ⟨a₀, ha₀S, hmax⟩ := P.support.exists_max_image (fun b => O.valuation (P.coeff b)) ⟨a, haS⟩
  set c := P.coeff a₀
  have hc1 : 1 < O.valuation c := by
    have : 1 < O.valuation (P.coeff a) := by
      rw [← not_le, ValuationSubring.valuation_le_one_iff]; exact ha
    exact lt_of_lt_of_le this (hmax a haS)
  have hc0 : c ≠ 0 := by
    intro h0; rw [h0, map_zero] at hc1; exact absurd hc1 (not_lt.2 zero_le)
  set P' := MvPolynomial.C c⁻¹ * P
  have hP' : ∀ b, P'.coeff b ∈ O := by
    intro b
    rw [CompatibilityTheory.MvPolynomial.coeff_C_mul]
    by_cases hb : b ∈ P.support
    · rw [← ValuationSubring.valuation_le_one_iff, map_mul, map_inv₀]
      have := hmax b hb
      have hv0 : O.valuation c ≠ 0 := by rwa [ne_eq, map_eq_zero]
      calc (O.valuation c)⁻¹ * O.valuation (P.coeff b) ≤ (O.valuation c)⁻¹ * O.valuation c := by
            gcongr
        _ = 1 := inv_mul_cancel₀ hv0
    · rw [CompatibilityTheory.MvPolynomial.notMem_support_iff.1 hb, mul_zero]; exact O.zero_mem
  obtain ⟨Q, hQ⟩ : P' ∈ Set.range (MvPolynomial.map (algebraMap O Ω)) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro y hy
    obtain ⟨b, -, rfl⟩ := CompatibilityTheory.MvPolynomial.mem_coeffs_iff.1 hy
    exact ⟨⟨_, hP' b⟩, rfl⟩
  set Qb := MvPolynomial.map (IsLocalRing.residue O) Q
  have hQb : Qb ≠ 0 := by
    intro h0
    have h1 : Qb.coeff a₀ = 0 := by rw [h0]; simp
    rw [CompatibilityTheory.MvPolynomial.coeff_map] at h1
    have h2 : Q.coeff a₀ = 1 := by
      apply IsFractionRing.injective O Ω
      have := congrArg (MvPolynomial.coeff a₀) hQ
      rw [CompatibilityTheory.MvPolynomial.coeff_map] at this
      rw [this, map_one, CompatibilityTheory.MvPolynomial.coeff_C_mul]
      exact inv_mul_cancel₀ hc0
    rw [h2, map_one] at h1
    exact one_ne_zero h1
  obtain ⟨xb, hxb⟩ : ∃ xb : σ → IsLocalRing.ResidueField O, MvPolynomial.eval xb Qb ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hQb (MvPolynomial.funext fun x => by rw [hall x, map_zero])
  choose lift hlift using fun i => IsLocalRing.residue_surjective (R := O) (xb i)
  have hev : IsLocalRing.residue O (MvPolynomial.eval lift Q) = MvPolynomial.eval xb Qb := by
    rw [MvPolynomial.eval_map]
    have : xb = fun i => IsLocalRing.residue O (lift i) := funext fun i => (hlift i).symm
    rw [this, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left, RingHom.comp_id]
    rfl
  have hu : IsUnit (MvPolynomial.eval lift Q) := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit, hev]; exact hxb
  have hPx : MvPolynomial.eval (fun i => (lift i : Ω)) P = c * (MvPolynomial.eval lift Q : Ω) := by
    have e1 : (MvPolynomial.eval lift Q : Ω) = MvPolynomial.eval (fun i => (lift i : Ω)) P' := by
      rw [← hQ, MvPolynomial.eval_map]
      show algebraMap O Ω _ = _
      rw [MvPolynomial.eval, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left, RingHom.comp_id]
      rfl
    rw [e1, MvPolynomial.eval_mul, MvPolynomial.eval_C, ← mul_assoc, mul_inv_cancel₀ hc0, one_mul]
  have hx := h lift
  rw [hPx, ← ValuationSubring.valuation_le_one_iff, map_mul] at hx
  have hv1 : O.valuation (MvPolynomial.eval lift Q : Ω) = 1 :=
    (O.valuation_eq_one_iff _).1 hu
  rw [hv1, mul_one] at hx
  exact absurd hx (not_le.2 hc1)

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
