import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaFunctions.QuadraticAndSpecializationDefs
import Gln.AnabelianGeometry.Foundations.Algebra.QuadraticFunctions.LiftAlongSurjection
import Gln.AnabelianGeometry.Foundations.Algebra.QuadraticFunctions.DivisibleUnitQuotient

namespace PadicSections.G.ThetaVarieties

open PadicSections.G.ThirdDifferenceOperator PadicSections.G.SubgroupExtensionAndLift PadicSections.G.DivisibleUnitQuotient

theorem quadraticInterpolation_holds : QuadraticInterpolation := by
  classical
  intro Ω _ _ L r θ hθ
  let H : Subgroup Ωˣ :=
    { carrier := {u | (u : Ω) ∈ L}
      mul_mem' := fun ha hb => by simpa using L.mul_mem ha hb
      one_mem' := by simp
      inv_mem' := fun ha => by simpa using L.inv_mem ha }
  let _ := divisibleByUnitsQuotient H
  let π : Additive Ωˣ →+ Additive (Ωˣ ⧸ H) := (QuotientGroup.mk' H).toAdditive
  have hπ : Function.Surjective π := fun d => by
    obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective (Additive.toMul d)
    exact ⟨Additive.ofMul y, by rw [← Additive.toMul.injective.eq_iff]; exact hy⟩
  let Θ : (Fin r → ℤ) → Ωˣ := fun v => if h : θ v = 0 then 1 else Units.mk0 (θ v) h
  have hΘ : ∀ v, θ v ≠ 0 → (Θ v : Ω) = θ v := fun v h => by simp [Θ, h]
  obtain ⟨ψ, hψ, hψS⟩ := ext_exists {v | θ v ≠ 0} (fun v => π (Additive.ofMul (Θ v))) (by
    intro ν hν hS
    have hL := hθ ν hν (fun v hv => hS hv)
    have e1 : ((ν.prod fun v n => Θ v ^ n : Ωˣ) : Ω) = ν.prod fun v n => θ v ^ n := by
      unfold Finsupp.prod
      rw [Units.coe_prod]
      refine Finset.prod_congr rfl fun v hv => ?_
      rw [Units.val_zpow_eq_zpow_val, hΘ v (hS hv)]
    have e2 : (ν.sum fun v n => n • π (Additive.ofMul (Θ v))) =
        π (Additive.ofMul (ν.prod fun v n => Θ v ^ n)) := by
      unfold Finsupp.prod Finsupp.sum
      rw [ofMul_prod, map_sum]
      simp only [ofMul_zpow, map_zsmul]
    rw [e2]
    have hmem : (ν.prod fun v n => Θ v ^ n) ∈ H := by
      show _ ∈ L
      rw [e1]; exact hL
    rw [← Additive.toMul.injective.eq_iff]
    exact (QuotientGroup.eq_one_iff _).mpr hmem)
  obtain ⟨F, hF, hFπ⟩ := lift_exists π hπ hψ
  refine ⟨fun v => Additive.toMul (F v), ?_, ?_⟩
  · intro x a b c
    have h := hF x a b c
    simp only [d3, sub_eq_zero] at h
    simp only [← toMul_add, h]
  · intro v
    by_cases hv : θ v = 0
    · rw [hv, zero_div]; exact L.zero_mem
    · have h1 : π (F v) = π (Additive.ofMul (Θ v)) := by rw [hFπ, hψS v hv]
      have h2 : (Additive.toMul (F v))⁻¹ * Θ v ∈ H :=
        QuotientGroup.eq.mp (congrArg Additive.toMul h1)
      have h3 : (((Additive.toMul (F v))⁻¹ * Θ v : Ωˣ) : Ω) = θ v / ((Additive.toMul (F v) : Ωˣ) : Ω) := by
        rw [Units.val_mul, Units.val_inv_eq_inv_val, hΘ v hv, div_eq_inv_mul]
      rw [← h3]; exact h2

end PadicSections.G.ThetaVarieties
