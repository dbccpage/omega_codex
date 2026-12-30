import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.WhittakerFunctions.FormsOfClass
import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.LocalGroups.PointMassAction

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_avg
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.Proofs₂.ClassAdmissibilityAction GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_co GeneralLinearForms.Proofs₂.RecurrenceEigenvector

theorem exists_mean_of_relIndex_ne_zero {Γ : Type} [Group Γ] (𝒦 𝒦' : Subgroup Γ) (h : 𝒦'.relIndex 𝒦 ≠ 0) : ∃ ε : Γ →₀ ℂ, (∀ y ∈ ε.support, y ∈ 𝒦) ∧
    (∀ (F : Γ → ℂ) g, (∀ y ∈ 𝒦, F (g * y) = F g) → act ε F g = F g) ∧
    ∀ F : Γ → ℂ, (∀ z ∈ 𝒦', z ∈ 𝒦 → ∀ g, F (g * z) = F g) → ∀ κ ∈ 𝒦, ∀ g, act ε F (g * κ) = act ε F g := by
  have fi : (𝒦'.subgroupOf 𝒦).FiniteIndex := ⟨h⟩
  have : Finite (𝒦 ⧸ 𝒦'.subgroupOf 𝒦) := Subgroup.finite_quotient_of_finiteIndex
  have := Fintype.ofFinite (𝒦 ⧸ 𝒦'.subgroupOf 𝒦)
  obtain ⟨N, hN⟩ : ∃ N : ℂ, N = (Fintype.card (𝒦 ⧸ 𝒦'.subgroupOf 𝒦) : ℂ) := ⟨_, rfl⟩
  have N0 : N ≠ 0 := by rw [hN]; exact_mod_cast Fintype.card_ne_zero
  obtain ⟨ε, hε⟩ : ∃ ε : Γ →₀ ℂ, ε = ∑ c : 𝒦 ⧸ 𝒦'.subgroupOf 𝒦, Finsupp.single (c.out.1) N⁻¹ := ⟨_, rfl⟩
  have a1 : ∀ F g, act ε F g = ∑ c : 𝒦 ⧸ 𝒦'.subgroupOf 𝒦, N⁻¹ * F (g * c.out.1) := fun F g => by
    rw [hε, act_finset_sum_left, Finset.sum_apply]
    exact Finset.sum_congr rfl fun c _ => act_single _ _ _ _
  refine ⟨ε, fun y hy => ?_, fun F g hF => ?_, fun F hF κ hκ g => ?_⟩
  · rw [hε] at hy
    obtain ⟨c, -, hc'⟩ := Finset.mem_biUnion.1 (Finsupp.support_finset_sum hy)
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hc')]
    exact c.out.2
  · rw [a1, Finset.sum_congr rfl fun c _ => by rw [hF _ c.out.2], Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hN, ← mul_assoc, mul_inv_cancel₀ N0, one_mul]
  · have rep : ∀ g (y : 𝒦), F (g * ((y : 𝒦 ⧸ 𝒦'.subgroupOf 𝒦).out).1) = F (g * y.1) := fun g y => by
      have e : (y : 𝒦 ⧸ 𝒦'.subgroupOf 𝒦) = ((y : 𝒦 ⧸ 𝒦'.subgroupOf 𝒦).out : 𝒦 ⧸ 𝒦'.subgroupOf 𝒦) := (QuotientGroup.out_eq' _).symm
      have m := QuotientGroup.eq.1 e
      rw [Subgroup.mem_subgroupOf] at m
      have := hF _ m (y⁻¹ * (y : 𝒦 ⧸ 𝒦'.subgroupOf 𝒦).out).2 (g * y.1)
      rw [← this]
      congr 1
      simp [mul_assoc]
    rw [a1, a1]
    let κ' : 𝒦 := ⟨κ, hκ⟩
    rw [← Equiv.sum_comp (MulAction.toPerm κ' : Equiv.Perm (𝒦 ⧸ 𝒦'.subgroupOf 𝒦)) fun c => N⁻¹ * F (g * c.out.1)]
    refine Finset.sum_congr rfl fun c _ => ?_
    have e : (MulAction.toPerm κ' : Equiv.Perm (𝒦 ⧸ 𝒦'.subgroupOf 𝒦)) c = ((κ' * c.out : 𝒦) : 𝒦 ⧸ 𝒦'.subgroupOf 𝒦) := by
      conv_lhs => rw [← QuotientGroup.out_eq' c]
      rfl
    rw [e, rep]
    simp [κ', mul_assoc]

end GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_avg
