import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.TwistedCohomology.CohomologyVanishing
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataFromTilt.Theorems
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.TwistedCohomology.TwistedOperator
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.TwistedCocycleStatements

noncomputable section
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData Filter Topology

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.Ch
variable {p : ℕ} [hp : Fact (Nat.Prime p)]

theorem tate_twist_h1_cp_vanishes_atEveryPrime : TateTwistH1VanishingCpAtEveryPrime := by
  intro p _ V m c hp3 hV hm hc hco
  change ∀ u ∈ V, ∀ u' ∈ V, c (u * u') = c u + cyclotomicCharZPow₂ m u * u • c u' at hco
  change ∃ y : ℂ_[p], ∀ u ∈ V, c u = cyclotomicCharZPow₂ m u * u • y - y
  obtain ⟨x0, hx0⟩ := cocycle_eq_coboundary_on_cyclotomicCharKer (AbsoluteGrothendieck.SenDataFromTilt.Top.tateSenTraceCp_of_two_le_atEveryPrime p hp3) V hV c hc (fun σ hσ τ hτ => by
    rw [hco σ hσ.1 τ hτ.1, cyclotomicCharZPow_eq_one_of_mem_ker m hσ.2, one_mul])
  obtain ⟨γ, hγ, C, hC, hb⟩ := tate_bound_twisted_operator_atEveryPrime hp3 V hV hm
  have hfix : ∀ d : padicInertiaSubgroup p → ℂ_[p],
      (∀ u ∈ V, ∀ v ∈ V, d (u * v) = d u + cyclotomicCharZPow₂ m u * u • d v) →
      (∀ h ∈ V ⊓ cyclotomicCharKer p, d h = 0) → ∀ σ ∈ V, ∀ h ∈ V ⊓ cyclotomicCharKer p, h • d σ = d σ := by
    intro d hd h0 σ hσ h hh
    have hm' : σ⁻¹ * h * σ ∈ V ⊓ cyclotomicCharKer p :=
      ⟨V.mul_mem (V.mul_mem (V.inv_mem hσ) hh.1) hσ, b_HH0_conj σ h hh.2⟩
    have e1 := hd h hh.1 σ hσ
    rw [h0 h hh, cyclotomicCharZPow_eq_one_of_mem_ker m hh.2, one_mul, zero_add] at e1
    have e2 := hd σ hσ _ hm'.1
    rw [h0 _ hm', padicInertiaSubgroup_smul_zero, mul_zero, add_zero, show σ * (σ⁻¹ * h * σ) = h * σ by group]
      at e2
    rw [← e1, e2]
  set d : padicInertiaSubgroup p → ℂ_[p] := fun u => c u - (cyclotomicCharZPow₂ m u * u • (-x0) - (-x0)) with hd
  have hdm : ∀ u ∈ V, ∀ v ∈ V, d (u * v) = d u + cyclotomicCharZPow₂ m u * u • d v :=
    fun u hu v hv => twisted_cocycle_sub_coboundary_mul m c _ u v (hco u hu v hv)
  have hd0 : ∀ h ∈ V ⊓ cyclotomicCharKer p, d h = 0 := fun h hh => by
    simp only [hd]
    rw [hx0 h hh, cyclotomicCharZPow_eq_one_of_mem_ker m hh.2, b_smul_neg]; ring
  obtain ⟨y, hy, hyγ⟩ := exists_twisted_solution_of_fixed V hV m hγ hC hb (d γ) (hfix d hdm hd0 γ hγ)
  set D : padicInertiaSubgroup p → ℂ_[p] := fun u => d u - (cyclotomicCharZPow₂ m u * u • y - y) with hD
  have hDm : ∀ u ∈ V, ∀ v ∈ V, D (u * v) = D u + cyclotomicCharZPow₂ m u * u • D v :=
    fun u hu v hv => twisted_cocycle_sub_coboundary_mul m d _ u v (hdm u hu v hv)
  have hD0 : ∀ h ∈ V ⊓ cyclotomicCharKer p, D h = 0 := fun h hh => by
    simp only [hD]
    rw [hd0 h hh, cyclotomicCharZPow_eq_one_of_mem_ker m hh.2, hy h hh]; ring
  have hDγ : D γ = 0 := by simp only [hD]; rw [hyγ, sub_self]
  refine ⟨y - x0, fun σ hσ => ?_⟩
  have hk : cyclotomicCharZPow₂ m γ * γ • D σ = D σ := by
    have hm' : (σ * γ)⁻¹ * (γ * σ) ∈ V ⊓ cyclotomicCharKer p :=
      ⟨V.mul_mem (V.inv_mem (V.mul_mem hσ hγ)) (V.mul_mem hγ hσ), b_HH0_comm σ γ⟩
    have e1 := hDm γ hγ σ hσ
    rw [hDγ, zero_add] at e1
    have e2 := hDm σ hσ γ hγ
    rw [hDγ, padicInertiaSubgroup_smul_zero, mul_zero, add_zero] at e2
    have e3 := hDm _ (V.mul_mem hσ hγ) _ hm'.1
    rw [hD0 _ hm', padicInertiaSubgroup_smul_zero, mul_zero, add_zero, mul_inv_cancel_left, e2] at e3
    rw [← e1, e3]
  have h0 := hb (D σ) (hfix D hDm hD0 σ hσ)
  rw [hk, sub_self, norm_zero, mul_zero, norm_le_zero_iff] at h0
  simp only [hD, hd] at h0
  rw [b_smul_neg] at h0
  rw [b_smul_sub]
  linear_combination h0

end AbsoluteGrothendieck.GaussFieldAbelConverse.Ch
