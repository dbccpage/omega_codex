import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.TwistedCohomology.TwistedEquation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.TwistedCohomology.KernelCoboundaries
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.TwistedCocycleStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.Theorems

noncomputable section

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData Filter Topology

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.Ch

variable {p : ℕ} [hp : Fact (Nat.Prime p)]

theorem exists_twisted_solution_of_fixed (V : Subgroup (padicInertiaSubgroup p)) (hV : IsOpen (V : Set (padicInertiaSubgroup p))) (m : ℤ)
    {γ : padicInertiaSubgroup p} (hγ : γ ∈ V) {C : ℝ} (hC : 0 < C)
    (hb : ∀ o : ℂ_[p], (∀ h ∈ V ⊓ cyclotomicCharKer p, h • o = o) → ‖o‖ ≤ C * ‖cyclotomicCharZPow₂ m γ * γ • o - o‖)
    (e : ℂ_[p]) (he : ∀ h ∈ V ⊓ cyclotomicCharKer p, h • e = e) :
    ∃ y : ℂ_[p], (∀ h ∈ V ⊓ cyclotomicCharKer p, h • y = y) ∧ cyclotomicCharZPow₂ m γ * γ • y - y = e := by
  let X : AddSubgroup ℂ_[p] :=
    { carrier := {o | ∀ h ∈ V ⊓ cyclotomicCharKer p, h • o = o}
      add_mem' := fun ha hb h hh => by rw [bd_smul_add, ha h hh, hb h hh]
      zero_mem' := fun h _ => padicInertiaSubgroup_smul_zero h
      neg_mem' := fun ha h hh => by rw [b_smul_neg, ha h hh] }
  have hX : IsClosed (X : Set ℂ_[p]) := by
    have : (X : Set ℂ_[p]) = ⋂ h ∈ V ⊓ cyclotomicCharKer p, {o | h • o = o} := by
      ext o; simp only [Set.mem_iInter]; rfl
    rw [this]
    exact isClosed_biInter fun h _ => isClosed_eq (continuous_inertia_smul h) continuous_id
  have : CompleteSpace X := hX.completeSpace_coe
  let T : X →+ ℂ_[p] := AddMonoidHom.mk' (fun o => cyclotomicCharZPow₂ m γ * γ • (o : ℂ_[p]) - o) (fun a b => by
    rw [AddSubgroup.coe_add, bd_smul_add]; ring)
  have hTc : Continuous T :=
    (continuous_const.mul ((continuous_inertia_smul γ).comp continuous_subtype_val)).sub
      continuous_subtype_val
  have hanti : AntilipschitzWith ⟨C, hC.le⟩ T :=
    AddMonoidHomClass.antilipschitz_of_bound T fun o => hb o o.2
  have hcl : IsClosed (Set.range T) :=
    hanti.isClosed_range (uniformContinuous_addMonoidHom_of_continuous hTc)
  have h1 := mem_closure_algebraicFixedSubfield_of_fixed (V ⊓ cyclotomicCharKer p) ((V.isClosed_of_isOpen hV).inter HH0_closed) e he
  obtain ⟨y, hy⟩ := closure_minimal (t := Set.range T) (fun z hz => by
    obtain ⟨y, h2, h3⟩ := exists_twisted_solution_of_mem_algebraicFixedSubfield V m hγ (fun o ho h0 => by
      have := hb o ho
      rwa [h0, norm_zero, mul_zero, norm_le_zero_iff] at this) z hz
    exact ⟨⟨y, h2⟩, h3⟩) hcl h1
  exact ⟨y, y.2, hy⟩

theorem twisted_cocycle_sub_coboundary_mul (m : ℤ) (c : padicInertiaSubgroup p → ℂ_[p]) (y : ℂ_[p]) (u v : padicInertiaSubgroup p)
    (h : c (u * v) = c u + cyclotomicCharZPow₂ m u * u • c v) :
    c (u * v) - (cyclotomicCharZPow₂ m (u * v) * (u * v) • y - y) = c u - (cyclotomicCharZPow₂ m u * u • y - y) +
      cyclotomicCharZPow₂ m u * u • (c v - (cyclotomicCharZPow₂ m v * v • y - y)) := by
  rw [h, twisted_coboundary_mul, b_smul_sub u (c v)]
  ring

theorem tate_twist_h1_cp_vanishes : TateTwistH1VanishingCp := by
  intro p _ V m c hp3 hV hm hc hco
  change ∀ u ∈ V, ∀ u' ∈ V, c (u * u') = c u + cyclotomicCharZPow₂ m u * u • c u' at hco
  change ∃ y : ℂ_[p], ∀ u ∈ V, c u = cyclotomicCharZPow₂ m u * u • y - y
  obtain ⟨x0, hx0⟩ := cocycle_eq_coboundary_on_cyclotomicCharKer (AbsoluteGrothendieck.SenDataFromTilt.Top.tateSenTraceCp_of_three_le p hp3) V hV c hc (fun σ hσ τ hτ => by
    rw [hco σ hσ.1 τ hτ.1, cyclotomicCharZPow_eq_one_of_mem_ker m hσ.2, one_mul])
  obtain ⟨γ, hγ, C, hC, hb⟩ := tate_bound_twisted_operator hp3 V hV hm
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
