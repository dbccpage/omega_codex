import Mathlib

namespace AbsoluteGrothendieck.W72.Sex

section
variable {K : Type} [Field K] [CharZero K] {E : Type} [AddCommGroup E] [Module K E]
  {G : Type} [Group G] [Fintype G] (ρ : G →* Module.End K E)

noncomputable def finiteGroupMeanEnd : Module.End K E := ((Fintype.card G : K)⁻¹) • ∑ g, ρ g

theorem finiteGroupMeanEnd_apply (x : E) : finiteGroupMeanEnd ρ x = ((Fintype.card G : K)⁻¹) • ∑ g, ρ g x := by
  simp [finiteGroupMeanEnd, LinearMap.sum_apply]

theorem coefficientQuotientShortExact_rho_P (g : G) (x : E) : ρ g (finiteGroupMeanEnd ρ x) = finiteGroupMeanEnd ρ x := by
  rw [finiteGroupMeanEnd_apply, map_smul, map_sum]
  congr 1
  have : ∀ h, ρ g (ρ h x) = ρ (g * h) x := fun h => by rw [map_mul]; rfl
  simp only [this]
  exact Equiv.sum_comp (Equiv.mulLeft g) (fun h => ρ h x)

theorem finiteGroupMeanEnd_rho (g : G) (x : E) : finiteGroupMeanEnd ρ (ρ g x) = finiteGroupMeanEnd ρ x := by
  rw [finiteGroupMeanEnd_apply, finiteGroupMeanEnd_apply]
  congr 1
  have : ∀ h, ρ h (ρ g x) = ρ (h * g) x := fun h => by rw [map_mul]; rfl
  simp only [this]
  exact Equiv.sum_comp (Equiv.mulRight g) (fun h => ρ h x)

theorem finiteGroupMeanEnd_fix (x : E) (hx : ∀ g, ρ g x = x) : finiteGroupMeanEnd ρ x = x := by
  rw [finiteGroupMeanEnd_apply]
  simp only [hx, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul K, smul_smul, inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), one_smul]

theorem finiteGroupMeanEnd_P (x : E) : finiteGroupMeanEnd ρ (finiteGroupMeanEnd ρ x) = finiteGroupMeanEnd ρ x :=
  finiteGroupMeanEnd_fix ρ _ fun g => coefficientQuotientShortExact_rho_P ρ g x

theorem finiteGroupMeanEnd_sub (x : E) : finiteGroupMeanEnd ρ (x - finiteGroupMeanEnd ρ x) = 0 := by
  rw [map_sub, finiteGroupMeanEnd_P, sub_self]

structure actionClosedPredicate (Pr : E → Prop) : Prop where
  zero : Pr 0
  add : ∀ x y, Pr x → Pr y → Pr (x + y)
  rat : ∀ (q : ℚ) x, Pr x → Pr ((q : K) • x)
  act : ∀ g x, Pr x → Pr (ρ g x)

variable {ρ}

theorem actionClosedPredicate.sum {Pr : E → Prop} (hC : actionClosedPredicate ρ Pr) {ι : Type} (s : Finset ι) (f : ι → E)
    (hf : ∀ i, Pr (f i)) : Pr (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hC.zero
  | insert a s ha ih => rw [Finset.sum_insert ha]; exact hC.add _ _ (hf a) ih

theorem actionClosedPredicate.neg {Pr : E → Prop} (hC : actionClosedPredicate ρ Pr) (x : E) (hx : Pr x) : Pr (-x) := by
  have := hC.rat (-1) x hx
  simpa using this

theorem actionClosedPredicate.sub {Pr : E → Prop} (hC : actionClosedPredicate ρ Pr) (x y : E) (hx : Pr x) (hy : Pr y) : Pr (x - y) := by
  rw [sub_eq_add_neg]; exact hC.add _ _ hx (hC.neg y hy)

theorem actionClosedPredicate.P {Pr : E → Prop} (hC : actionClosedPredicate ρ Pr) (x : E) (hx : Pr x) : Pr (finiteGroupMeanEnd ρ x) := by
  rw [finiteGroupMeanEnd_apply]
  have h := hC.rat ((Fintype.card G : ℚ)⁻¹) _ (hC.sum Finset.univ (fun g => ρ g x) fun g => hC.act g x hx)
  simpa using h

end
end AbsoluteGrothendieck.W72.Sex
