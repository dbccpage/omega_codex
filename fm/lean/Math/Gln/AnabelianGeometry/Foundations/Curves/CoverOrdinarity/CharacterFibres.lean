import Mathlib

noncomputable section
open Classical
namespace PadicSections.G.Mv

theorem card_ker_mul_orderOf {Ω G : Type} [Field Ω] [CommGroup G] [Fintype G] (ψ : G →* Ωˣ) :
    (Finset.univ.filter (fun g => ψ g = 1)).card * orderOf ψ = Fintype.card G := by
  have h1 : (Finset.univ.filter (fun g => ψ g = 1)).card = Nat.card ψ.ker := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun g => (MonoidHom.mem_ker).symm)
  have h2 : orderOf ψ = Nat.card ψ.range := by
    rw [← IsCyclic.exponent_eq_card]
    apply Nat.dvd_antisymm
    · rw [orderOf_dvd_iff_pow_eq_one]
      refine MonoidHom.ext fun g => ?_
      have := Monoid.pow_exponent_eq_one (⟨ψ g, g, rfl⟩ : ψ.range)
      rw [Subtype.ext_iff] at this
      simpa [MonoidHom.pow_apply] using this
    · rw [Monoid.exponent_dvd_iff_forall_pow_eq_one]
      rintro ⟨y, g, rfl⟩
      apply Subtype.ext
      simp only [SubgroupClass.coe_pow, OneMemClass.coe_one]
      rw [← MonoidHom.pow_apply, pow_orderOf_eq_one]
      rfl
  rw [h1, h2, ← Nat.card_congr (QuotientGroup.quotientKerEquivRange ψ).toEquiv, mul_comm,
    ← Subgroup.card_eq_card_quotient_mul_card_subgroup, Nat.card_eq_fintype_card]

theorem sum_fibre_indicator_eq_sum_ker_indicator {Ω G : Type} [Field Ω] [CommGroup G] [Fintype G] (ψ : G →* Ωˣ) (g : G) :
    (∑ g' : G, (if ψ g' = ψ g then (1 : ℤ) else 0)) = ∑ g' : G, (if ψ g' = 1 then (1 : ℤ) else 0) := by
  refine Fintype.sum_equiv (Equiv.mulLeft g⁻¹) _ _ (fun g' => ?_)
  by_cases h : ψ g' = ψ g
  · simp [h, map_mul, map_inv]
  · have h' : ¬ (ψ g)⁻¹ * ψ g' = 1 := fun h' => h (inv_mul_eq_one.mp h').symm
    simp [h, h', map_mul, map_inv]

end PadicSections.G.Mv
