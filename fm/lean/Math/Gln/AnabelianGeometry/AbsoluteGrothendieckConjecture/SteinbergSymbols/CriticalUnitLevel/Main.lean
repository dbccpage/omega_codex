import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SteinbergSymbols.CriticalUnitLevel.RootCount
namespace AbsoluteGrothendieck.LocalSteinbergForms.FilB
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [NormedField K] [IsUltrametricDist K]
variable {ρ : ℝ} {e : ℕ} {ζ : K}

theorem criticalUnitLevel_cyclic_ne_zero (B : Base p K ρ e ζ) :
    ∃ om ∈ U p K ρ (p * e), om ≠ 0 ∧ ∀ w ∈ U p K ρ (p * e), ∃ s : ℕ, w = s • om := by
  have : Finite (residueAddGroup K) := k_finite B.cpt
  have hpe : 1 ≤ p * e := by have := B.e_pos; have := hp.out.one_lt; nlinarith
  have hl := zeta_sub_one_ne_zero_of_base B
  have hL : (ζ - 1) ^ p ≠ 0 := pow_ne_zero _ hl
  obtain ⟨z, hz⟩ : ∃ z, ∀ a, residueArtinSchreier B a ≠ z := by
    have := not_surjective_residueArtinSchreier B
    simp only [Function.Surjective, not_forall, not_exists] at this
    exact this
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective z
  set om := criticalUnitClass p ζ (y : K)
  have hU : ∀ w ∈ U p K ρ (p * e), w ∈ (residueToPowerClasses B).range := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := (SteinbergSymbolBasics.mem_U B.pos B.lt hpe).1 hw
    have hy' : ‖-x / (ζ - 1) ^ p‖ ≤ 1 := by
      rw [norm_div, norm_neg, norm_zeta_sub_one_pow_prime B, div_le_one (pow_pos B.pos _)]; exact hx
    refine ⟨QuotientAddGroup.mk ⟨-x / (ζ - 1) ^ p, hy'⟩, ?_⟩
    rw [residueToPowerClasses_mk]
    simp only [criticalUnitClass]
    rw [mul_div_cancel₀ _ hL, ← sub_eq_add_neg]
  have hom_mem : om ∈ U p K ρ (p * e) := by
    have h : ‖-((ζ - 1) ^ p * (y : K))‖ ≤ ρ ^ (p * e) := by
      rw [norm_neg, norm_mul, norm_zeta_sub_one_pow_prime B]
      exact (mul_le_mul_of_nonneg_left y.2 (pow_pos B.pos _).le).trans (mul_one _).le
    have := SteinbergSymbolBasics.cl_mem_U (p := p) (K := K) (ρ := ρ) h
    rw [sub_neg_eq_add] at this
    exact this
  have hom0 : om ≠ 0 := by
    intro h0
    obtain ⟨t, ht, hft⟩ := exists_artinSchreierLift_eq_of_criticalUnitClass_eq_zero B y.2 h0
    apply hz (QuotientAddGroup.mk ⟨t, ht⟩)
    rw [residueArtinSchreier_mk]
    congr 1
    exact Subtype.ext hft
  have hrange : om ∈ (residueToPowerClasses B).range := ⟨QuotientAddGroup.mk y, residueToPowerClasses_mk B y⟩
  have hfin : Finite (residueToPowerClasses B).range := Finite.of_surjective _ (residueToPowerClasses B).rangeRestrict_surjective
  have hord : addOrderOf om = p := addOrderOf_eq_prime (SteinbergSymbolBasics.nsmul_self om) hom0
  have heq : AddSubgroup.zmultiples om = (residueToPowerClasses B).range := by
    refine AddSubgroup.eq_of_le_of_card_ge (AddSubgroup.zmultiples_le.2 hrange) ?_
    rw [Nat.card_zmultiples, hord]
    exact range_card B
  have hfo : IsOfFinAddOrder om := by
    rw [← addOrderOf_pos_iff, hord]; exact hp.out.pos
  refine ⟨om, hom_mem, hom0, fun w hw => ?_⟩
  have h1 : w ∈ AddSubgroup.zmultiples om := heq ▸ hU w hw
  rw [← hfo.mem_multiples_iff_mem_zmultiples, AddSubmonoid.mem_multiples_iff] at h1
  obtain ⟨n, hn⟩ := h1
  exact ⟨n, hn.symm⟩

theorem filtrationPartBOfBase_holds : FiltrationPartBOfBase p := by
  intro K _ _ ρ e ζ B
  exact ⟨fun n x hn hx => exists_pow_prime_eq_one_sub_near_one B n x hn hx, criticalUnitLevel_cyclic_ne_zero B⟩

end
end AbsoluteGrothendieck.LocalSteinbergForms.FilB
