import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SteinbergSymbols.CriticalUnitLevel.ResidueGroup
namespace AbsoluteGrothendieck.LocalSteinbergForms.FilB
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [NormedField K] [IsUltrametricDist K]
variable {ρ : ℝ} {e : ℕ} {ζ : K}

def artinSchreierLiftRoot (B : Base p K ρ e ζ) (i : ℕ) : closedUnitBallAddSubgroup K := ⟨(ζ ^ i - 1) / (ζ - 1), norm_pow_sub_one_div_sub_one_le_one B i⟩

theorem artinSchreierLift_root_eq_zero (B : Base p K ρ e ζ) {i : ℕ} (hi : i < p) : artinSchreierLift p ζ ((ζ ^ i - 1) / (ζ - 1)) = 0 := by
  rw [f_prod B]
  exact Finset.prod_eq_zero (Finset.mem_range.2 hi) (sub_self _)

theorem card_ker_residueArtinSchreier_le (B : Base p K ρ e ζ) : Nat.card (residueArtinSchreier B).ker ≤ p := by
  have hmem : ∀ i : Fin p, (QuotientAddGroup.mk (artinSchreierLiftRoot B i) : residueAddGroup K) ∈ (residueArtinSchreier B).ker := by
    intro i
    rw [AddMonoidHom.mem_ker, residueArtinSchreier_mk, QuotientAddGroup.eq_zero_iff, mem_openUnitBallAddSubgroup]
    simp only [artinSchreierLiftRoot]
    rw [artinSchreierLift_root_eq_zero B i.2, norm_zero]; exact one_pos
  have hs : Function.Surjective (fun i : Fin p => (⟨_, hmem i⟩ : (residueArtinSchreier B).ker)) := by
    rintro ⟨z, hz⟩
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective z
    rw [AddMonoidHom.mem_ker, residueArtinSchreier_mk, QuotientAddGroup.eq_zero_iff, mem_openUnitBallAddSubgroup] at hz
    obtain ⟨i, hi, hti⟩ := exists_root_near_of_norm_artinSchreierLift_lt_one B t.2 hz
    refine ⟨⟨i, hi⟩, Subtype.ext ?_⟩
    simp only
    rw [residueAddGroup_mk_eq_iff]
    simp only [artinSchreierLiftRoot]
    exact hti
  simpa using Nat.card_le_card_of_surjective _ hs

theorem not_surjective_residueArtinSchreier (B : Base p K ρ e ζ) : ¬ Function.Surjective (residueArtinSchreier B) := by
  have : Finite (residueAddGroup K) := k_finite B.cpt
  rw [← Finite.injective_iff_surjective]
  intro hinj
  have h1 : residueArtinSchreier B (QuotientAddGroup.mk (artinSchreierLiftRoot B 1)) = residueArtinSchreier B 0 := by
    rw [map_zero, residueArtinSchreier_mk, QuotientAddGroup.eq_zero_iff, mem_openUnitBallAddSubgroup]
    simp only [artinSchreierLiftRoot]
    rw [artinSchreierLift_root_eq_zero B hp.out.one_lt, norm_zero]; exact one_pos
  have h2 := hinj h1
  rw [QuotientAddGroup.eq_zero_iff, mem_openUnitBallAddSubgroup] at h2
  simp only [artinSchreierLiftRoot, pow_one] at h2
  rw [div_self (zeta_sub_one_ne_zero_of_base B), norm_one] at h2
  exact lt_irrefl _ h2

theorem range_card (B : Base p K ρ e ζ) : Nat.card (residueToPowerClasses B).range ≤ p := by
  have : Finite (residueAddGroup K) := k_finite B.cpt
  have h1 := AddSubgroup.card_mul_index (residueArtinSchreier B).ker
  have h2 := AddSubgroup.index_ker (residueArtinSchreier B)
  have h3 := AddSubgroup.card_mul_index (residueArtinSchreier B).range
  have h4 := AddSubgroup.index_ker (residueToPowerClasses B)
  have h5 := AddSubgroup.index_dvd_of_le (range_residueArtinSchreier_le_ker B)
  have hpos : 0 < Nat.card (residueArtinSchreier B).range := Nat.card_pos
  have heq : (residueArtinSchreier B).range.index = Nat.card (residueArtinSchreier B).ker := by
    rw [h2] at h1
    have : Nat.card (residueArtinSchreier B).range * (residueArtinSchreier B).range.index =
        Nat.card (residueArtinSchreier B).range * Nat.card (residueArtinSchreier B).ker := by rw [h3, ← h1, mul_comm]
    exact Nat.eq_of_mul_eq_mul_left hpos this
  have hipos : 0 < (residueArtinSchreier B).range.index := by
    rw [heq]; exact Nat.card_pos
  rw [← h4]
  exact (Nat.le_of_dvd hipos h5).trans (heq ▸ card_ker_residueArtinSchreier_le B)

end
end AbsoluteGrothendieck.LocalSteinbergForms.FilB
