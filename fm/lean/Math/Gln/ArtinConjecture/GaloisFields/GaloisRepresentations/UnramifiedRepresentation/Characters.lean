import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.IntegralCrystallineCharacters
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineCharacters.CharacterLimits
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.CyclotomicCharacter
set_option autoImplicit false

open PadicHodge Filter Topology

namespace ArtinGaloisProofs.UnramifiedRepresentationExistence
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_unramified_character_apply_eq {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) {f : ℕ} (hf : PeriodModule.RDx H f) {γ : Γ p}
    (hγ : γ ∈ H) (hd : Deg γ 0 f) (c : Qp p) : ∃ F : Γ p → Qp p, (∀ a ∈ H, ∀ b ∈ H, F (a * b) = F a * F b) ∧
      ContinuousOn F H ∧ (∀ g ∈ H, Deg g 0 0 → F g = 1) ∧ (‖c‖ = 1 → F γ = c) := by
  by_cases hc : ‖c‖ = 1
  swap
  · exact ⟨fun _ => 1, fun _ _ _ _ => (mul_one 1).symm, continuousOn_const, fun _ _ _ => rfl,
      fun h => absurd h hc⟩
  have f0 : 0 < f := hf.1.1
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq c f0
  have hu1 : ‖u‖ = 1 := by
    have : ‖u‖ ^ f = 1 := by rw [← norm_pow, hu, hc]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) f0.ne').1 this
  obtain ⟨ξ, w, m, m0, hξ, rfl, hw⟩ := SemistableCompatibility.UnitDecompositionUnramified.decomp_unit hu1
  obtain ⟨χ, χm, χn, ⟨U, Uo, hU⟩, χi, χd⟩ := SemistableCompatibility.UnramifiedCharacterFrobeniusValue.fin_chr hH hf hd m0 (Ω := ξ ^ f)
    (by rw [← pow_mul, mul_comm, pow_mul, hξ, one_pow])
  obtain ⟨φ, φm, φn, φc, φi, φd⟩ := SemistableCompatibility.UnitDecompositionUnramified.exists_unramified_char_of_one_unit hw
  refine ⟨fun g => χ g * φ g, fun a ha b hb => ?_, ?_, fun g hg h0 => ?_, fun _ => ?_⟩
  · (try simp only); rw [χm a ha b hb, φm]; ring
  · refine PeriodModule.NearTrivialCharacterContinuity.continuousOn_of_close_to_one (fun a ha b hb => by rw [χm a ha b hb, φm]; ring)
      (fun g _ => by rw [norm_mul, χn, φn, one_mul]) fun k => ?_
    obtain ⟨U', U'o, h⟩ := φc k
    refine ⟨U ⊓ U', by rw [Subgroup.coe_inf]; exact Uo.inter U'o, fun g hg gH => ?_⟩
    rw [hU g hg.1 gH, one_mul]; exact h g hg.2
  · (try simp only); rw [χi g hg h0, φi g h0, one_mul]
  · try simp only
    rw [χd γ hγ 1 (by rw [mul_one]; exact hd), φd γ f hd, pow_one, ← mul_pow, hu]

theorem nzp (t : ℤ_[p]) : ‖algebraMap ℤ_[p] (Qp p) t‖ ≤ 1 := by
  have h := SemistableCompatibility.CyclotomicCharacterNorm.norm_padicInt_algebraMap_cp t
  rw [PadicComplex.norm_extends] at h
  rw [h]; exact t.norm_le_one

theorem exists_continuous_additive_degree {f : ℕ} (f0 : 0 < f) {γ : Γ p} (hd : Deg γ 0 f) : ∃ z : Γ p → Qp p,
    (∀ a b, z (a * b) = z a + z b) ∧ Continuous z ∧ (∀ g, Deg g 0 0 → z g = 0) ∧ z γ = 1 := by
  have fne : (f : Qp p) ≠ 0 := Nat.cast_ne_zero.2 f0.ne'
  refine ⟨fun g => -(algebraMap ℤ_[p] (Qp p) (PeriodModule.UnramifiedAdditiveCharacter.nu g)) / f, fun a b => ?_, ?_, fun g hg => ?_, ?_⟩
  · (try simp only); rw [PeriodModule.UnramifiedAdditiveCharacter.nu_mul, map_add]; ring
  · rw [continuous_iff_continuousAt]; intro h
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (mul_pos hε (norm_pos_iff.2 fne)) (PeriodModule.PrincipalUnitRoots.norm_p_lt_one₃ (p := p))
    obtain ⟨U, hU, hcU⟩ := PeriodModule.UnramifiedAdditiveCharacter.exists_open_subgroup_pow_dvd_nu (p := p) k
    have ho : IsOpen {x : Γ p | h⁻¹ * x ∈ U} := hU.preimage (continuous_const.mul continuous_id)
    have hmem : {x : Γ p | h⁻¹ * x ∈ U} ∈ 𝓝 h := ho.mem_nhds (by simp [U.one_mem])
    filter_upwards [hmem] with x hx
    obtain ⟨t, ht⟩ := hcU _ hx
    have e : PeriodModule.UnramifiedAdditiveCharacter.nu x = PeriodModule.UnramifiedAdditiveCharacter.nu h + PeriodModule.UnramifiedAdditiveCharacter.nu (h⁻¹ * x) := by
      rw [← PeriodModule.UnramifiedAdditiveCharacter.nu_mul, mul_inv_cancel_left]
    rw [dist_eq_norm, e, ht, map_add, map_mul, map_pow, map_natCast,
      show -((algebraMap ℤ_[p] (Qp p)) (PeriodModule.UnramifiedAdditiveCharacter.nu h) + (p : Qp p) ^ k * (algebraMap ℤ_[p] (Qp p)) t) / f -
        -(algebraMap ℤ_[p] (Qp p)) (PeriodModule.UnramifiedAdditiveCharacter.nu h) / f = -((p : Qp p) ^ k * (algebraMap ℤ_[p] (Qp p)) t) / f by ring,
      norm_div, norm_neg, norm_mul, norm_pow, div_lt_iff₀ (norm_pos_iff.2 fne)]
    calc ‖(p : Qp p)‖ ^ k * ‖algebraMap ℤ_[p] (Qp p) t‖ ≤ ‖(p : Qp p)‖ ^ k * 1 :=
          mul_le_mul_of_nonneg_left (nzp t) (pow_nonneg (norm_nonneg _) _)
      _ < ε * ‖(f : Qp p)‖ := by rw [mul_one]; exact hk
  · (try simp only); rw [PeriodModule.UnramifiedAdditiveCharacter.nu_in hg, map_zero, neg_zero, zero_div]
  · (try simp only); rw [PeriodModule.UnramifiedPowerFrobenius.nu_frob hd, map_neg, neg_neg, map_natCast, div_self fne]

end
end ArtinGaloisProofs.UnramifiedRepresentationExistence
