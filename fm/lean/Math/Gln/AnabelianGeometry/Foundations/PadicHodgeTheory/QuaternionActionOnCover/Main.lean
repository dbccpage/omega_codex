import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.QuaternionActionOnCover.Commutation
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

theorem teichmuller_eq_of_norm_sub_lt_one {l : ℕ} [Fact l.Prime] {u v : ℂ_[l]} (hu : u ^ l ^ 2 = u) (hv : v ^ l ^ 2 = v)
    (h : ‖v - u‖ < 1) : v = u := by
  have hl : l.Prime := Fact.out
  have hq : 2 ≤ l ^ 2 := by nlinarith [hl.two_le]
  have hle : ∀ w : ℂ_[l], w ^ l ^ 2 = w → ‖w‖ ≤ 1 := fun w hw => by
    by_contra hc; push Not at hc
    have e : ‖w‖ ^ l ^ 2 = ‖w‖ := by rw [← norm_pow, hw]
    have := pow_le_pow_right₀ hc.le hq
    nlinarith
  have hu1 := hle u hu
  have hv1 := hle v hv
  set G := ∑ i ∈ Finset.range (l ^ 2), v ^ i * u ^ (l ^ 2 - 1 - i) with hG
  have hfac : (v - u) * (G - 1) = 0 := by
    have : v ^ l ^ 2 - u ^ l ^ 2 = G * (v - u) := (Commute.geom_sum₂_mul (Commute.all _ _) _).symm
    have e : (v - u) * (G - 1) = (v ^ l ^ 2 - u ^ l ^ 2) - (v - u) := by rw [this]; ring
    rw [e, hu, hv, sub_self]
  have hG1 : ‖G‖ < 1 := by
    have e0 : G = ∑ i ∈ Finset.range (l ^ 2), (v ^ i - u ^ i) * u ^ (l ^ 2 - 1 - i) +
        ∑ i ∈ Finset.range (l ^ 2), u ^ (l ^ 2 - 1) := by
      rw [hG, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [sub_mul, ← pow_add, show i + (l ^ 2 - 1 - i) = l ^ 2 - 1 by omega]; ring
    have e : G = ∑ i ∈ Finset.range (l ^ 2), (v ^ i - u ^ i) * u ^ (l ^ 2 - 1 - i) + (l ^ 2 : ℕ) * u ^ (l ^ 2 - 1) := by
      rw [e0, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [e]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
    · refine lt_of_le_of_lt (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg (v - u)) ?_) h
      intro i _
      refine (norm_mul_le _ _).trans ?_
      have h1 := norm_pow_sub_pow_le_norm_sub₅ hv1 hu1 (norm_pow_le_one_padicComplex _ hv1) (norm_pow_le_one_padicComplex _ hu1) i
      have h2 : ‖u ^ (l ^ 2 - 1 - i)‖ ≤ 1 := norm_pow_le_one_padicComplex _ hu1 _
      nlinarith [norm_nonneg (v ^ i - u ^ i), norm_nonneg (u ^ (l ^ 2 - 1 - i)), norm_nonneg (v - u)]
    · rw [norm_mul]
      have h1 : ‖((l ^ 2 : ℕ) : ℂ_[l])‖ ≤ (l : ℝ)⁻¹ := norm_natCast_le_inv_of_dvd (dvd_pow_self l two_ne_zero)
      have h2 : ‖u ^ (l ^ 2 - 1)‖ ≤ 1 := norm_pow_le_one_padicComplex _ hu1 _
      have h3 : (l : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hl.one_lt)
      nlinarith [norm_nonneg ((l ^ 2 : ℕ) : ℂ_[l]), norm_nonneg (u ^ (l ^ 2 - 1))]
  have hG1' : G - 1 ≠ 0 := by
    intro h0
    have : G = 1 := sub_eq_zero.1 h0
    rw [this, norm_one] at hG1; exact lt_irrefl _ hG1
  exact sub_eq_zero.1 ((mul_eq_zero.1 hfac).resolve_right hG1')

theorem quaternion_action_on_cover_holds (hM0 : M0) (hN1 : N1) (hN4 : N4) (hW2 : W2) (hT0 : T0) (hG0 : G0) (hL0 : L0) (hL2 : L2) :
    G4 := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y
  have hTU := divisionTowerUniqueness_holds hG0 hL0 hL2 hN1
  have hl : l.Prime := Fact.out
  refine ⟨smul_id_lifts_frobenius hM0 hN1 Y, linearIndependent_cover_generators hM0 Y, fun c hc => isUnit_quaternionIntCombination_cover hM0 hT0 Y c hc, fun σ s hσ => ?_,
    fun σ m hWm => ?_⟩
  · have hψ : E.C.LiftsCoefficientMap E.C (fun c => σ c ^ l ^ 0) ρ (E.V.g σ).toAddMonoidHom :=
      lifts_congr_of_close E.C E.C σ _ (fun c _ => by
        simp only [pow_zero, pow_one, sub_self, norm_zero]
        exact le_of_lt (lt_of_lt_of_le (inv_pos.2 (by exact_mod_cast hl.pos)) P.ul.2.2.1)) _
        (E.V.md.2.2.2.2 σ hσ)
    have hfix : ∀ c : ℂ_[l], c ^ l ^ 2 = c → σ c ^ l ^ 0 = c := fun c hc => by
      rw [pow_zero, pow_one]; exact hσ.2 c (E.ok.2.2.2.1 c hc)
    refine LinearMap.ext fun z => ?_
    exact (lift_commutes_quaternion_generator hM0 hN1 tiltOfIsometryIsRingHom_holds pointMapCommutesWithRationalMap_holds hTU Y σ hσ.1 0 hfix _ hψ s z)
  · obtain ⟨g, hg⟩ := exists_unit_lift_twisted_power hN1 hW2 hN4 E σ m hWm
    refine ⟨g, hg, fun s => LinearMap.ext fun z => ?_⟩
    have hfix : ∀ c : ℂ_[l], c ^ l ^ 2 = c → σ c ^ l ^ m = c := fun c hc => by
      have hc1 : ‖c‖ ≤ 1 := by
        by_contra h; push Not at h
        have e : ‖c‖ ^ l ^ 2 = ‖c‖ := by rw [← norm_pow, hc]
        have := pow_le_pow_right₀ h.le (show 2 ≤ l ^ 2 by nlinarith [hl.two_le])
        nlinarith
      refine teichmuller_eq_of_norm_sub_lt_one hc (by rw [← pow_mul, mul_comm, pow_mul, ← map_pow, hc]) (hWm.2.2 c hc1)
    exact lift_commutes_quaternion_generator hM0 hN1 tiltOfIsometryIsRingHom_holds pointMapCommutesWithRationalMap_holds hTU Y σ hWm.1 m hfix _ hg s z

end PadicSections.G.LocalCurveModels
