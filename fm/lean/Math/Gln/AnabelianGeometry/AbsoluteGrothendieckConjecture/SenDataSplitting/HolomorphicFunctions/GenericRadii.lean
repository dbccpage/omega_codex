import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.HolomorphicFunctions.CosetRepresentatives

namespace AbsoluteGrothendieck.W71.Fn
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CharZero CC]
  {io : ℂ_[p] →+* CC} {h : ℕ} {β : (Fin h → ℤ_[p]) → CC}

theorem fn_vals (hio : ∀ a, ‖io a‖ = ‖a‖) (hβ : ∀ a, β a = ∑ i, io (GaussFieldAbelConverse.zc p (a i)) * β (Pi.single i 1))
    {c : ℝ} (hc : 0 < c) : ∃ Vs : Finset ℝ, ∀ a, c ≤ ‖β a‖ → ‖β a‖ ∈ Vs := by
  classical
  obtain ⟨N, hN⟩ := fn_near hio hβ hc
  refine ⟨(padicResidueNet (p := p) h N).image (fun a' => ‖β a'‖), fun a ha => ?_⟩
  obtain ⟨a', ha', hlt⟩ := hN a
  refine Finset.mem_image.mpr ⟨a', ha', ?_⟩
  have hl := AbsoluteGrothendieck.W71.Ch.pointMap_padicInt_linear hβ
  have e : β a' = β a + -β (a - a') := by
    rw [sub_eq_add_neg, hl.2.1, hl.2.2.1]; ring
  have hlt' : ‖-β (a - a')‖ < ‖β a‖ := by rw [norm_neg]; linarith
  rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt'.ne', max_eq_left hlt'.le]

theorem fn_radius [IsAlgClosed CC] (hio : ∀ a, ‖io a‖ = ‖a‖)
    (hβ : ∀ a, β a = ∑ i, io (GaussFieldAbelConverse.zc p (a i)) * β (Pi.single i 1)) (r0 : ℝ) :
    ∃ r : ℝ, r0 ≤ r ∧ 0 < r ∧ (∃ t : CC, ‖t‖ = r) ∧ ∀ a, r * ‖β a‖ ≠ expConvergenceRadius p := by
  classical
  have hom : 0 < expConvergenceRadius p := padicExpRadius_pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  set P : CC := (io (p : ℂ_[p]))⁻¹ with hP
  have hPn : ‖P‖ = p := by
    rw [hP, norm_inv, hio, ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicComplex_norm_algebraMap,
      Padic.norm_p, inv_inv]
  obtain ⟨e, he⟩ := pow_unbounded_of_one_lt r0 hp1
  set c := expConvergenceRadius p / (p : ℝ) ^ (e + 1) with hc
  have hc0 : 0 < c := by positivity
  obtain ⟨Vs, hVs⟩ := fn_vals hio hβ hc0
  set Bd := Vs.image (fun v => expConvergenceRadius p / v)
  set K := Bd.card
  have hK : 0 < K + 1 := Nat.succ_pos K
  let t : ℕ → CC := fun i => Classical.choose (IsAlgClosed.exists_pow_nat_eq (P ^ ((K + 1) * e + i)) hK)
  have ht : ∀ i, t i ^ (K + 1) = P ^ ((K + 1) * e + i) := fun i =>
    Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (P ^ ((K + 1) * e + i)) hK)
  have htn : ∀ i, ‖t i‖ ^ (K + 1) = (p : ℝ) ^ ((K + 1) * e + i) := fun i => by
    rw [← norm_pow, ht, norm_pow, hPn]
  have htp : ∀ i, 0 < ‖t i‖ := fun i => by
    by_contra hn
    have h0 : ‖t i‖ = 0 := le_antisymm (not_lt.mp hn) (norm_nonneg _)
    have := htn i
    rw [h0, zero_pow (by omega)] at this
    exact absurd this.symm (by positivity)
  have hlo : ∀ i, (p : ℝ) ^ e ≤ ‖t i‖ := fun i => by
    refine (pow_le_pow_iff_left₀ (by positivity) (htp i).le (by omega : K + 1 ≠ 0)).mp ?_
    rw [htn, ← pow_mul, mul_comm]
    exact pow_le_pow_right₀ hp1.le (by omega)
  have hhi : ∀ i ∈ Finset.range (K + 1), ‖t i‖ ≤ (p : ℝ) ^ (e + 1) := fun i hi => by
    have hi' := Finset.mem_range.mp hi
    refine (pow_le_pow_iff_left₀ (htp i).le (by positivity) (by omega : K + 1 ≠ 0)).mp ?_
    rw [htn, ← pow_mul, mul_comm]
    exact pow_le_pow_right₀ hp1.le (by nlinarith)
  have hinj : Set.InjOn (fun i => ‖t i‖) (Finset.range (K + 1) : Set ℕ) := by
    intro i _ j _ hij
    have := congrArg (· ^ (K + 1)) hij
    simp only [htn] at this
    have := pow_right_injective₀ hp0 hp1.ne' this
    omega
  by_contra hall
  push_neg at hall
  have hmaps : ∀ i ∈ Finset.range (K + 1), ‖t i‖ ∈ Bd := by
    intro i hi
    obtain ⟨a, ha⟩ := hall (‖t i‖) (he.le.trans (hlo i)) (htp i) ⟨t i, rfl⟩
    have hv : ‖β a‖ = expConvergenceRadius p / ‖t i‖ := by
      rw [eq_div_iff (htp i).ne', mul_comm]; exact ha
    have hcv : c ≤ ‖β a‖ := by
      rw [hv, hc]; exact div_le_div_of_nonneg_left hom.le (htp i) (hhi i hi)
    refine Finset.mem_image.mpr ⟨‖β a‖, hVs a hcv, ?_⟩
    rw [hv]; field_simp
  have := Finset.card_le_card_of_injOn (fun i => ‖t i‖) hmaps hinj
  rw [Finset.card_range] at this
  omega
end
end AbsoluteGrothendieck.W71.Fn
