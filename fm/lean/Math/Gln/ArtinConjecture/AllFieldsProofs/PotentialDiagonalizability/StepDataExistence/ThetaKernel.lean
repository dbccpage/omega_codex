import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.StepDataExistence.Components
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.SpecialFibreStepConstruction
open PadicHodge BreuilKisin BreuilKisin.PowerSeriesFiltrations PadicHodge.O ArtinAllFieldsProofs.PotentialDiagonalisability
open scoped TensorProduct Classical
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E]

theorem ker_step (B : Base p) {ϖ : OE E} (hE : IsSplittingCoefficientField B E ϖ) {σ : Sg E} {τ : SgK B.𝒦 E} (h : Lies σ τ)
    {a : IntegersTensorAinf E} (ha : a ∈ BreuilKisinCoeffSubmodule B.𝒦 E B.x) (h0 : thS σ a = 0) :
    ∃ b ∈ BreuilKisinCoeffSubmodule B.𝒦 E B.x, ∃ a' ∈ BreuilKisinCoeffSubmodule B.𝒦 E B.x, thS σ a' = 0 ∧
      a = componentXiElement B τ * b + algebraMap _ (IntegersTensorAinf E) ϖ * a' := by
  have hj : jS σ = jK τ := lies_j B hE h (σOf_lies τ)
  have hy := red_mem_breuilKisinImageInTilt B hE (jK τ) ha
  have hp0 : pi0 p (red (jK τ) a) = 0 := by
    rw [← hj, ← residue_integralTheta σ a]
    have : thO σ a = 0 := Subtype.ext (h0.trans (ZeroMemClass.coe_zero _).symm)
    rw [this, map_zero]
  obtain ⟨Y, hY, hYe⟩ := mem_breuilKisinImageInTilt_iff.1 hy
  obtain ⟨w, hw, Y1, hY1, rfl⟩ := exists_eq_add_tm_mul_of_mem_SS (hWB B) (specialFibre_B B) hY
  obtain ⟨n, hn, e⟩ := exists_pow_fixed_zerothCoeff (hWB B) hw
  have h1 : pi0 p (c0 w) = c0 w := (fl1.pi0_fix _ n hn e).1
  have h2 : pi0 p B.x = 0 := pi0_small fl1 (specialFibre_B B).lt
  have hw0 : c0 w = 0 := by
    rw [← hYe, map_add, map_mul, coeffZero_teichmuller, map_add, map_mul, h1, h2, zero_mul, add_zero] at hp0; exact hp0
  have hyz : red (jK τ) a = B.x * c0 Y1 := by rw [← hYe, map_add, map_mul, coeffZero_teichmuller, hw0, zero_add]
  have hz : c0 Y1 ∈ BreuilKisinImageInTilt (WittSubringOfBase B) B.x := mem_breuilKisinImageInTilt_iff.2 ⟨Y1, hY1, rfl⟩
  obtain ⟨b, hb, hbr⟩ := exists_breuilKisin_lift_of_red B (fun ψ => if ψ = jK τ then -c0 Y1 else red ψ a) (fun ψ => by
    split_ifs
    exacts [neg_mem hz, red_mem_breuilKisinImageInTilt B hE ψ ha]) hE
  have hϖ := hE.unif
  obtain ⟨a', ha'⟩ := (red_ker' hϖ (a - componentXiElement B τ * b)).1 fun ψ => by
    rw [map_sub, map_mul, hbr, red_componentXiElement]
    split_ifs with hψ
    · rw [hψ, hyz]; ring
    · ring
  have ha'S : a' ∈ BreuilKisinCoeffSubmodule B.𝒦 E B.x := breuilKisinCoeffSubmodule_sat (hWB B) (specialFibre_B B) hϖ (by
    rw [← ha']; exact Submodule.sub_mem _ ha (breuilKisinCoeffSubmodule_mul₂ B (xiK_breuilKisinCoeffSubmodule B hE τ) hb))
  refine ⟨b, hb, a', ha'S, ?_, by linear_combination ha'⟩
  have e3 := congrArg (thS σ) ha'
  rw [map_sub, h0, map_mul, theta_componentXiElement B hE h, zero_mul, sub_zero, map_mul, thetaEmbedding_algebraMap, eq_comm, mul_eq_zero] at e3
  exact e3.resolve_left fun h => hϖ.2.1 (by rw [← norm_eq_zero, ← norm_embedding_integer σ, h, norm_zero])

theorem ker_dvd (B : Base p) {ϖ : OE E} (hE : IsSplittingCoefficientField B E ϖ) {σ : Sg E} {τ : SgK B.𝒦 E} (h : Lies σ τ)
    {a : IntegersTensorAinf E} (ha : a ∈ BreuilKisinCoeffSubmodule B.𝒦 E B.x) (h0 : thS σ a = 0) : componentXiElement B τ ∣ a := by
  haveI := isAdicComplete_TO_span_of_dvd_p (u_dvd_p hE.unif) hE.unif.2.2.1
  exact dvd_of_iter (algebraMap _ (IntegersTensorAinf E) ϖ) (componentXiElement B τ) (fun a => a ∈ BreuilKisinCoeffSubmodule B.𝒦 E B.x ∧ thS σ a = 0)
    (fun a ha => by
      obtain ⟨b, -, a', ha', h0', e⟩ := ker_step B hE h ha.1 ha.2
      exact ⟨b, a', ⟨ha', h0'⟩, e⟩) a ⟨ha, h0⟩

theorem eq_zero_of_componentXi_mul_eq_zero (B : Base p) {ϖ : OE E} (hE : IsSplittingCoefficientField B E ϖ) (τ : SgK B.𝒦 E) (x : IntegersTensorAinf E)
    (e : componentXiElement B τ * x = 0) : x = 0 := by
  obtain ⟨Eis, hEis, hass⟩ := PowerSeriesFiltrations.eis (hWB B) (base_x_isTiltUniformiser B)
  have h1 : componentXiElement B τ ∣ iT E Eis := ker_dvd B hE (σOf_lies τ) (iT_mem_breuilKisinCoeffSubmodule B hEis) (by
    rw [thetaEmbedding_ainfInclusion]
    obtain ⟨v, hv⟩ := hass
    have : θ p Eis = 0 := by
      have := congrArg (θ p) hv
      rw [map_mul, θ_xi] at this
      exact (mul_eq_zero.1 this).resolve_right (fun h0 => by
        have := congrArg (θ p) (v.mul_inv); rw [map_mul, h0, zero_mul, map_one] at this; exact zero_ne_one this)
    rw [this]; rfl)
  have h2 : iT E Eis ∣ iT E (xi p) := map_dvd _ hass.dvd
  exact eq_zero_of_dvd_nonZeroDivisor_of_mul_eq_zero (h1.trans h2) (coeffAinf_eq_zero_of_mul_eq_zero c0_xi_ne) x e

theorem ker_b (B : Base p) {ϖ : OE E} (hE : IsSplittingCoefficientField B E ϖ) {σ : Sg E} {τ : SgK B.𝒦 E} (h : Lies σ τ)
    {r : IntegersTensorAinf E} (hr : r ∈ BreuilKisinCoeffSubmodule B.𝒦 E B.x) (h0 : thS σ r = 0) :
    ∃ s ∈ BreuilKisinCoeffSubmodule B.𝒦 E B.x, r = componentXiElement B τ * s := by
  let P : IntegersTensorAinf E → Prop := fun a => a ∈ BreuilKisinCoeffSubmodule B.𝒦 E B.x ∧ thS σ a = 0
  have st : ∀ a : {a // P a}, ∃ b : IntegersTensorAinf E, ∃ a' : {a // P a}, b ∈ BreuilKisinCoeffSubmodule B.𝒦 E B.x ∧
      a.1 = componentXiElement B τ * b + algebraMap _ (IntegersTensorAinf E) ϖ * a'.1 := fun a => by
    obtain ⟨b, hb, a', ha', h0', e⟩ := ker_step B hE h a.2.1 a.2.2
    exact ⟨b, ⟨a', ha', h0'⟩, hb, e⟩
  choose bf af hbf hef using st
  let sq : ℕ → {a // P a} := fun k => af^[k] ⟨r, hr, h0⟩
  have hsq : ∀ N, r = componentXiElement B τ * ∑ k ∈ Finset.range N, algebraMap _ (IntegersTensorAinf E) ϖ ^ k * bf (sq k) +
      algebraMap _ (IntegersTensorAinf E) ϖ ^ N * (sq N).1 := by
    intro N
    induction N with
    | zero => simp [sq]
    | succ N ih =>
      have e1 : sq (N + 1) = af (sq N) := Function.iterate_succ_apply' _ _ _
      rw [ih, Finset.sum_range_succ, e1, hef (sq N)]
      ring
  obtain ⟨s, hs⟩ := ker_dvd B hE h hr h0
  have hpowS : ∀ k : ℕ, algebraMap _ (IntegersTensorAinf E) ϖ ^ k ∈ BreuilKisinCoeffSubmodule B.𝒦 E B.x := fun k => by
    rw [← map_pow]; exact breuilKisinCoeffSubmodule_aT B _
  refine ⟨s, breuilKisinCoeffSubmodule_closed (hWB B) (specialFibre_B B) hE.unif fun N => ⟨∑ k ∈ Finset.range N,
    algebraMap _ (IntegersTensorAinf E) ϖ ^ k * bf (sq k), Submodule.sum_mem _ fun k _ => breuilKisinCoeffSubmodule_mul₂ B (hpowS k) (hbf _), ?_⟩, hs⟩
  obtain ⟨t, ht⟩ := ker_dvd B hE h (sq N).2.1 (sq N).2.2
  refine ⟨t, ?_⟩
  have e := hsq N
  have hz : componentXiElement B τ * (s - ∑ k ∈ Finset.range N, algebraMap _ (IntegersTensorAinf E) ϖ ^ k * bf (sq k) -
      algebraMap _ (IntegersTensorAinf E) ϖ ^ N * t) = 0 := by
    linear_combination e - hs + algebraMap _ (IntegersTensorAinf E) ϖ ^ N * ht
  have := eq_zero_of_componentXi_mul_eq_zero B hE τ _ hz
  linear_combination this

end ArtinAllFieldsProofs.SpecialFibreStepConstruction
