import Gln.AbcConjecture.NumberFields.Torelli.Jacobian.Statements
import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries
import Gln.AbcConjecture.NumberFields.Torelli.Jacobian.SegmentWeakSolution.LogQuotient
import Gln.AbcConjecture.NumberFields.Torelli.Jacobian.SegmentWeakSolution.LogQuotientPairing

namespace AbcNumberFields.Torelli

open Complex MeasureTheory Set Filter Metric
open scoped InnerProductSpace Topology ComplexConjugate Real ContDiff
open Abel.LogQuotient Abel.LogQuotientPairing

theorem Abel.thomStep_proof [UptoEnergy] : LocalPrim → ThomStep := by
  intro hprim S ψ c r hψ z hz w hw
  classical
  by_cases hzw : z = w
  · subst hzw
    refine ⟨fun _ => 1, fun _ => 0, ⟨fun P => Surf.SmoothAt.zero, fun P => ⟨fun _ => 1, one_ne_zero, ?_, ?_⟩⟩,
      fun a b _ => ?_⟩
    · filter_upwards with ζ
      refine ⟨contDiffAt_const, ?_⟩
      simp [Surf.rd, Surf.pull, dzBar_const]
    · filter_upwards with ζ _
      simp
    · have hdel : S.del 0 (fun _ => (1 : ℂ)) = fun _ => 0 := by
        funext P
        simp [Surf.del, Surf.chartCoeff_type_zero_zero, wirtingerDz_const]
      simp [hdel, Surf.seg, Surf.int_zero]
  obtain ⟨x, hx⟩ := hψ.exists_coord
  have hzc : ‖z - c‖ < r := by simpa [dist_eq_norm] using hz
  have hwc : ‖w - c‖ < r := by simpa [dist_eq_norm] using hw
  set s := max ‖z - c‖ ‖w - c‖ with hs_def
  have hzs : ‖z - c‖ ≤ s := le_max_left _ _
  have hws : ‖w - c‖ ≤ s := le_max_right _ _
  have hsr : s < r := max_lt hzc hwc
  have hs0 : 0 ≤ s := (norm_nonneg _).trans hzs
  have hs1 : s < s + (r - s) / 3 := by linarith
  have h12 : s + (r - s) / 3 < s + 2 * (r - s) / 3 := by linarith
  have h2r : s + 2 * (r - s) / 3 < r := by linarith
  obtain ⟨χ, hχ, h1, h0⟩ : ∃ χ : ℂ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ ζ ∈ ball c (s + (r - s) / 3), χ ζ = 1) ∧
      ∀ ζ, s + 2 * (r - s) / 3 ≤ ‖ζ - c‖ → χ ζ = 0 := by
    let bump : ContDiffBump c := ⟨s + (r - s) / 3, s + 2 * (r - s) / 3, by linarith, h12⟩
    exact ⟨bump, bump.contDiff, fun ζ hζ => bump.one_of_mem_closedBall (ball_subset_closedBall hζ),
      fun ζ hζ => bump.zero_of_le_dist (by rwa [dist_eq_norm])⟩
  set ρ₁ := s + (r - s) / 3
  set ρ₂ := s + 2 * (r - s) / 3
  obtain ⟨Q, hQ⟩ : ∃ Q : ℂ → ℂ, ∀ ζ, Q ζ = exp ((χ ζ : ℂ) * log ((ζ - w) / (ζ - z))) := ⟨_, fun _ => rfl⟩
  obtain ⟨Fm, hFm⟩ : ∃ Fm : ℂ → ℂ, ∀ ζ, Fm ζ = dzBar (fun v => (χ v : ℂ)) ζ * log ((ζ - w) / (ζ - z)) :=
    ⟨_, fun _ => rfl⟩
  have hQf : (fun v => exp ((χ v : ℂ) * log ((v - w) / (v - z)))) = Q := funext fun v => (hQ v).symm
  set U := ball c r with hU
  let f : S.C → ℂ := fun R => if R ∈ ψ '' U then Q (x R) else 1
  let β : S.C → ℂ := fun R => if R ∈ ψ '' U then Fm (x R) * (conj (S.jac ψ (x R)))⁻¹ else 0
  have hxψ : ∀ u ∈ U, x (ψ u) = u := fun u hu => (hx u hu).1
  have hfψ : ∀ u ∈ U, f (ψ u) = Q u := fun u hu => by
    simp only [f, mem_image_of_mem ψ hu, ↓reduceIte, hxψ u hu]
  have hβψ : ∀ u ∈ U, β (ψ u) = Fm u * (conj (S.jac ψ u))⁻¹ := fun u hu => by
    simp only [β, mem_image_of_mem ψ hu, ↓reduceIte, hxψ u hu]
  have hpullβ : ∀ u ∈ U, S.pull 0 1 β ψ u = Fm u := fun u hu => by
    have hJ : conj (S.jac ψ u) ≠ 0 := by simpa using hψ.jac_ne hu
    simp only [Surf.pull, hβψ u hu, zpow_zero, zpow_one, mul_one]
    field_simp
  set K := ψ '' closedBall c ρ₂ with hK_def
  have hKU : K ⊆ ψ '' U := image_mono (closedBall_subset_ball h2r)
  have hK : IsClosed K :=
    ((isCompact_closedBall c ρ₂).image_of_continuousOn (hψ.cont.mono (closedBall_subset_ball h2r))).isClosed
  have hout : ∀ R ∉ K, f R = 1 ∧ β R = 0 := by
    intro R hR
    by_cases hRi : R ∈ ψ '' U
    · obtain ⟨u, hu, rfl⟩ := hRi
      have hu2 : ρ₂ < ‖u - c‖ := by
        by_contra h
        exact hR ⟨u, mem_closedBall.2 (by rw [dist_eq_norm]; exact not_lt.1 h), rfl⟩
      have hdzb : dzBar (fun v => (χ v : ℂ)) u = 0 := by
        have : (fun v => (χ v : ℂ)) =ᶠ[𝓝 u] fun _ => 0 := by
          filter_upwards [(isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).mem_nhds hu2]
            with v hv
          simp [h0 v hv.le]
        rw [dzBar_congr this, dzBar_const]
      rw [hfψ u hu, hβψ u hu, hQ, hFm, h0 u hu2.le, hdzb]
      simp
    · simp only [f, β, hRi, ↓reduceIte, and_self]
  have hD0 : ∀ P ∉ ψ '' U, (Finsupp.single (ψ w) 1 - Finsupp.single (ψ z) 1 : S.C →₀ ℤ) P = 0 := by
    intro P hP
    have h1' : ψ w ≠ P := fun h => hP ⟨w, hw, h⟩
    have h2' : ψ z ≠ P := fun h => hP ⟨z, hz, h⟩
    simp [h1', h2']
  refine ⟨f, β, ⟨fun P => ?_, fun P => ?_⟩, fun a b hab => ?_⟩
  ·
    by_cases hP : P ∈ ψ '' U
    · obtain ⟨ζ₀, hζ₀, rfl⟩ := hP
      rw [hψ.smoothAt_iff hζ₀]
      filter_upwards [isOpen_ball.mem_nhds hζ₀] with u hu
      have : S.pull 0 1 β ψ =ᶠ[𝓝 u] Fm := by
        filter_upwards [isOpen_ball.mem_nhds hu] with v hv
        exact hpullβ v hv
      have hc := contDiffAt_dzBar_mul_log hχ h1 hzs hws hs1 u
      rw [show (fun ζ => dzBar (fun v => (χ v : ℂ)) ζ * log ((ζ - w) / (ζ - z))) = Fm from
        funext fun v => (hFm v).symm] at hc
      exact hc.congr_of_eventuallyEq this
    · have hPK : P ∉ K := fun h => hP (hKU h)
      have : β =ᶠ[𝓝 P] fun _ => 0 := by
        filter_upwards [hK.isOpen_compl.mem_nhds hPK] with R hR
        exact (hout R hR).2
      exact Surf.SmoothAt.zero.congr this.symm
  ·
    by_cases hP : P ∈ ψ '' U
    · obtain ⟨ζ₀, hζ₀, rfl⟩ := hP
      obtain ⟨τ, hτa, hτ0, hτd, hτe⟩ :=
        (S.param_loc (ψ ζ₀)).trans (S.pt_mem _) hψ hζ₀ (S.loc_pt (ψ ζ₀)).symm
      obtain ⟨u₀, hu₀, hu₀e, hu₀f⟩ := exists_unit_exp_mul_log hχ h1 hzs hws hs1 hzw ζ₀
      set p₀ := S.pt (ψ ζ₀)
      set d := (Finsupp.single w 1 - Finsupp.single z 1 : ℂ →₀ ℤ) ζ₀ with hd
      have hD : (Finsupp.single (ψ w) 1 - Finsupp.single (ψ z) 1 : S.C →₀ ℤ) (ψ ζ₀) = d := by
        simp [hd, Finsupp.single_apply, hψ.inj.eq_iff hw hζ₀, hψ.inj.eq_iff hz hζ₀]
      have hg : AnalyticAt ℂ (dslope τ p₀) p₀ := by
        obtain ⟨p, hp⟩ := hτa
        exact hp.has_fpower_series_dslope_fslope.analyticAt
      have hg0 : dslope τ p₀ p₀ ≠ 0 := by rwa [dslope_same]
      have hτg : ∀ ζ, τ ζ - ζ₀ = (ζ - p₀) * dslope τ p₀ ζ := fun ζ => by
        rw [← hτ0, ← smul_eq_mul, sub_smul_dslope]
      have hτc : Tendsto τ (𝓝 p₀) (𝓝 ζ₀) := hτ0 ▸ hτa.continuousAt.tendsto
      have hu₀c : ∀ᶠ v in 𝓝 ζ₀, u₀ v ≠ 0 :=
        hu₀e.self_of_nhds.1.continuousAt.eventually_ne hu₀
      refine ⟨fun ζ => u₀ (τ ζ) * dslope τ p₀ ζ ^ d, ?_, ?_, ?_⟩
      · simpa [hτ0] using mul_ne_zero hu₀ (zpow_ne_zero d hg0)
      · filter_upwards [hτc.eventually hu₀e, hτc.eventually (isOpen_ball.mem_nhds hζ₀),
          hτa.eventually_analyticAt, hg.eventually_analyticAt, hg.continuousAt.eventually_ne hg0,
          hτc.eventually hu₀c, hτe.eventually_nhds] with ζ h1' h2' h3' h4' h5' h6' h7'
        have hgd : AnalyticAt ℂ (fun ζ => dslope τ p₀ ζ ^ d) ζ := h4'.zpow h5'
        have hu0τ : ContDiffAt ℝ ∞ (fun ζ => u₀ (τ ζ)) ζ :=
          h1'.1.comp ζ (h3'.contDiffAt.restrict_scalars ℝ)
        refine ⟨hu0τ.mul (hgd.contDiffAt.restrict_scalars ℝ), ?_⟩
        have hrd : S.rd 0 1 β (ψ ζ₀) ζ = Fm (τ ζ) * conj (deriv τ ζ) := by
          rw [Surf.rd, (S.pull_congr h7').self_of_nhds, hψ.pull_comp h3'.differentiableAt h2',
            hpullβ _ h2']
          simp
        rw [hrd, dzBar_mul (f := fun ζ => u₀ (τ ζ)) (g := fun ζ => dslope τ p₀ ζ ^ d)
          (hu0τ.differentiableAt (by simp)) (hgd.differentiableAt.restrictScalars ℝ),
          dzBar_comp_holomorphic (h1'.1.differentiableAt (by simp)) h3'.differentiableAt,
          dzBar_eq_zero_of_holomorphic hgd.differentiableAt, hFm, h1'.2]
        have h5'' : dslope τ p₀ ζ ^ d ≠ 0 := zpow_ne_zero d h5'
        field_simp
        ring
      · filter_upwards [hτe, hτc.eventually (isOpen_ball.mem_nhds hζ₀),
          hg.continuousAt.eventually_ne hg0, hτc.eventually hu₀f] with ζ he h2' h5' hf'
        intro hcase
        rw [hD] at hcase ⊢
        have hne : τ ζ ≠ ζ₀ ∨ d = 0 := by
          rcases hcase with h | h
          · left
            rw [← sub_ne_zero, hτg]
            exact mul_ne_zero (sub_ne_zero.2 h) h5'
          · exact Or.inr h
        rw [he, Function.comp_apply, hfψ _ h2', hQ, hf' hne, hτg, mul_zpow]
        ring
    · have hPK : P ∉ K := fun h => hP (hKU h)
      have hev : ∀ᶠ ζ in 𝓝 (S.pt P), S.loc P ζ ∈ Kᶜ :=
        (S.map_loc_nhds P).le (hK.isOpen_compl.mem_nhds hPK)
      refine ⟨fun _ => 1, one_ne_zero, ?_, ?_⟩
      · filter_upwards [hev] with ζ h
        refine ⟨contDiffAt_const, ?_⟩
        simp [Surf.rd, Surf.pull, (hout _ h).2, dzBar_const]
      · filter_upwards [hev] with ζ h _
        rw [(hout _ h).1, hD0 P hP]
        simp
  ·
    obtain ⟨F, hF, hFd⟩ := hprim S a b ψ c r hab hψ
    have hseg := (hFd z hz).2.2 w hw
    have hdelf : ∀ P ∉ ψ '' U, S.del 0 f P = 0 := by
      intro P hP
      have hPK : P ∉ K := fun h => hP (hKU h)
      have : f =ᶠ[𝓝 P] fun _ => 1 := by
        filter_upwards [hK.isOpen_compl.mem_nhds hPK] with R hR
        exact (hout R hR).1
      rw [S.del_congr this]
      simp [Surf.del, Surf.chartCoeff_type_zero_zero, wirtingerDz_const]
    have hI1 : (S.int fun R => β R * a R) =
        ∫ ζ in ball c r, dzBar (fun v => (χ v : ℂ)) ζ * log ((ζ - w) / (ζ - z)) * dz F ζ := by
      rw [hψ.int_eq (fun P hP => by simp only [β, hP, ↓reduceIte, zero_mul])]
      refine setIntegral_congr_fun isOpen_ball.measurableSet fun ζ hζ => ?_
      have hJ : conj (S.jac ψ ζ) ≠ 0 := by simpa using hψ.jac_ne hζ
      rw [(hFd ζ hζ).1, ← hFm]
      simp only [Surf.pull, hβψ ζ hζ, zpow_zero, zpow_one, mul_one]
      field_simp
    have hI2 : (S.int fun R => S.del 0 f R / f R * b R) =
        ∫ ζ in ball c r, dz (fun v => exp ((χ v : ℂ) * log ((v - w) / (v - z)))) ζ /
          exp ((χ ζ : ℂ) * log ((ζ - w) / (ζ - z))) * dzBar F ζ := by
      rw [hψ.int_eq (fun P hP => by simp [hdelf P hP])]
      refine setIntegral_congr_fun isOpen_ball.measurableSet fun ζ hζ => ?_
      have hpd := hψ.pull_del (a := f) (q := 0) hζ
      have hloc : S.pull 0 0 f ψ =ᶠ[𝓝 ζ] Q := by
        filter_upwards [isOpen_ball.mem_nhds hζ] with v hv
        rw [Surf.pull_zero]
        exact hfψ v hv
      rw [wirtingerDz_congr hloc] at hpd
      rw [(hFd ζ hζ).2.1, hQf, ← hQ, ← hpd]
      simp only [Surf.pull, hfψ ζ hζ, zpow_zero, zpow_one, mul_one]
      ring
    rw [hI1, hI2, integral_dzBar_mul_log_sub hχ h1 h0 hzs hws hs1 h2r hzw hF, hseg]

end AbcNumberFields.Torelli
