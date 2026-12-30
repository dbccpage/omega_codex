import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.CauchyIntegral
import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.Uniformization.Statement
import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.Uniformization.LatticeDefs
import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.Uniformization.Lattice
import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.PlaneCubicComplement.WeierstrassUniformisation

noncomputable section
open Filter Topology PeriodPair

namespace PadicSections.GrothendieckTeichmullerTheory.R

theorem continuous_zz_I : Continuous (zz Complex.I) := by
  unfold zz; fun_prop

theorem norm_zz_I_le (h : V) : ‖zz Complex.I h‖ ≤ 2 * ‖h‖ := by
  have h0 := norm_le_pi_norm h 0
  have h1 := norm_le_pi_norm h 1
  unfold zz
  calc ‖Complex.I * (h 0 : ℂ) + (h 1 : ℂ)‖ ≤ ‖Complex.I * (h 0 : ℂ)‖ + ‖(h 1 : ℂ)‖ := norm_add_le _ _
    _ = ‖h 0‖ + ‖h 1‖ := by simp [Complex.norm_real]
    _ ≤ 2 * ‖h‖ := by linarith

theorem zz_I_ne_zero (h : V) (hh : h ≠ 0) : zz Complex.I h ≠ 0 := by
  intro e
  apply hh
  have hre := congrArg Complex.re e
  have him := congrArg Complex.im e
  simp [zz] at hre him
  funext k; fin_cases k
  · simpa using him
  · simpa using hre

theorem loc_of_eventually_eq_add_pow_mul (F : V → ℂ) (v : V) (c : ℂ) (n : ℤ) (g u : ℂ → ℂ)
    (hF : ∀ h, F (v + h) = g (zz Complex.I h))
    (hu : ∀ᶠ ε in 𝓝 (0 : ℂ), ContinuousAt u ε ∧ u ε ≠ 0 ∧ (ε ≠ 0 → g ε = c + ε ^ n * u ε)) :
    Loc F v c n := by
  obtain ⟨ρ, hρ, hP⟩ := Metric.eventually_nhds_iff_ball.1 hu
  have hb : ∀ h ∈ Metric.ball (0 : V) (ρ / 2), zz Complex.I h ∈ Metric.ball (0 : ℂ) ρ := by
    intro h hh
    rw [Metric.mem_ball, dist_zero_right] at hh ⊢
    linarith [norm_zz_I_le h]
  refine ⟨u ∘ zz Complex.I, ρ / 2, by linarith, ?_, ?_, ?_⟩
  · intro h hh
    exact ((hP _ (hb h hh)).1.comp continuous_zz_I.continuousAt).continuousWithinAt
  · intro h hh
    exact (hP _ (hb h hh)).2.1
  · intro h hh h0
    rw [hF]
    exact (hP _ (hb h hh)).2.2 (zz_I_ne_zero h h0)

theorem eventually_eq_add_mul_dslope (g : ℂ → ℂ) (hg : ∀ᶠ ε in 𝓝 (0 : ℂ), DifferentiableAt ℂ g ε)
    (h0 : deriv g 0 ≠ 0) :
    ∀ᶠ ε in 𝓝 (0 : ℂ), ContinuousAt (dslope g 0) ε ∧ dslope g 0 ε ≠ 0 ∧
      (ε ≠ 0 → g ε = g 0 + ε ^ (1 : ℤ) * dslope g 0 ε) := by
  have hc0 : ContinuousAt (dslope g 0) 0 := continuousAt_dslope_same.2 hg.self_of_nhds
  have hne : ∀ᶠ ε in 𝓝 (0 : ℂ), dslope g 0 ε ≠ 0 :=
    hc0.eventually_ne (by rwa [dslope_same])
  filter_upwards [hg, hne] with ε hε hn
  refine ⟨?_, hn, fun _ => ?_⟩
  · by_cases e : ε = 0
    · subst e; exact hc0
    · exact (continuousAt_dslope_of_ne e).2 hε.continuousAt
  · have := sub_smul_dslope g 0 ε
    rw [sub_zero, smul_eq_mul] at this
    rw [zpow_one, this]; ring

theorem eventually_eq_add_sq_mul_dslope_dslope (g k : ℂ → ℂ) (d : ℂ) (s : Set ℂ) (hs : IsOpen s) (h0s : (0 : ℂ) ∈ s)
    (hg : DifferentiableOn ℂ g s) (hk : ∀ ε ∈ s, HasDerivAt g (k ε) ε) (hk0 : k 0 = 0)
    (hd : HasDerivAt k d 0) (hd0 : d ≠ 0) :
    ∀ᶠ ε in 𝓝 (0 : ℂ), ContinuousAt (dslope (dslope g 0) 0) ε ∧ dslope (dslope g 0) 0 ε ≠ 0 ∧
      (ε ≠ 0 → g ε = g 0 + ε ^ (2 : ℤ) * dslope (dslope g 0) 0 ε) := by
  have hsn : s ∈ 𝓝 (0 : ℂ) := hs.mem_nhds h0s
  set h1 := dslope g 0 with hh1
  have hd1 : DifferentiableOn ℂ h1 s := (Complex.differentiableOn_dslope hsn).2 hg
  have hd2 : DifferentiableOn ℂ (dslope h1 0) s := (Complex.differentiableOn_dslope hsn).2 hd1
  have hdd : DifferentiableOn ℂ (deriv h1) s := hd1.deriv hs
  have hgeq : ∀ ε, g ε = g 0 + ε * h1 ε := by
    intro ε
    have := sub_smul_dslope g 0 ε
    rw [sub_zero, smul_eq_mul] at this
    rw [hh1, this]; ring
  have hgd : ∀ ε ∈ s, HasDerivAt g (h1 ε + ε * deriv h1 ε) ε := by
    intro ε hε
    have e1 : HasDerivAt h1 (deriv h1 ε) ε := (hd1.differentiableAt (hs.mem_nhds hε)).hasDerivAt
    have e2 : HasDerivAt (fun x => g 0 + x * h1 x) (1 * h1 ε + ε * deriv h1 ε) ε :=
      ((hasDerivAt_id ε).mul e1).const_add (g 0)
    rw [one_mul] at e2
    exact e2.congr_of_eventuallyEq (Eventually.of_forall hgeq)
  have hkeq : ∀ ε ∈ s, k ε = h1 ε + ε * deriv h1 ε := fun ε hε => (hk ε hε).unique (hgd ε hε)
  have h10 : h1 0 = 0 := by
    have := hkeq 0 h0s
    rw [hk0, zero_mul, add_zero] at this
    exact this.symm
  have e3 : HasDerivAt (fun x => h1 x + x * deriv h1 x)
      (deriv h1 0 + (1 * deriv h1 0 + 0 * deriv (deriv h1) 0)) 0 := by
    have a1 : HasDerivAt h1 (deriv h1 0) 0 := (hd1.differentiableAt hsn).hasDerivAt
    have a2 : HasDerivAt (deriv h1) (deriv (deriv h1) 0) 0 := (hdd.differentiableAt hsn).hasDerivAt
    exact a1.add ((hasDerivAt_id (0 : ℂ)).mul a2)
  have e4 : d = 2 * deriv h1 0 := by
    have := hd.unique (e3.congr_of_eventuallyEq (eventually_of_mem hsn hkeq))
    rw [this]; ring
  have hu0 : dslope h1 0 0 ≠ 0 := by
    rw [dslope_same]
    intro e; apply hd0; rw [e4, e, mul_zero]
  have hc0 : ContinuousAt (dslope h1 0) 0 := (hd2.differentiableAt hsn).continuousAt
  filter_upwards [hsn, hc0.eventually_ne hu0] with ε hε hn
  refine ⟨(hd2.differentiableAt (hs.mem_nhds hε)).continuousAt, hn, fun _ => ?_⟩
  have := sub_smul_dslope h1 0 ε
  rw [sub_zero, smul_eq_mul, h10, sub_zero] at this
  rw [hgeq ε, ← this]
  simp only [zpow_two]
  ring

theorem twelve_mul_sq_sub_ne_zero_of_distinct_roots (e1 e2 e3 g2 g3 : ℂ) (n12 : e1 ≠ e2) (n13 : e1 ≠ e3) (n23 : e2 ≠ e3)
    (r1 : 4 * e1 ^ 3 - g2 * e1 - g3 = 0) (r2 : 4 * e2 ^ 3 - g2 * e2 - g3 = 0)
    (r3 : 4 * e3 ^ 3 - g2 * e3 - g3 = 0) : 12 * e1 ^ 2 - g2 ≠ 0 := by
  have h12 : 4 * (e1 ^ 2 + e1 * e2 + e2 ^ 2) - g2 = 0 := by
    have : (e1 - e2) * (4 * (e1 ^ 2 + e1 * e2 + e2 ^ 2) - g2) = 0 := by linear_combination r1 - r2
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 n12)
  have h13 : 4 * (e1 ^ 2 + e1 * e3 + e3 ^ 2) - g2 = 0 := by
    have : (e1 - e3) * (4 * (e1 ^ 2 + e1 * e3 + e3 ^ 2) - g2) = 0 := by linear_combination r1 - r3
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 n13)
  have hs : e1 + e2 + e3 = 0 := by
    have : (4 * (e2 - e3)) * (e1 + e2 + e3) = 0 := by linear_combination h12 - h13
    exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero (by norm_num) (sub_ne_zero.2 n23))
  have : 12 * e1 ^ 2 - g2 = 4 * (e1 - e2) * (e1 - e3) := by linear_combination h12 + 4 * (e1 - e2) * hs
  rw [this]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.2 n12)) (sub_ne_zero.2 n13)


theorem int_add_mul_I_mem_lattice_iff (a b : ℤ) : ((a : ℂ) + b * Complex.I) ∈ (DoubledPeriodPair UpperHalfPlane.I).lattice ↔ Even a ∧ Even b := by
  rw [mem_Lt_iff, UpperHalfPlane.coe_I]
  constructor
  · rintro ⟨m, n, h⟩
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp at hre him
    refine ⟨⟨n, ?_⟩, ⟨m, ?_⟩⟩
    · have : (a : ℝ) = ((n + n : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    · have : (b : ℝ) = ((m + m : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    exact ⟨y, x, by subst hx hy; push_cast; ring⟩

theorem wp_I_add_eq_weierstrassP (v h : V) :
    wp UpperHalfPlane.I (v + h) = ℘[DoubledPeriodPair UpperHalfPlane.I] ((zz Complex.I v - 1) + zz Complex.I h) := by
  rw [wp_eq, zz_add, UpperHalfPlane.coe_I]; ring_nf

theorem zz_I_sub_one_notMem_lattice (v : V) (hv : ¬ Pole v) : zz Complex.I v - 1 ∉ (DoubledPeriodPair UpperHalfPlane.I).lattice := by
  have := zz_sub_one_mem_lattice_iff UpperHalfPlane.I v
  rw [UpperHalfPlane.coe_I] at this
  rwa [this]

theorem lat_one_of_pole₂ (v : V) (h : Pole v) : Lat 1 v := by
  intro k
  obtain ⟨m, hm⟩ := h k
  fin_cases k
  · exact ⟨2 * m, by simp at hm ⊢; linarith⟩
  · exact ⟨2 * m + 1, by simp at hm ⊢; linarith⟩

theorem loc_wp_I_of_pole (v : V) (hv : Pole v) : Loc (wp UpperHalfPlane.I) v 0 (-2) := by
  have hz : zz Complex.I v - 1 ∈ (DoubledPeriodPair UpperHalfPlane.I).lattice := by
    have := zz_sub_one_mem_lattice_iff UpperHalfPlane.I v
    rw [UpperHalfPlane.coe_I] at this
    exact this.2 hv
  refine loc_of_eventually_eq_add_pow_mul _ v 0 (-2) (fun ε => ℘[DoubledPeriodPair UpperHalfPlane.I] ε) (fun ε => 1 + ε ^ 2 * (DoubledPeriodPair UpperHalfPlane.I).weierstrassPExcept 0 ε) ?_ ?_
  · intro h
    rw [wp_I_add_eq_weierstrassP, add_comm]
    exact (DoubledPeriodPair UpperHalfPlane.I).weierstrassP_add_coe (zz Complex.I h) ⟨_, hz⟩
  · have ha := (DoubledPeriodPair UpperHalfPlane.I).analyticAt_weierstrassPExcept 0
    have hc : ∀ᶠ ε in 𝓝 (0 : ℂ), ContinuousAt (fun ε => 1 + ε ^ 2 * (DoubledPeriodPair UpperHalfPlane.I).weierstrassPExcept 0 ε) ε :=
      ha.eventually_analyticAt.mono fun ε h =>
        continuousAt_const.add ((continuousAt_id.pow 2).mul h.continuousAt)
    have hne : ∀ᶠ ε in 𝓝 (0 : ℂ), (1 + ε ^ 2 * (DoubledPeriodPair UpperHalfPlane.I).weierstrassPExcept 0 ε) ≠ 0 :=
      hc.self_of_nhds.eventually_ne (by simp)
    filter_upwards [hc, hne] with ε h1 h2
    refine ⟨h1, h2, fun h0 => ?_⟩
    have := (DoubledPeriodPair UpperHalfPlane.I).weierstrassPExcept_add ⟨0, zero_mem _⟩ ε
    simp only [sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero] at this
    rw [← this, zpow_neg, zpow_two]
    field_simp
    ring

theorem loc_wp_I_of_not_lat_one (v : V) (hv : ¬ Lat 1 v) : Loc (wp UpperHalfPlane.I) v (wp UpperHalfPlane.I v) 1 := by
  have hp : ¬ Pole v := fun h => hv (lat_one_of_pole₂ v h)
  set z0 := zz Complex.I v - 1 with hz0
  have hz := zz_I_sub_one_notMem_lattice v hp
  have hd : ℘'[DoubledPeriodPair UpperHalfPlane.I] z0 ≠ 0 := by
    intro h0
    have hz' : -z0 ∉ (DoubledPeriodPair UpperHalfPlane.I).lattice := fun h => hz (by simpa using neg_mem h)
    have hm := PadicSections.GrothendieckTeichmullerTheory.PlaneCubicComplement.wp_inj (DoubledPeriodPair UpperHalfPlane.I) hz hz' ((DoubledPeriodPair UpperHalfPlane.I).weierstrassP_neg z0).symm
      (by rw [(DoubledPeriodPair UpperHalfPlane.I).derivWeierstrassP_neg, h0, neg_zero])
    have h2 : zz (↑UpperHalfPlane.I) (v + v) ∈ (DoubledPeriodPair UpperHalfPlane.I).lattice := by
      have e : zz (↑UpperHalfPlane.I) (v + v) = -(-z0 - z0) + (DoubledPeriodPair UpperHalfPlane.I).ω₂ := by
        rw [zz_add, Lt_ω₂, UpperHalfPlane.coe_I, hz0]; ring
      rw [e]; exact add_mem (neg_mem hm) (DoubledPeriodPair UpperHalfPlane.I).ω₂_mem_lattice
    rw [zz_mem_lattice_iff] at h2
    apply hv; intro k
    obtain ⟨m, hm⟩ := h2 k
    exact ⟨m, by simp at hm ⊢; linarith⟩
  have hs : IsOpen {ε : ℂ | z0 + ε ∉ (DoubledPeriodPair UpperHalfPlane.I).lattice} :=
    (DoubledPeriodPair UpperHalfPlane.I).isClosed_lattice.isOpen_compl.preimage (by fun_prop)
  have h0s : (0 : ℂ) ∈ {ε : ℂ | z0 + ε ∉ (DoubledPeriodPair UpperHalfPlane.I).lattice} := by simpa using hz
  have hg : ∀ ε ∈ {ε : ℂ | z0 + ε ∉ (DoubledPeriodPair UpperHalfPlane.I).lattice},
      HasDerivAt (fun ε => ℘[DoubledPeriodPair UpperHalfPlane.I] (z0 + ε)) (℘'[DoubledPeriodPair UpperHalfPlane.I] (z0 + ε)) ε :=
    fun ε hε => (PadicSections.GrothendieckTeichmullerTheory.PlaneCubicComplement.WeierstrassUniformisation.hasDerivAt_wp (DoubledPeriodPair UpperHalfPlane.I) hε).comp_const_add z0 ε
  have key := eventually_eq_add_mul_dslope (fun ε => ℘[DoubledPeriodPair UpperHalfPlane.I] (z0 + ε))
    (eventually_of_mem (hs.mem_nhds h0s) fun ε hε => (hg ε hε).differentiableAt)
    (by rw [(hg 0 h0s).deriv]; simpa using hd)
  have e : wp UpperHalfPlane.I v = ℘[DoubledPeriodPair UpperHalfPlane.I] (z0 + 0) := by
    rw [add_zero, wp_eq, UpperHalfPlane.coe_I]
  rw [e]
  exact loc_of_eventually_eq_add_pow_mul _ v _ 1 (fun ε => ℘[DoubledPeriodPair UpperHalfPlane.I] (z0 + ε)) _ (fun h => wp_I_add_eq_weierstrassP v h) key

theorem derivWeierstrassP_I_eq_zero_of_two_mul_mem (p : ℂ) (h2 : 2 * p ∈ (DoubledPeriodPair UpperHalfPlane.I).lattice) : ℘'[DoubledPeriodPair UpperHalfPlane.I] p = 0 := by
  have e := (DoubledPeriodPair UpperHalfPlane.I).derivWeierstrassP_add_coe (-p) ⟨2 * p, h2⟩
  have e2 : -p + ((⟨2 * p, h2⟩ : (DoubledPeriodPair UpperHalfPlane.I).lattice) : ℂ) = p := by simp only; ring
  rw [e2] at e
  have hn := (DoubledPeriodPair UpperHalfPlane.I).derivWeierstrassP_neg p
  have : (2 : ℂ) * ℘'[DoubledPeriodPair UpperHalfPlane.I] p = 0 := by linear_combination e + hn
  exact (mul_eq_zero.1 this).resolve_left two_ne_zero

theorem weierstrassP_I_cubic_eq_zero (p : ℂ) (hp : p ∉ (DoubledPeriodPair UpperHalfPlane.I).lattice) (h2 : 2 * p ∈ (DoubledPeriodPair UpperHalfPlane.I).lattice) :
    4 * ℘[DoubledPeriodPair UpperHalfPlane.I] p ^ 3 - (DoubledPeriodPair UpperHalfPlane.I).g₂ * ℘[DoubledPeriodPair UpperHalfPlane.I] p - (DoubledPeriodPair UpperHalfPlane.I).g₃ = 0 := by
  have := (DoubledPeriodPair UpperHalfPlane.I).derivWeierstrassP_sq p hp
  rw [derivWeierstrassP_I_eq_zero_of_two_mul_mem p h2] at this
  linear_combination -this

theorem weierstrassP_I_ne_of_sub_notMem (p q : ℂ) (hp : p ∉ (DoubledPeriodPair UpperHalfPlane.I).lattice) (hq : q ∉ (DoubledPeriodPair UpperHalfPlane.I).lattice)
    (hp2 : 2 * p ∈ (DoubledPeriodPair UpperHalfPlane.I).lattice) (hq2 : 2 * q ∈ (DoubledPeriodPair UpperHalfPlane.I).lattice) (hpq : q - p ∉ (DoubledPeriodPair UpperHalfPlane.I).lattice) :
    ℘[DoubledPeriodPair UpperHalfPlane.I] p ≠ ℘[DoubledPeriodPair UpperHalfPlane.I] q := fun h =>
  hpq (PadicSections.GrothendieckTeichmullerTheory.PlaneCubicComplement.wp_inj (DoubledPeriodPair UpperHalfPlane.I) hp hq h (by rw [derivWeierstrassP_I_eq_zero_of_two_mul_mem p hp2, derivWeierstrassP_I_eq_zero_of_two_mul_mem q hq2]))

theorem mem_lattice_I_iff_even (a b : ℤ) (z : ℂ) (hz : z = (a : ℂ) + b * Complex.I) :
    z ∈ (DoubledPeriodPair UpperHalfPlane.I).lattice ↔ Even a ∧ Even b := by
  rw [hz]; exact int_add_mul_I_mem_lattice_iff a b

theorem twelve_mul_weierstrassP_I_sq_sub_ne_zero (p : ℂ) (hp : p = 1 ∨ p = Complex.I ∨ p = 1 + Complex.I) :
    12 * ℘[DoubledPeriodPair UpperHalfPlane.I] p ^ 2 - (DoubledPeriodPair UpperHalfPlane.I).g₂ ≠ 0 := by
  have m1 : (1 : ℂ) ∉ (DoubledPeriodPair UpperHalfPlane.I).lattice := by rw [mem_lattice_I_iff_even 1 0 _ (by simp)]; decide
  have m2 : Complex.I ∉ (DoubledPeriodPair UpperHalfPlane.I).lattice := by rw [mem_lattice_I_iff_even 0 1 _ (by simp)]; decide
  have m3 : 1 + Complex.I ∉ (DoubledPeriodPair UpperHalfPlane.I).lattice := by rw [mem_lattice_I_iff_even 1 1 _ (by simp)]; decide
  have d1 : 2 * (1 : ℂ) ∈ (DoubledPeriodPair UpperHalfPlane.I).lattice := by rw [mem_lattice_I_iff_even 2 0 _ (by simp)]; decide
  have d2 : 2 * Complex.I ∈ (DoubledPeriodPair UpperHalfPlane.I).lattice := by rw [mem_lattice_I_iff_even 0 2 _ (by simp)]; decide
  have d3 : 2 * (1 + Complex.I) ∈ (DoubledPeriodPair UpperHalfPlane.I).lattice := by rw [mem_lattice_I_iff_even 2 2 _ (by push_cast; ring)]; decide
  have x12 : Complex.I - 1 ∉ (DoubledPeriodPair UpperHalfPlane.I).lattice := by rw [mem_lattice_I_iff_even (-1) 1 _ (by push_cast; ring)]; decide
  have x13 : 1 + Complex.I - 1 ∉ (DoubledPeriodPair UpperHalfPlane.I).lattice := by rw [mem_lattice_I_iff_even 0 1 _ (by push_cast; ring)]; decide
  have x23 : 1 + Complex.I - Complex.I ∉ (DoubledPeriodPair UpperHalfPlane.I).lattice := by rw [mem_lattice_I_iff_even 1 0 _ (by push_cast; ring)]; decide
  have n12 := weierstrassP_I_ne_of_sub_notMem _ _ m1 m2 d1 d2 x12
  have n13 := weierstrassP_I_ne_of_sub_notMem _ _ m1 m3 d1 d3 x13
  have n23 := weierstrassP_I_ne_of_sub_notMem _ _ m2 m3 d2 d3 x23
  have r1 := weierstrassP_I_cubic_eq_zero _ m1 d1
  have r2 := weierstrassP_I_cubic_eq_zero _ m2 d2
  have r3 := weierstrassP_I_cubic_eq_zero _ m3 d3
  rcases hp with rfl | rfl | rfl
  · exact twelve_mul_sq_sub_ne_zero_of_distinct_roots _ _ _ _ _ n12 n13 n23 r1 r2 r3
  · exact twelve_mul_sq_sub_ne_zero_of_distinct_roots _ _ _ _ _ (Ne.symm n12) n23 n13 r2 r1 r3
  · exact twelve_mul_sq_sub_ne_zero_of_distinct_roots _ _ _ _ _ (Ne.symm n13) (Ne.symm n23) n12 r3 r1 r2

theorem loc_wp_I_of_lat_one_of_not_pole (v : V) (h1 : Lat 1 v) (hv : ¬ Pole v) :
    Loc (wp UpperHalfPlane.I) v (wp UpperHalfPlane.I v) 2 := by
  set z0 := zz Complex.I v - 1 with hz0
  have hz := zz_I_sub_one_notMem_lattice v hv
  obtain ⟨m, hm⟩ := h1 0
  obtain ⟨n, hn⟩ := h1 1
  have hzv : z0 = (n : ℂ) - 1 + (m : ℂ) * Complex.I := by
    rw [hz0]; simp [zz, hm, hn]; ring
  have hpz : ∃ p : ℂ, (p = 1 ∨ p = Complex.I ∨ p = 1 + Complex.I) ∧ z0 - p ∈ (DoubledPeriodPair UpperHalfPlane.I).lattice := by
    rcases Int.even_or_odd m with ⟨a, ha⟩ | ⟨a, ha⟩ <;> rcases Int.even_or_odd n with ⟨b, hb⟩ | ⟨b, hb⟩
    · refine ⟨1, Or.inl rfl, ?_⟩
      rw [mem_lattice_I_iff_even (n - 2) m _ (by rw [hzv]; push_cast; ring)]
      exact ⟨⟨b - 1, by omega⟩, ⟨a, ha⟩⟩
    · exfalso; apply hv; intro k
      fin_cases k
      · exact ⟨a, by simp [hm, ha]; ring⟩
      · exact ⟨b, by simp [hn, hb]⟩
    · refine ⟨1 + Complex.I, Or.inr (Or.inr rfl), ?_⟩
      rw [mem_lattice_I_iff_even (n - 2) (m - 1) _ (by rw [hzv]; push_cast; ring)]
      exact ⟨⟨b - 1, by omega⟩, ⟨a, by omega⟩⟩
    · refine ⟨Complex.I, Or.inr (Or.inl rfl), ?_⟩
      rw [mem_lattice_I_iff_even (n - 1) (m - 1) _ (by rw [hzv]; push_cast; ring)]
      exact ⟨⟨b, by omega⟩, ⟨a, by omega⟩⟩
  obtain ⟨p, hp, hzp⟩ := hpz
  have hval : ℘[DoubledPeriodPair UpperHalfPlane.I] z0 = ℘[DoubledPeriodPair UpperHalfPlane.I] p := by
    have e := (DoubledPeriodPair UpperHalfPlane.I).weierstrassP_add_coe p ⟨_, hzp⟩
    simp only [add_sub_cancel] at e
    exact e
  have h2z : 2 * z0 ∈ (DoubledPeriodPair UpperHalfPlane.I).lattice := by
    rw [mem_lattice_I_iff_even (2 * (n - 1)) (2 * m) _ (by rw [hzv]; push_cast; ring)]
    exact ⟨⟨n - 1, by ring⟩, ⟨m, by ring⟩⟩
  have hs : IsOpen {ε : ℂ | z0 + ε ∉ (DoubledPeriodPair UpperHalfPlane.I).lattice} :=
    (DoubledPeriodPair UpperHalfPlane.I).isClosed_lattice.isOpen_compl.preimage (by fun_prop)
  have h0s : (0 : ℂ) ∈ {ε : ℂ | z0 + ε ∉ (DoubledPeriodPair UpperHalfPlane.I).lattice} := by simpa using hz
  have hg : ∀ ε ∈ {ε : ℂ | z0 + ε ∉ (DoubledPeriodPair UpperHalfPlane.I).lattice},
      HasDerivAt (fun ε => ℘[DoubledPeriodPair UpperHalfPlane.I] (z0 + ε)) (℘'[DoubledPeriodPair UpperHalfPlane.I] (z0 + ε)) ε :=
    fun ε hε => (PadicSections.GrothendieckTeichmullerTheory.PlaneCubicComplement.WeierstrassUniformisation.hasDerivAt_wp (DoubledPeriodPair UpperHalfPlane.I) hε).comp_const_add z0 ε
  have hd' : HasDerivAt ℘'[DoubledPeriodPair UpperHalfPlane.I] (deriv ℘'[DoubledPeriodPair UpperHalfPlane.I] z0) z0 :=
    ((DoubledPeriodPair UpperHalfPlane.I).analyticOnNhd_derivWeierstrassP z0 hz).differentiableAt.hasDerivAt
  have hd : HasDerivAt (fun ε => ℘'[DoubledPeriodPair UpperHalfPlane.I] (z0 + ε)) (deriv ℘'[DoubledPeriodPair UpperHalfPlane.I] z0) 0 :=
    HasDerivAt.comp_const_add z0 0 (by rw [add_zero]; exact hd')
  have hd0 : deriv ℘'[DoubledPeriodPair UpperHalfPlane.I] z0 ≠ 0 := by
    rw [PadicSections.GrothendieckTeichmullerTheory.PlaneCubicComplement.deriv_wp' (DoubledPeriodPair UpperHalfPlane.I) hz, hval]
    intro h
    exact twelve_mul_weierstrassP_I_sq_sub_ne_zero p hp (by linear_combination 2 * h)
  have key := eventually_eq_add_sq_mul_dslope_dslope (fun ε => ℘[DoubledPeriodPair UpperHalfPlane.I] (z0 + ε)) (fun ε => ℘'[DoubledPeriodPair UpperHalfPlane.I] (z0 + ε)) _ _ hs h0s
    (fun ε hε => (hg ε hε).differentiableAt.differentiableWithinAt) hg
    (by simp only [add_zero]; exact derivWeierstrassP_I_eq_zero_of_two_mul_mem z0 h2z) hd hd0
  have e : wp UpperHalfPlane.I v = ℘[DoubledPeriodPair UpperHalfPlane.I] (z0 + 0) := by
    rw [add_zero, wp_eq, UpperHalfPlane.coe_I]
  rw [e]
  exact loc_of_eventually_eq_add_pow_mul _ v _ 2 (fun ε => ℘[DoubledPeriodPair UpperHalfPlane.I] (z0 + ε)) _ (fun h => wp_I_add_eq_weierstrassP v h) key

end PadicSections.GrothendieckTeichmullerTheory.R
