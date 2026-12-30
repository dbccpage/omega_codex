import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.QuarticConverseTheorem.WeilMeasure

open Filter Topology Complex MeasureTheory
open GaussianFoundations QuaternionForms QuaternionForms.Ram
open scoped ENNReal

noncomputable section
namespace GeneralLinearForms.Converse
open Automorphic (IsChar)
namespace Prime
variable {p : Nat.Primes} {n : ℕ} {s : ℝ} {e g : LocalWeilGroupProdSphere p → ℂ}

abbrev gap (φ : LocalWeilGroupProdSphere p → ℂ) (x : LocalWeilGroupProdSphere p) : ℝ≥0∞ := .ofReal ((φ 1).re - (φ x).re)

theorem cpt (s : ℝ) : IsCompact (LocalRamificationGroup p s : Set (LocalWeilGroupProdSphere p)) := descends.compact s

theorem meas_gap (h : IsChar n g) : Measurable (gap g) :=
  (continuous_const.sub (continuous_re.comp h.continuous)).measurable.ennreal_ofReal

theorem gap_nonneg (h : IsChar n g) (x) : 0 ≤ (g 1).re - (g x).re := by
  rw [h.map_one, natCast_re]; exact sub_nonneg.2 ((re_le_norm _).trans (h.norm_le x))

theorem gap_mul {f : LocalWeilGroupProdSphere p → ℂ} {x} (h1 : f 1 = n) (h : f x = n) : gap (f * g) x = n * gap g x := by
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul n.cast_nonneg]
  simp [gap, h1, h, mul_sub]

theorem cnd_eq_log_mul_lintegral_gap (h : IsChar n g) : cnd g = .ofReal (Real.log (p : ℕ)) *
    (∫⁻ x, gap g x ∂m p 0 + ∫⁻ r in Set.Ioi 1, ∫⁻ x, gap g x ∂prob (LocalRamificationGroup p r)) := by
  rw [cnd, restrict_zero, lintegral_smul_measure, lintegral_add_measure, (descends (p := p)).lintegral_spread (meas_gap h), smul_eq_mul]

theorem lintegral_gap (h : IsChar n g) (s y) :
    ∫⁻ x, gap g (x * y) ∂prob (LocalRamificationGroup p s) = .ofReal (n - (∫ x, g (x * y) ∂prob (LocalRamificationGroup p s)).re) := by
  have i : Integrable (fun x => g (x * y)) (prob (LocalRamificationGroup p s)) := integrable_prob (cpt (p := p) s) (h.continuous.comp (continuous_mul_const y))
  have i' : Integrable (fun x => (g (x * y)).re) (prob (LocalRamificationGroup p s)) := i.re
  rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_const _).sub' i') (.of_forall fun x => gap_nonneg h _),
    integral_sub (integrable_const _) i', h.map_one]
  exact congrArg _ (congrArg₂ _ (by simp) (integral_re i))

theorem mean_gap (he : IsChar 1 e) (hg : IsChar n g) (h : Kills g (LocalRamificationGroup p s)) (h' : ¬Kills e (LocalRamificationGroup p s)) {μ : Measure (LocalWeilGroupProdSphere p)} [SFinite μ]
    (hμ : ∀ x ∈ LocalRamificationGroup p s, μ.map (x * ·) = μ) : ∫⁻ y, gap (e * g) y ∂μ = n * μ Set.univ := by
  simp only [Kills, not_forall, he.map_one, Nat.cast_one] at h'
  obtain ⟨a, ha, ea⟩ := h'
  have c := he.mul hg
  calc _ = ∫⁻ _, ∫⁻ y, gap (e * g) y ∂μ ∂prob (LocalRamificationGroup p s) := by rw [lintegral_const, measure_univ, mul_one]
    _ = ∫⁻ x, ∫⁻ y, gap (e * g) (x * y) ∂μ ∂prob (LocalRamificationGroup p s) := lintegral_congr_ae ((ae_prob (cpt (p := p) s)).mono fun x hx => by
        beta_reduce
        rw [← lintegral_map (meas_gap c) (measurable_const_mul x), hμ x hx])
    _ = ∫⁻ y, ∫⁻ x, gap (e * g) (x * y) ∂prob (LocalRamificationGroup p s) ∂μ := lintegral_lintegral_swap ((meas_gap c).comp measurable_mul).aemeasurable
    _ = _ := by
      rw [← lintegral_const]
      refine lintegral_congr fun y => ?_
      rw [lintegral_gap c, integral_eq_zero (map_mul_left_prob (cpt (p := p) s) ha) ea fun x => by
        rw [Pi.mul_apply, Pi.mul_apply, mul_assoc, he.map_mul, char_mul hg (h a ha), mul_assoc]]
      simp

theorem mean_one (he : IsChar 1 e) (h' : ¬Kills e (LocalRamificationGroup p s)) {μ : Measure (LocalWeilGroupProdSphere p)} [SFinite μ]
    (hμ : ∀ x ∈ LocalRamificationGroup p s, μ.map (x * ·) = μ) : ∫⁻ y, gap e y ∂μ = μ Set.univ := by
  simpa only [mul_one, Nat.cast_one, one_mul] using mean_gap he Automorphic.isChar_one (fun _ _ => rfl) h' hμ

theorem one_le (h : IsChar n g) (h' : ¬Kills g (LocalRamificationGroup p s)) : 1 ≤ ∫⁻ x, gap g x ∂prob (LocalRamificationGroup p s) := by
  have : CompactSpace (LocalRamificationGroup p s) := isCompact_iff_compactSpace.1 (cpt (p := p) s)
  have : IsProbabilityMeasure (Measure.haarMeasure ⊤ : Measure (LocalRamificationGroup p s)) := ⟨Measure.haarMeasure_self⟩
  obtain ⟨π, cπ, eπ⟩ := Automorphic.isChar_iff.1 (h.comp (LocalRamificationGroup p s).subtype continuous_subtype_val)
  obtain ⟨ρ, hρ, eρ⟩ := FiniteCoverTheory.Completion.exists_isUnitaryRep ⟨π, cπ⟩
  have t : ∀ x, LinearMap.trace ℂ _ (ρ x) = g x := fun x => (eρ x).symm.trans (eπ x)
  have i : ∫ x, g x ∂prob (LocalRamificationGroup p s) = Module.finrank ℂ ρ.invariants := by
    rw [prob, dite_eq_left (cpt (p := p) s), ← hρ.integral_trace (Measure.haarMeasure ⊤)]
    simp only [t]
    exact integral_map measurable_subtype_coe.aemeasurable h.continuous.aestronglyMeasurable
  have l : Module.finrank ℂ ρ.invariants < n := by
    simpa using Submodule.finrank_lt (s := ρ.invariants) fun k => h' fun x hx => by
      have : ρ ⟨x, hx⟩ = ρ 1 := LinearMap.ext fun v => by
        have : v ∈ ρ.invariants := k ▸ Submodule.mem_top
        rw [this, this]
      exact (t ⟨x, hx⟩).symm.trans (this ▸ t 1)
  have := lintegral_gap h s 1
  simp only [mul_one] at this
  rw [this, i, natCast_re, ENNReal.one_le_ofReal, le_sub_iff_add_le']
  exact_mod_cast l

end Prime
open GeneralLinearForms.Converse.Prime

theorem conductorRulesAllPrimes_holds : ConductorRulesAllPrimes := fun p => by
  have anti := (descends (p := p)).anti
  refine ⟨fun h h' => ?_, fun {f} g k h => ?_, fun {n s e g} he hg h h' => ?_, fun {n g s} h l => by_contra fun k => l.not_ge ?_, fun s => ?_⟩
  · rw [cnd, cnd, cnd, ← lintegral_add_left (meas_gap h)]
    refine lintegral_congr fun x => ?_
    rw [← ENNReal.ofReal_add (gap_nonneg h x) (gap_nonneg h' x)]
    simp only [Pi.add_apply, add_re, add_sub_add_comm]
  · rw [cnd, cnd, ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top k)]
    exact setLIntegral_congr_fun (meas_S 0) fun x hx => gap_mul (h 1 one_mem_S) (h x hx)
  · rw [cnd_eq_log_mul_lintegral_gap (he.mul hg), cnd_eq_log_mul_lintegral_gap he, mul_left_comm, mean_gap he hg h h' fun x hx => map_m hx 0, mean_one he h' fun x hx => map_m hx 0,
      mul_add (n : ℝ≥0∞), ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top n)]
    congr 2
    refine lintegral_congr fun r => ?_
    rcases le_total r s with o | o
    · rw [mean_gap he hg h h' fun x hx => map_mul_left_prob (cpt (p := p) r) (anti o hx), mean_one he h' fun x hx => map_mul_left_prob (cpt (p := p) r) (anti o hx)]
    · rw [← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top n), mul_comm e]
      exact lintegral_congr_ae ((ae_prob (cpt (p := p) r)).mono fun x hx => gap_mul hg.map_one ((h x (anti o hx)).trans hg.map_one))
  · rw [cnd_eq_log_mul_lintegral_gap h, mul_comm, ENNReal.ofReal_mul log_pos.le, ← Real.volume_Ioc, ← setLIntegral_one]
    refine mul_le_mul_right (le_add_left (le_trans ?_ (lintegral_mono_set (Set.Ioc_subset_Ioi_self : Set.Ioc 1 s ⊆ _)))) _
    exact setLIntegral_mono' measurableSet_Ioc fun r hr => one_le h fun t => k fun x hx => t x (anti hr.2 hx)
  · refine ⟨Real.log (p : ℕ) * ((m p 0 Set.univ).toReal + (2 * volume (Set.Ioc 1 s)).toReal), fun e h k => ?_⟩
    have o : e 1 = 1 := by simpa using h.map_one
    rw [cnd_eq_log_mul_lintegral_gap h, ENNReal.toReal_mul, ENNReal.toReal_ofReal log_pos.le]
    refine mul_le_mul_of_nonneg_left (ENNReal.toReal_add_le.trans (add_le_add ?_ (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top measure_Ioc_lt_top.ne) ?_))) log_pos.le
    · by_cases t : Kills e (LocalRamificationGroup p 1)
      · rw [m, setLIntegral_congr_fun (meas_S 0) (g := fun _ => 0) fun x hx => by simp [gap, o, eq_one h t x hx], lintegral_zero]
        exact ENNReal.toReal_nonneg
      · rw [mean_one h t fun x hx => map_m hx 0]
    · rw [← lintegral_indicator_const measurableSet_Ioc]
      refine le_trans (setLIntegral_mono' measurableSet_Ioi fun r hr => ?_) (setLIntegral_le_lintegral (Set.Ioi 1) _)
      rcases le_total r s with t | t
      · rw [Set.indicator_of_mem (show r ∈ Set.Ioc 1 s from ⟨hr, t⟩)]
        refine (lintegral_mono (g := fun _ => 2) fun x => ?_).trans (by simp)
        have := (abs_le.1 ((abs_re_le_norm (e x)).trans (h.norm_eq x).le)).1
        exact ENNReal.ofReal_le_ofNat.2 (by rw [o, one_re]; linarith)
      · rw [lintegral_congr_ae (g := fun _ => 0) ((ae_prob (cpt (p := p) r)).mono fun x hx => by simp [gap, k x (anti t hx)]), lintegral_zero]
        exact zero_le

end GeneralLinearForms.Converse
