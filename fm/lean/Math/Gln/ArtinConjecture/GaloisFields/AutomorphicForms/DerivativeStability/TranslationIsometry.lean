import Gln.ArtinConjecture.GaloisFields.Statements.SpectralTheory.SpectralComparison
import Gln.ArtinConjecture.GaloisFields.Parts.Part01Key06
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.EigenfunctionModule.FiniteArchimedeanFactors
import Gln.ArtinConjecture.GaloisFields.Adeles.Unimodularity.Main
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
open NumberField MeasureTheory Filter Topology Set
open scoped Classical ENNReal
noncomputable section


namespace ArtinGaloisProofs.DerivativeStability
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGaloisProofs.BoundedMeasurableKey
variable {k : Type} [Field k] [NumberField k] {r : ℕ}

instance borelG : BorelSpace (RamanujanSelberg.G k r) := ⟨rfl⟩

theorem smulInv (Z : Fix k r) : SMulInvariantMeasure (RationalGeneralLinear k r) (RamanujanSelberg.G k r) Z.μ := by
  haveI := Z.h
  exact ⟨fun c s hs => measure_preimage_mul Z.μ c.1 s⟩

theorem countable_rationalPoints₆ : Countable (RationalGeneralLinear k r) := by
  have : Countable (Set.range (Matrix.GeneralLinearGroup.map (n := Fin r) (algebraMap k (RamanujanSelberg.Ad k)))) :=
    (Set.countable_range _).to_subtype
  exact this

theorem iso (Z : Fix k r) (Φ : RamanujanSelberg.G k r → ℂ) (hΦ : ∀ (γ : RationalGeneralLinear k r) g, Φ (γ.1 * g) = Φ g) (x : RamanujanSelberg.G k r) :
    eLpNorm (fun g => Φ (g * x)) 2 (Z.μ.restrict Z.D) = eLpNorm Φ 2 (Z.μ.restrict Z.D) := by
  haveI := Z.h
  haveI : Z.μ.IsMulRightInvariant := (ArtinGalois.AdelicMeasuresSpectralDensities.zUni_holds k r Z).1
  haveI := smulInv Z
  haveI : Countable (RationalGeneralLinear k r) := countable_rationalPoints₆
  have hmp : MeasurePreserving (fun g : RamanujanSelberg.G k r => g * x) Z.μ Z.μ := measurePreserving_mul_right Z.μ x
  have hme : MeasurableEmbedding (fun g : RamanujanSelberg.G k r => g * x) := (Homeomorph.mulRight x).measurableEmbedding
  have hfd : IsFundamentalDomain (RationalGeneralLinear k r) ((fun g : RamanujanSelberg.G k r => g * x) '' Z.D) Z.μ := by
    have hq : Measure.QuasiMeasurePreserving (Equiv.mulRight x).symm Z.μ Z.μ := by
      rw [Equiv.mulRight_symm]; exact (measurePreserving_mul_right Z.μ x⁻¹).quasiMeasurePreserving
    exact Z.fd.image_of_equiv (Equiv.mulRight x) hq (Equiv.refl _) (fun γ y => by
      show (γ • y) * x = γ • (y * x)
      rw [Subgroup.smul_def, Subgroup.smul_def, smul_eq_mul, smul_eq_mul, mul_assoc])
  have hiff : AEStronglyMeasurable (fun g => Φ (g * x)) (Z.μ.restrict Z.D) ↔ AEStronglyMeasurable Φ (Z.μ.restrict Z.D) :=
    ((hmp.restrict_image_emb hme Z.D).aestronglyMeasurable_comp_iff hme (g := Φ)).trans
      (hfd.aestronglyMeasurable_on_iff Z.fd (fun γ y => by rw [Subgroup.smul_def, smul_eq_mul, hΦ]))
  by_cases hm : AEStronglyMeasurable Φ (Z.μ.restrict Z.D)
  swap
  · rw [eLpNorm_of_not_aestronglyMeasurable hm, eLpNorm_of_not_aestronglyMeasurable (fun h => hm (hiff.1 h))]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top (hiff.2 hm),
    eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hm]
  congr 1
  rw [hmp.setLIntegral_comp_emb hme (fun g => ‖Φ g‖ₑ ^ (2 : ℝ≥0∞).toReal) Z.D]
  exact hfd.setLIntegral_eq Z.fd _ (fun γ y => by rw [Subgroup.smul_def, smul_eq_mul, hΦ])

theorem P_smul (Z : Fix k r) (c : ℂ) (h : RamanujanSelberg.G k r → ℂ) : Z.P (c • h) = c • Z.P h := by
  funext g
  simp only [Fix.P, Pi.smul_apply, smul_eq_mul]
  rw [← integral_const_mul]
  congr 1; funext u
  rw [tsum_mul_left, mul_assoc]

theorem P_right (Z : Fix k r) (h : RamanujanSelberg.G k r → ℂ) (x : RamanujanSelberg.G k r) :
    Z.P (fun y => h (y * x)) = fun g => Z.P h (g * x) := by
  funext g; simp only [Fix.P, mul_assoc]

theorem P_left (Z : Fix k r) (h : RamanujanSelberg.G k r → ℂ) (γ : RationalGeneralLinear k r) (g : RamanujanSelberg.G k r) : Z.P h (γ.1 * g) = Z.P h g := by
  simp only [Fix.P]
  congr 1; funext u; congr 1
  calc ∑' a : RationalGeneralLinear k r, h (u.1⁻¹ * a.1 * (γ.1 * g))
      = ∑' a : RationalGeneralLinear k r, (fun b : RationalGeneralLinear k r => h (u.1⁻¹ * b.1 * g)) (Equiv.mulRight γ a) := by
        congr 1; funext a; simp [mul_assoc]
    _ = _ := Equiv.tsum_eq (Equiv.mulRight γ) (fun b : RationalGeneralLinear k r => h (u.1⁻¹ * b.1 * g))

theorem tendsto_riemann_sum_deriv (Φ φ : ℝ → ℂ) (hd : ∀ s, HasDerivAt Φ (φ s) s) (hc : Continuous φ) (t : ℝ) (ht : 0 < t) :
    Tendsto (fun N : ℕ => ((N : ℂ) + 1)⁻¹ * ∑ j ∈ Finset.range (N + 1), φ (j * t / (N + 1))) atTop
      (𝓝 ((t : ℂ)⁻¹ * (Φ t - Φ 0))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have huc := (isCompact_Icc (a := (0 : ℝ)) (b := t)).uniformContinuousOn_of_continuous hc.continuousOn
  obtain ⟨δ, hδ, hU⟩ := Metric.uniformContinuousOn_iff.1 huc (ε / 2) (by positivity)
  obtain ⟨N0, hN0⟩ := exists_nat_gt (t / δ)
  refine ⟨N0, fun N hN => ?_⟩
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  set h : ℝ := t / (N + 1) with hh
  have hpos : 0 < h := by positivity
  have hhδ : h < δ := by
    rw [hh, div_lt_iff₀ hN1]
    have : t / δ < N + 1 := by
      have : (N0 : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    rw [div_lt_iff₀ hδ] at this; linarith
  have hs : ∀ j : ℕ, (j : ℝ) * t / (N + 1) = j * h := fun j => by rw [hh]; ring
  have step : ∀ j ∈ Finset.range (N + 1),
      ‖(Φ ((j + 1 : ℕ) * h) - Φ (j * h)) - (h : ℂ) * φ (j * h)‖ ≤ ε / 2 * h := by
    intro j hj
    have hj' : (j : ℝ) + 1 ≤ N + 1 := by
      have := Finset.mem_range.1 hj; exact_mod_cast this
    set a0 : ℝ := j * h
    have hb : ((j + 1 : ℕ) : ℝ) * h = a0 + h := by push_cast; ring
    have key := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun u : ℝ => Φ u - (u : ℂ) * φ a0)
      (f' := fun u => φ u - φ a0) (a := a0) (b := a0 + h) (C := ε / 2)
      (fun u _ => by
        have h1 := (hd u).sub ((Complex.ofRealCLM.hasDerivAt (x := u)).mul_const (φ a0))
        exact (h1.congr_deriv (by simp)).hasDerivWithinAt)
      (fun u hu => by
        rw [← dist_eq_norm]
        have ha0 : 0 ≤ a0 := by positivity
        have hah : a0 + h ≤ t := by
          have : a0 + h = ((j : ℝ) + 1) * h := by ring
          rw [this, hh, mul_div_assoc']
          rw [div_le_iff₀ hN1]; nlinarith
        refine (hU u ⟨by linarith [hu.1], by linarith [hu.2]⟩ a0 ⟨ha0, by linarith⟩ ?_).le
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2])
      (a0 + h) ⟨by linarith, le_rfl⟩
    rw [hb]
    have e1 : (Φ (a0 + h) - ((a0 + h : ℝ) : ℂ) * φ a0) - (Φ a0 - (a0 : ℂ) * φ a0) =
        (Φ (a0 + h) - Φ a0) - (h : ℂ) * φ a0 := by push_cast; ring
    rw [← e1]
    simpa using key
  have tel : Φ t - Φ 0 = ∑ j ∈ Finset.range (N + 1), (Φ ((j + 1 : ℕ) * h) - Φ (j * h)) := by
    rw [Finset.sum_range_sub (fun j : ℕ => Φ (j * h))]
    simp only [Nat.cast_zero, zero_mul]
    congr 2
    rw [hh]; push_cast; field_simp
  have hsum : ‖(Φ t - Φ 0) - (h : ℂ) * ∑ j ∈ Finset.range (N + 1), φ (j * h)‖ ≤ ε / 2 * t := by
    rw [tel, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum step).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hh]
    push_cast; field_simp; rfl
  rw [dist_eq_norm]
  simp_rw [hs]
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hN' : ((N : ℂ) + 1) ≠ 0 := by exact_mod_cast hN1.ne'
  set S := ∑ j ∈ Finset.range (N + 1), φ (j * h) with hS
  clear_value S
  have e2 : ((N : ℂ) + 1)⁻¹ * S - (t : ℂ)⁻¹ * (Φ t - Φ 0) =
      -((t : ℂ)⁻¹ * ((Φ t - Φ 0) - (h : ℂ) * S)) := by
    have hht : (h : ℂ) = (t : ℂ) / ((N : ℂ) + 1) := by rw [hh]; push_cast; ring
    rw [hht]; field_simp; ring
  rw [e2, norm_neg, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
  calc t⁻¹ * ‖(Φ t - Φ 0) - (h : ℂ) * S‖ ≤ t⁻¹ * (ε / 2 * t) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = ε / 2 := by field_simp
    _ < ε := by linarith

section tc
variable [IsTotallyComplex k]

theorem Pt_zero (a : LieAlgebraBasisIndex k r) : Pt a 0 = 1 := by
  have h := Pt_add a 0 0
  rw [add_zero] at h
  exact mul_left_cancel (a := Pt a 0) (h.symm.trans (mul_one _).symm)

theorem dq (Z : Fix k r) (F G : RamanujanSelberg.G k r → ℂ) (a : LieAlgebraBasisIndex k r) (hG : Continuous G)
    (hd : ∀ g s, HasDerivAt (fun t => F (g * Pt a t)) (G (g * Pt a s)) s)
    (hT : Tendsto (fun t : ℝ => eLpNorm (fun g => G (g * Pt a t) - G g) 2 (Z.μ.restrict Z.D)) (𝓝 0) (𝓝 0))
    (e : ℝ) (he : 0 < e) : ∃ t : ℝ, 0 < t ∧
      eLpNorm (fun g => (t : ℂ)⁻¹ * (F (g * Pt a t) - F g) - G g) 2 (Z.μ.restrict Z.D) ≤ ENNReal.ofReal e := by
  have hev := (ENNReal.tendsto_nhds_zero.1 hT) (ENNReal.ofReal e) (by simpa using he)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨δ / 2, by positivity, ?_⟩
  set t := δ / 2 with htdef
  have ht : 0 < t := by positivity
  let fN : ℕ → RamanujanSelberg.G k r → ℂ := fun N g => ((N : ℂ) + 1)⁻¹ *
    ∑ j ∈ Finset.range (N + 1), (G (g * Pt a (j * t / (N + 1))) - G g)
  have hPc := Pt_cont (k := k) (r := r) a
  have hcont : ∀ s, Continuous (fun g => G (g * Pt a s) - G g) := fun s =>
    (hG.comp (continuous_id.mul continuous_const)).sub hG
  have hlim : ∀ g, Tendsto (fun N => fN N g) atTop (𝓝 ((t : ℂ)⁻¹ * (F (g * Pt a t) - F g) - G g)) := by
    intro g
    have hr := tendsto_riemann_sum_deriv (fun s => F (g * Pt a s)) (fun s => G (g * Pt a s)) (hd g)
      (hG.comp (continuous_const.mul hPc)) t ht
    simp only [Pt_zero, mul_one] at hr
    have e1 : ∀ N : ℕ, fN N g =
        ((N : ℂ) + 1)⁻¹ * ∑ j ∈ Finset.range (N + 1), G (g * Pt a (j * t / (N + 1))) - G g := by
      intro N
      have hN : ((N : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
      simp only [fN, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hN, one_mul]
    simp_rw [e1]
    exact hr.sub_const _
  have hbd : ∀ N, eLpNorm (fN N) 2 (Z.μ.restrict Z.D) ≤ ENNReal.ofReal e := by
    intro N
    have hN1 : (0 : ℝ) < N + 1 := by positivity
    have e1 : fN N = ((N : ℂ) + 1)⁻¹ •
        ∑ j ∈ Finset.range (N + 1), (fun g => G (g * Pt a (j * t / (N + 1))) - G g) := by
      funext g; simp [fN, Finset.sum_apply]
    rw [e1, eLpNorm_const_smul]
    have hs : eLpNorm (∑ j ∈ Finset.range (N + 1), (fun g => G (g * Pt a (j * t / (N + 1))) - G g)) 2
        (Z.μ.restrict Z.D) ≤ ((N + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal e := by
      refine (CompatibilityTheory.MeasureTheory.eLpNorm_sum_le (fun j _ => (hcont _).aestronglyMeasurable) (by norm_num)).trans ?_
      have := Finset.sum_le_card_nsmul (Finset.range (N + 1))
        (fun j : ℕ => eLpNorm (fun g => G (g * Pt a (j * t / (N + 1))) - G g) 2 (Z.μ.restrict Z.D)) (ENNReal.ofReal e) (fun j hj => by
        apply hball
        have hj' : (j : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
        rw [div_lt_iff₀ hN1]; nlinarith)
      simpa [Finset.card_range, nsmul_eq_mul] using this
    refine (by gcongr : _ ≤ ‖((N : ℂ) + 1)⁻¹‖ₑ * (((N + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal e)).trans (le_of_eq ?_)
    have hc : ((N : ℂ) + 1) = ((N + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [hc, ← ofReal_norm, norm_inv, Complex.norm_natCast, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    push_cast
    field_simp
  have hmeas : ∀ N, AEStronglyMeasurable (fN N) (Z.μ.restrict Z.D) := fun N => by
    have : Continuous (fN N) := continuous_const.mul (continuous_finsetSum _ fun j _ => hcont _)
    exact this.aestronglyMeasurable
  calc eLpNorm (fun g => (t : ℂ)⁻¹ * (F (g * Pt a t) - F g) - G g) 2 (Z.μ.restrict Z.D)
      ≤ atTop.liminf (fun N => eLpNorm (fN N) 2 (Z.μ.restrict Z.D)) :=
        CompatibilityTheory.MeasureTheory.Lp.eLpNorm_lim_le_liminf_eLpNorm hmeas _ (ae_of_all _ hlim)
    _ ≤ ENNReal.ofReal e := liminf_le_of_frequently_le' (Frequently.of_forall hbd)
end tc

end ArtinGaloisProofs.DerivativeStability
