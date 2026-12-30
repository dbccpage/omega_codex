import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Conductor.SwanIntegrand
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.QuarticConverseTheorem.PrimeConductor
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LocalParameters.InertiaCosetMeans
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LocalParameters.PositiveDegreeCharacters
import Gln.GaussianModel.QuaternionForms.Position.UnitQuaternions.Uniqueness

open Complex MeasureTheory Matrix
open GaussianFoundations QuaternionForms QuaternionForms.Ram QuaternionForms.Local QuaternionForms.Local.Fields
open Automorphic (IsChar)

noncomputable section
namespace GeneralLinearForms.EpsilonFactors₂
open GeneralLinearForms.Local GeneralLinearForms.Converse GeneralLinearForms.Converse.Prime GeneralLinearForms.Main.Top
namespace Mass
variable {p : Nat.Primes} {d : ℕ} {F : LG p → ℂ} {β : Multiset ℂ}

def ν (r : ℝ) : Measure Lie.S3 := (haarOn ⊤).withDensity fun c => newton ⊥ 1 (r • (c : Quaternion ℝ))

instance (r : ℝ) : IsFiniteMeasure (ν r) := isFiniteMeasure_withDensity (by simpa using Spin.lintegral_ne_top (H := ⊥) one_ne_zero (r • 1))

theorem meas (r : ℝ) : Measurable fun c : Lie.S3 => newton ⊥ 1 (r • (c : Quaternion ℝ)) := (continuous_newton continuous_const (by fun_prop)).measurable

theorem spin {r : ℝ} (h : 0 ≤ r) (h' : r ≤ 1) (n : ℕ) : ∫ c, spinChar n c ∂ν r = r ^ n := by
  have := integral_spinChar_newton (H := ⊥) h h' n 1
  rw [spinCoeff_bot, spinChar_at_one, mul_div_cancel_right₀ _ (by positivity)] at this
  rw [ν, integral_withDensity_eq_integral_toReal_smul (meas r) (by simpa using ae_newton_lt_top (H := ⊥) one_ne_zero (r • 1)), ← this]
  simp [mul_comm]

instance : IsProbabilityMeasure (ν 1) := isProbabilityMeasure_iff_real.2 (by simpa [spinChar_zero] using spin zero_le_one le_rfl 0)

theorem power (h : HasHalfIntegralWeights (p : ℕ) β) (k : ℕ) : ∫ c, (β.map (sp (p : ℕ) k c)).sum ∂ν (((p : ℕ) : ℝ) ^ (-(k : ℝ) / 2)) = (β.map (· ^ k)).sum := by
  have p1 : (1 : ℝ) < (p : ℕ) := by exact_mod_cast p.2.one_lt
  have e : ∀ f : ℂ → ℂ, (β.map f).sum = ∑ z : β, f z := fun f => by rw [← Multiset.map_univ]; rfl
  have := continuous_spinChar
  simp only [e, sp]
  rw [integral_finsetSum _ fun _ _ => Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)]
  refine Finset.sum_congr rfl fun z _ => ?_
  obtain ⟨n, hn⟩ := h z Multiset.coe_mem
  have z0 : (‖(z : ℂ)‖ : ℂ) ≠ 0 := by simpa using (Mean.small h z Multiset.coe_mem).1
  rw [integral_const_mul, integral_complex_ofReal, spin (by positivity) (Real.rpow_le_one_of_one_le_of_nonpos p1.le (by linarith [k.cast_nonneg (α := ℝ)])),
    div_pow, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero _ z0), hn, Real.logb_rpow (by linarith) p1.ne', show -2 * (-(n : ℝ) / 2) = n by ring, Nat.floor_natCast,
    ← ofReal_pow, ← Real.rpow_mul_natCast (by linarith), ← Real.rpow_mul_natCast (by linarith)]
  congr 3; ring

theorem mean_eq (c : Continuous F) (g : LG p) : mean F g = ∫ τ, F (g * (τ, 1)) ∂prob (WeilGroup.inertia p) := by
  have : IsProbabilityMeasure (Measure.haarMeasure ⊤ : Measure (WeilGroup.inertia p)) := ⟨Measure.haarMeasure_self⟩
  rw [prob, dif_pos Fields.isCompact_inertia, integral_map measurable_subtype_coe.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop)), Local.mean, average_eq']
  congr 1
  have := Measure.IsHaarMeasure.smul (Measure.haar (G := WeilGroup.inertia p)) (ENNReal.inv_ne_zero.2 (measure_ne_top (Measure.haar (G := WeilGroup.inertia p)) Set.univ))
    (ENNReal.inv_ne_top.2 (NeZero.ne _))
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure ..

theorem zero (hF : IsChar d F) (h : Means F β) (c : Lie.S3) : ∫ τ, F (τ, c) ∂prob (WeilGroup.inertia p) = (β.map (sp (p : ℕ) 0 c)).sum := by
  obtain ⟨ρ, cρ, e⟩ := Automorphic.isChar_iff.1 hF
  obtain ⟨θ, hθ⟩ := deg_surjective (p := p) 1
  have tr : ∀ U : Matrix _ _ ℂ, (U * of fun i k => ∫ τ, (ρ (τ, c)).val i k ∂prob (WeilGroup.inertia p)).trace = ∫ τ, (U * (ρ (τ, c)).val).trace ∂prob (WeilGroup.inertia p) := fun U => by
    have int : ∀ i k, Integrable (fun τ => U i k * (ρ (τ, c)).val k i) _ := fun i k =>
      integrable_prob Fields.isCompact_inertia (continuous_const.mul ((continuous_subtype_val.comp (cρ.comp (.prodMk_left c))).matrix_elem k i))
    simp only [trace, diag, mul_apply, of_apply, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => int i k, integral_finsetSum _ fun k _ => int _ k,
      integral_const_mul]
  have := Pos.back_sum (ρ (θ, 1)) _ β (fun z => z / ‖z‖) (sp (p : ℕ) 0 c) (fun z hz => by simp [(Mean.small h.1 z hz).1]) fun k => (tr _).trans (by
    have := h.2 (θ ^ (k : ℕ), c) k (by simp [deg_pow, hθ])
    rw [mean_eq hF.continuous] at this
    unfold sp at this
    simpa [← map_pow, ← Submonoid.coe_mul, ← map_mul, e, sp] using this)
  rw [← this, ← one_mul (of _), tr]
  simp [e]

theorem ae_S {μ : Measure Lie.S3} [SFinite μ] : ∀ᵐ g ∂(prob (WeilGroup.inertia p)).prod μ, g ∈ S p 0 :=
  (Measure.quasiMeasurePreserving_fst.ae (ae_prob (Fields.isCompact_inertia (p := p)))).mono fun _ => mem_inertia.1

theorem m_zero : m p 0 = (prob (WeilGroup.inertia p)).prod (ν 1) := by
  have : IsProbabilityMeasure ((WeilGroup.volume p).restrict (S p 0)) := ⟨by rw [Measure.restrict_apply_univ, volume_spec.2]⟩
  have e : (WeilGroup.volume p).restrict (S p 0) = (prob (WeilGroup.inertia p)).prod (haarOn ⊤) := eq_of_invariant (ae_S.mono fun σ h => by
      convert ((measurePreserving_mul_left (WeilGroup.volume p) σ).restrict_preimage (meas_S 0)).map_eq
      ext g; simp [deg_mul, show WeilGroup.deg σ.1 = 0 from h])
    (ae_restrict_of_forall_mem (meas_S 0) fun σ h => (Measure.map_prod_map _ _ (measurable_mul_const σ.1) (measurable_mul_const σ.2)).symm.trans (by
      rw [map_mul_right_prob Fields.isCompact_inertia (mem_inertia.2 h), map_mul_right_haarOn (Subgroup.mem_top _)]))
  rw [m, restrict_withDensity (meas_S 0), e, ν, prod_withDensity_right (meas 1)]
  refine withDensity_congr_ae (ae_S.mono fun g h => ?_)
  simp [dens, WeilGroup.weilToQuaternion, show WeilGroup.deg g.1 = 0 from h, newton_bot, Spin.enorm_coe]

end Mass
open Mass

theorem s_mass : St_mass := fun hc p d F β hF h => by
  have f := isFiltration_ram p
  obtain ⟨n, -, sw, -⟩ := hc p _ d F ⟨ram_zero (p := p) ▸ f.isOpen, le_rfl⟩ (hF.comp ((MonoidHom.inl _ _).comp (Subgroup.subtype _)) (continuous_subtype_val.prodMk continuous_const))
  have i : Integrable F (m p 0) := m_zero (p := p) ▸ .of_bound hF.continuous.aestronglyMeasurable _ (.of_forall hF.norm_le)
  have i' : Integrable (fun g => (F g).re) (m p 0) := i.re
  have tame : ∫ g, (F 1).re - (F g).re ∂m p 0 = (F 1).re - β.card := by
    have := power h.1 0
    rw [m_zero] at i i' ⊢
    rw [integral_sub (integrable_const _) i', show ∫ g, (F g).re ∂_ = re _ from integral_re i, integral_prod_symm _ i]
    simp only [zero hF h]
    simp_all
  have le : 0 ≤ (F 1).re - β.card := tame ▸ integral_nonneg (gap_nonneg hF)
  refine ⟨fun β' h' => vandermonde_moment_uniqueness.2 _ _ (fun z => (Multiset.mem_add.1 z).elim (Mean.small h'.1 0 · |>.1 rfl) (Mean.small h.1 0 · |>.1 rfl)) fun k hk => ?_,
    by simpa [hF.map_one] using le, (cnd_eq_log_mul_lintegral_gap hF).trans ?_⟩
  · obtain ⟨θ, hθ⟩ := deg_surjective (p := p) k
    rw [← power h.1, ← power h'.1]
    exact integral_congr_ae (.of_forall fun c => (h'.2 (θ, c) ⟨k, hk⟩ hθ).symm.trans (h.2 (θ, c) ⟨k, hk⟩ hθ))
  rw [mul_comm, ENNReal.ofReal_mul' log_pos.le, artin, ENNReal.ofReal_add le (show 0 ≤ swanIntegral _ F from integral_nonneg n), sw, ← tame,
    ofReal_integral_eq_lintegral_ofReal (m_zero (p := p) ▸ (integrable_const _).sub' (m_zero (p := p) ▸ i')) (.of_forall (gap_nonneg hF)), ← ram_zero, f.up_self]
  congr 3; ext s
  rw [show LocalRamificationGroup p s = (WeilGroup.ramificationGroup p s).map (.inl _ _) by ext ⟨a, b⟩; simp [LocalRamificationGroup, Subgroup.mem_prod, eq_comm, -Subtype.exists], ← map_prob (f.compact s) _ (.prodMk_left 1)]
  exact lintegral_map (meas_gap hF) measurable_prodMk_right

end GeneralLinearForms.EpsilonFactors₂
