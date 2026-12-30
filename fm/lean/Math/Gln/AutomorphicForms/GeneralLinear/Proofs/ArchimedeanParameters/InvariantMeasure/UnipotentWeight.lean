import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.QuotientMeasure
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.HaarMeasure.UnipotentCutoff

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnipotentWeightFunction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.Proofs₂.HaarUnipotentUnfolding GeneralLinearForms.Proofs₂.HaarUnipotentCutoff

theorem main : ArchimedeanWhittakerIntegrals.UnipotentCoordinatesHaarInvariant → ArchimedeanParameters.ExistsUnipotentNormalisedWeight := by
  intro hnh 𝕜 _ _ _ μ hμ n
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  obtain ⟨hU, hN, hc, -, hT⟩ := hnh 𝕜 μ hμ n
  set π : Measure (UnipotentEntryIndex n → 𝕜) := Measure.pi fun _ => μ with hπ
  set N : ℕ := Module.finrank ℝ (UnipotentEntryIndex n → 𝕜) + 1 with hNN
  set β : GL (Fin n) 𝕜 → ℝ := fun x => ((1 + nr x) ^ N)⁻¹ with hβ
  have pβ : ∀ x, 0 < β x := fun x => by have := nr_nn x; simp only [hβ]; positivity
  have cβ : Continuous β := by
    have c1 : Continuous fun x : GL (Fin n) 𝕜 => (1 + nr x) ^ N := (continuous_const.add nr_cont).pow N
    exact c1.inv₀ fun x => (pow_pos (by have := nr_nn x; linarith) N).ne'
  have ig : Integrable (fun u : UnipotentEntryIndex n → 𝕜 => (1 + ‖u‖) ^ (-(N : ℝ))) π := integrable_one_add_norm (by rw [hNN]; push_cast; linarith)
  have iβ : ∀ x : GL (Fin n) 𝕜, Integrable (fun u => β (nN u * x)) π := fun x => by
    refine (ig.const_mul ((1 + n * nr x⁻¹) ^ N)).mono' (cβ.comp (hc.mul continuous_const)).aestronglyMeasurable (Eventually.of_forall fun u => ?_)
    have h1 := ubd (fun u => (hU u).2) u x
    have p1 : 0 < 1 + ‖u‖ := by positivity
    have p2 : 0 < 1 + nr (nN u * x) := by have := nr_nn (nN u * x); positivity
    have p3 : 0 < 1 + n * nr x⁻¹ := by have := nr_nn x⁻¹; positivity
    rw [Real.norm_eq_abs, abs_of_pos (pβ _), Real.rpow_neg p1.le, Real.rpow_natCast]
    simp only [hβ]
    rw [inv_le_comm₀ (by positivity) (by positivity), mul_inv, inv_inv, ← div_eq_inv_mul, div_le_iff₀ (by positivity), ← mul_pow]
    exact pow_le_pow_left₀ p1.le h1 N
  set D : GL (Fin n) 𝕜 → ℝ := fun x => ∫ u, β (nN u * x) ∂π with hD
  have pD : ∀ x, 0 < D x := fun x => by
    rw [hD]
    simp only
    rw [integral_pos_iff_support_of_nonneg (fun u => (pβ _).le) (iβ x)]
    have : Function.support (fun u : UnipotentEntryIndex n → 𝕜 => β (nN u * x)) = Set.univ := Set.eq_univ_of_forall fun u => (pβ _).ne'
    rw [this]
    exact isOpen_univ.measure_pos π Set.univ_nonempty
  have invD : ∀ (y x : GL (Fin n) 𝕜), Uni y → D (y * x) = D x := fun y x hy => by
    have mp := (hT y hy).1
    have e : ∀ u : UnipotentEntryIndex n → 𝕜, β (nN u * (y * x)) = (fun v : UnipotentEntryIndex n → 𝕜 => β (nN v * x)) (cN (nN u * y)) := fun u => by
      simp only; rw [hN _ (uni_mul _ _ (hU u).1 hy), mul_assoc]
    simp only [hD]
    simp_rw [e]
    have := integral_map mp.measurable.aemeasurable (f := fun v : UnipotentEntryIndex n → 𝕜 => β (nN v * x)) (by rw [mp.map_eq]; exact (iβ x).aestronglyMeasurable)
    rw [mp.map_eq] at this
    exact this.symm
  have mD : Measurable D := by
    have c2 : Continuous fun p : GL (Fin n) 𝕜 × (UnipotentEntryIndex n → 𝕜) => β (nN p.2 * p.1) := cβ.comp ((hc.comp continuous_snd).mul continuous_fst)
    exact (c2.measurable.stronglyMeasurable.integral_prod_right').measurable
  have e : ∀ (x : GL (Fin n) 𝕜) (u : UnipotentEntryIndex n → 𝕜), β (nN u * x) / D (nN u * x) = β (nN u * x) / D x := fun x u => by rw [invD _ x (hU u).1]
  refine ⟨fun x => ENNReal.ofReal (β x / D x), (cβ.measurable.div mD).ennreal_ofReal, fun x => ?_, fun x => ?_⟩
  · exact (ENNReal.ofReal_pos.2 (div_pos (pβ x) (pD x))).ne'
  · have hi : Integrable (fun u : UnipotentEntryIndex n → 𝕜 => β (nN u * x) / D (nN u * x)) π := by
      simp_rw [e x]; exact (iβ x).div_const _
    have h1 := ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun u => (div_pos (pβ _) (pD _)).le)
    rw [← h1]
    simp_rw [e x]
    rw [integral_div, div_self (pD x).ne', ENNReal.ofReal_one]

end GeneralLinearForms.Proofs₂.UnipotentWeightFunction
