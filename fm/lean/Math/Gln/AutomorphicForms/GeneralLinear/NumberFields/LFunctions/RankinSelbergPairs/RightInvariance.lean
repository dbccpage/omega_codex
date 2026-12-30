import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.CellIntegral
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalIntertwining.CompactGroupMean

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Pairs
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquetLocalFactors GeneralLinearForms.WhittakerRays
open GeneralLinearForms.GodementJacquet (Mx ex0 muM)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.LocalZetaFunction (PrincipalCongruenceSubgroup₉)
open GeneralLinearForms.GammaMultiplicativity (IsCongruenceRightInvariant SmN)
open GeneralLinearForms.GodementJacquet (IsHaarProbabilityOn dh)
open scoped ENNReal

namespace Invariant
variable {K : Type} [Field K] [NumberField K] {v : Pl K} {m : ℕ} (L : Place v)
theorem second : SecondCountableTopology (GLv v m) :=
  haveI : SecondCountableTopology (Matrix (Fin m) (Fin m) (kv v)) := inferInstanceAs (SecondCountableTopology (Fin m → Fin m → _))
  haveI : SecondCountableTopology (Matrix (Fin m) (Fin m) (kv v))ᵐᵒᵖ := MulOpposite.opHomeomorph.symm.secondCountableTopology
  Units.isEmbedding_embedProduct.secondCountableTopology
variable (v m) in
def diag : Subgroup (GLv v m) where
  carrier := {g | g ∈ KO v m ∧ ∃ t, g = dg t}
  mul_mem' := by
    rintro _ _ ⟨h, t, rfl⟩ ⟨h', t', rfl⟩
    exact ⟨mul_mem h h', _, diag_mul_diag₂ t t'⟩
  one_mem' := ⟨one_mem _, 1, Units.ext (by simp [dg])⟩
  inv_mem' := by
    rintro _ ⟨h, t, rfl⟩
    exact ⟨inv_mem h, _, diagonal_units_inv₂ t⟩
theorem compact : IsCompact (diag v m : Set (GLv v m)) := by
  have : (diag v m : Set (GLv v m)) = (KO v m : Set _) ∩ {g : GLv v m | g.val = diagonal g.val.diag} := by
    ext g
    refine and_congr_right fun _ => ⟨?_, fun h => ?_⟩
    · rintro ⟨t, rfl⟩
      simp [dg]
    · have h0 := WeightedShifting.det_mx_ne_zero g
      change g.val.det ≠ 0 at h0
      rw [h, det_diagonal] at h0
      exact ⟨fun i => Units.mk0 _ (Finset.prod_ne_zero_iff.1 h0 i (Finset.mem_univ i)), Units.ext h⟩
  rw [this]
  exact isCompact_integralGL₇.inter_right (isClosed_eq Units.continuous_val Units.continuous_val.matrix_diag.matrix_diagonal)
theorem halfModulus_sq_mul_zpow_twoRho {t : Fin m → (kv v)ˣ} {j : Fin m → ℤ} (h : ∀ i, ‖(t i).val‖ = q v ^ (-j i)) : dh t ^ 2 * q v ^ twoRhoPairing j = 1 := by
  have q0 : 0 < q v := zero_lt_one.trans one_lt_q
  simp only [dh, h, ← Real.rpow_intCast, ← Real.rpow_natCast, ← Real.rpow_mul q0.le, ← Real.rpow_sum_of_pos q0, ← Real.rpow_add q0]
  refine Eq.trans ?_ (Real.rpow_zero (q v))
  rw [twoRhoPairing, Finset.sum_mul]
  push_cast
  rw [← Finset.sum_add_distrib]
  exact congrArg _ (Finset.sum_eq_zero fun i _ => by ring)
theorem sfin {X : Type} [MeasurableSpace X] {ν : Measure X} (h : IsProbabilityMeasure ν) : SFinite ν := inferInstance
theorem lint {ν : Measure (GLv v m)} (hν : IsHaarProbabilityOn (KO v m) ν) {a : GLv v m → ℝ≥0∞} (ha : Continuous a) (hN : ∀ y g, Uni y → a (y * g) = a g) (g : GLv v m) :
    ∑' l, ENNReal.ofReal (q v ^ twoRhoPairing l) * ∫⁻ κ, a (dg (fun i => L.ϖ ^ l i) * κ * g) ∂ν = ∑' l, ENNReal.ofReal (q v ^ twoRhoPairing l) * ∫⁻ κ, a (dg (fun i => L.ϖ ^ l i) * κ) ∂ν := by
  have := second (v := v) (m := m)
  obtain ⟨τ, hτ⟩ := Main.Top.s_GodementJacquet_St_nu _ m _ (compact (v := v))
  have := hτ.prob
  have := sfin hτ.prob
  have := sfin hν.prob
  have q0 : 0 < q v := zero_lt_one.trans one_lt_q
  let F : GLv v m → ℝ≥0∞ := fun g => ∑' l, ENNReal.ofReal (q v ^ twoRhoPairing l) * ∫⁻ s, a (dg (fun i => L.ϖ ^ l i) * s * g) ∂τ
  have M (d g : GLv v m) : Measurable fun p : GLv v m × GLv v m => a (d * p.2 * (p.1 * g)) := Continuous.measurable (by fun_prop)
  have E (g) : ∫⁻ κ, F (κ * g) ∂ν = ∑' l, ENNReal.ofReal (q v ^ twoRhoPairing l) * ∫⁻ κ, a (dg (fun i => L.ϖ ^ l i) * κ * g) ∂ν := by
    rw [lintegral_tsum fun l => ((M _ g).lintegral_prod_right'.const_mul _).aemeasurable]
    refine tsum_congr fun l => ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_lintegral_swap (M _ g).aemeasurable,
      lintegral_congr_ae (g := fun _ => ∫⁻ κ, a (dg (fun i => L.ϖ ^ l i) * κ * g) ∂ν) (hτ.ae.mono fun s hs => ?_)]
    · simp
    · conv_rhs => rw [← (hν.inv s hs.1).1, lintegral_map (Continuous.measurable (by fun_prop)) (Continuous.measurable (by fun_prop))]
      simp only [mul_assoc]
  have := Main.Top.s_GodementJacquet_St_inv _ L.μ (KO v) _ (Main.Top.s_GodementJacquet_St_lcF2 K v _ L.self.haar) (Main.Top.s_GodementJacquet_St_lc2.2 K v) m ν F hν
    (Measurable.ennreal_tsum fun l => by simpa using (M _ 1).lintegral_prod_right'.const_mul _) (fun y t g hy => ?_) g
  · simpa [E] using this.trans (by simpa using E 1)
  choose j' hj' using fun i => norm_zpow (t i)
  let j := -j'
  have hj (i) : ‖(t i).val‖ = q v ^ (-j i) := by simp [j, hj']
  have ho : dg (fun i => t i / L.ϖ ^ j i) ∈ diag v m := ⟨Cell.diagonal_mem_KO fun i => by
    rw [Units.val_div_eq_div_val, norm_div, hj, Cell.norm_pow, div_self (zpow_pos q0 _).ne'], _, rfl⟩
  simp only [F]
  rw [← ENNReal.tsum_mul_left, ← (Equiv.addLeft j).tsum_eq fun l => ENNReal.ofReal (dh t ^ 2) * _]
  refine tsum_congr fun l => ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _), Equiv.coe_addLeft, Cell.twoRho_add₄, zpow_add₀ q0.ne', ← mul_assoc, halfModulus_sq_mul_zpow_twoRho hj, one_mul]
  congr 1
  conv_rhs => rw [← (hτ.inv _ ho).2, lintegral_map (Continuous.measurable (by fun_prop)) (Continuous.measurable (by fun_prop))]
  refine lintegral_congr_ae (hτ.ae.mono ?_)
  rintro _ ⟨-, s, rfl⟩
  simp only [diag_mul_diag₂]
  rw [← hN _ (_ * g) (unipotent_diag_conj hy ((fun i => L.ϖ ^ l i) * s))]
  have : ((fun i => L.ϖ ^ (j + l) i) * (s * fun i => t i / L.ϖ ^ j i)) = (fun i => L.ϖ ^ l i) * s * t := by
    ext1 i
    simp only [Pi.mul_apply, Pi.add_apply, _root_.zpow_add]
    rw [mul_comm (L.ϖ ^ j i), mul_assoc, mul_assoc, mul_left_comm (L.ϖ ^ j i), mul_div_cancel]
  rw [this, ← diag_mul_diag₂ _ t]
  congr 1
  group
end Invariant

theorem s_invariant (K : Type) [Field K] [NumberField K] [AdeleTopologyProperties K] : St_invariant K := fun v L m A g hA hs => by
  obtain ⟨_, _, P, _, _, _, _, H⟩ := exists_mean L m
  have := Invariant.second (v := v) (m := m)
  have q0 : 0 < q v := zero_lt_one.trans one_lt_q
  have vm : Measurable (Subtype.val : KO v m → GLv v m) := continuous_subtype_val.measurable
  have hν : IsHaarProbabilityOn (KO v m) (P.map Subtype.val) := by
    refine ⟨⟨by rw [Measure.map_apply vm .univ]; simp⟩, (ae_map_iff vm.aemeasurable isCompact_integralGL₇.measurableSet).2 (.of_forall fun κ => κ.2), fun κ hκ => ⟨?_, ?_⟩, fun U hU ⟨κ, hκ, h⟩ => ?_⟩
    · conv_rhs => rw [← map_mul_left_eq_self P ⟨κ, hκ⟩, Measure.map_map vm (measurable_const_mul _)]
      exact Measure.map_map (continuous_const_mul κ).measurable vm
    · conv_rhs => rw [← map_mul_right_eq_self P ⟨κ, hκ⟩, Measure.map_map vm (measurable_mul_const _)]
      exact Measure.map_map (continuous_mul_const κ).measurable vm
    · rw [Measure.map_apply vm hU.measurableSet]
      exact (hU.preimage continuous_subtype_val).measure_pos P ⟨⟨κ, hκ⟩, h⟩
  let Λ : (Fin m → ℤ) → Measure (GLv v m) := fun l => ENNReal.ofReal (q v ^ twoRhoPairing l) • P.map fun κ => dg (fun i => L.ϖ ^ l i) * κ.val
  have dm (d : GLv v m) : Measurable fun κ : KO v m => d * κ.val := Continuous.measurable (by fun_prop)
  have I {f : GLv v m → ℂ} (hf : Continuous f) : cell L.μ L.ϖ f = fun l => ∫ x, f x ∂Λ l := funext fun l => by
    rw [H, integral_smul_measure, integral_map (dm _).aemeasurable hf.aestronglyMeasurable, ENNReal.toReal_ofReal (zpow_pos q0 _).le, Complex.real_smul, Complex.ofReal_zpow]
  obtain ⟨hN, t, ht, hl⟩ := hA
  have c : Continuous A := (isLocallyConstant_of_smoothOfLevel ht hl).continuous
  have c' : Continuous fun h => A (h * g) := by fun_prop
  have J (r : ℂ → ℝ≥0∞) (hr : Continuous r) : ∫⁻ x, r (A (x * g)) ∂Measure.sum Λ = ∫⁻ x, r (A x) ∂Measure.sum Λ := by
    have k {a : GLv v m → ℝ≥0∞} (ha : Continuous a) : ∫⁻ x, a x ∂Measure.sum Λ = ∑' l, ENNReal.ofReal (q v ^ twoRhoPairing l) * ∫⁻ κ, a (dg (fun i => L.ϖ ^ l i) * κ) ∂P.map Subtype.val := by
      rw [lintegral_sum_measure]
      refine tsum_congr fun l => ?_
      rw [lintegral_smul_measure, lintegral_map ha.measurable (dm _), lintegral_map (Continuous.measurable (by fun_prop)) vm, smul_eq_mul]
    rw [k (hr.comp' c'), k (hr.comp' c)]
    exact Invariant.lint L hν (hr.comp' c) (fun y x hy => by rw [hN y x hy]) g
  have i1 : Integrable A (Measure.sum Λ) := by
    refine integrable_sum_measure (fun l => (((integrable_map_measure c.aestronglyMeasurable (dm _).aemeasurable).2 (Cell.int P c _))).smul_measure ENNReal.ofReal_ne_top) ?_
    rw [I (by fun_prop)] at hs
    simpa only [integral_complex_ofReal, Complex.summable_ofReal] using hs
  have i2 : Integrable (fun h => A (h * g)) (Measure.sum Λ) := ⟨c'.aestronglyMeasurable, (J _ continuous_enorm).trans_lt i1.2⟩
  rw [I c, I c', (hasSum_integral_measure i1).tsum_eq, ← Proofs₂.InducedPairingInvariance.int_eq _ i2 i1 fun z => J (fun w => ENNReal.ofReal (z * w).re) (ENNReal.continuous_ofReal.comp (by fun_prop))]
  exact hasSum_integral_measure i2

end GeneralLinearForms.Pairs
