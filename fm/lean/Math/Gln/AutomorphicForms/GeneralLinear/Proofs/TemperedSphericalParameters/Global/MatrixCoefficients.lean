import Gln.AutomorphicForms.GeneralLinear.Proofs.TemperedSphericalParameters.Global.LpMeans
import Gln.AutomorphicForms.GeneralLinear.Proofs.TemperedSphericalParameters.Global.ClassVectors
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.SpectralBounds.MatrixCoefficients

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal NNReal Topology Pointwise

noncomputable section
namespace GeneralLinearForms.Proofs₂.GlobalSphericalParametersProof
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.PoincareParseval GeneralLinearForms.Proofs₂.GlobalArchimedeanVectors_cjC GeneralLinearForms.GodementJacquet.MatrixCoefficientContinuity

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ} {ψ : G k n → ℂ}

def F2 (ψ : G k n → ℂ) (p : (G k n ⧸ RationalTimesCentre k n) × G k n × G k n) : ℂ := ψ (p.1.out⁻¹ * p.2.1) * star (ψ (p.1.out⁻¹ * p.2.2))

omit [AdeleTopologyProperties k] in
theorem f2_mk (hψ : IsCuspForm ψ) (g a b : G k n) : F2 ψ (QuotientGroup.mk g, a, b) = ψ (g⁻¹ * a) * star (ψ (g⁻¹ * b)) := by
  obtain ⟨⟨z, hz⟩, he⟩ := QuotientGroup.mk_out_eq_mul (RationalTimesCentre k n) g
  obtain ⟨c, hc, hcz⟩ := centralRational_le hψ (inv_mem hz)
  have hcc : c * star c = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]; norm_num
  have he' : (QuotientGroup.mk g : G k n ⧸ RationalTimesCentre k n).out = g * z := he
  unfold F2
  simp only [he', _root_.mul_inv_rev, mul_assoc, hcz, star_mul']
  linear_combination (ψ (g⁻¹ * a) * star (ψ (g⁻¹ * b))) * hcc

omit [AdeleTopologyProperties k] in
theorem f2_cont (hψ : IsCuspForm ψ) : Continuous (F2 ψ) := by
  rw [← ((QuotientGroup.isOpenQuotientMap_mk (N := RationalTimesCentre k n)).prodMap (IsOpenQuotientMap.id (X := G k n × G k n))).continuous_comp_iff]
  have : F2 ψ ∘ Prod.map QuotientGroup.mk id = fun p : G k n × G k n × G k n => ψ (p.1⁻¹ * p.2.1) * star (ψ (p.1⁻¹ * p.2.2)) := funext fun p => f2_mk hψ _ _ _
  rw [this]
  exact (hψ.cont.comp (by fun_prop)).mul (continuous_star.comp (hψ.cont.comp (by fun_prop)))

def mc (μ : Measure (G k n ⧸ RationalTimesCentre k n)) (ψ : G k n → ℂ) (h : G k n) : ℂ := ∫ y, ψ (y.out⁻¹ * h) * star (ψ y.out⁻¹) ∂μ

variable {μ : Measure (G k n ⧸ RationalTimesCentre k n)} [IsProbabilityMeasure μ] [SMulInvariantMeasure (G k n) _ μ]

omit [AdeleTopologyProperties k] [IsProbabilityMeasure μ] in
theorem f2_int (hψ : IsCuspForm ψ) (a b : G k n) : ∫ y, F2 ψ (y, a, b) ∂μ = mc μ ψ (b⁻¹ * a) := by
  have : BorelSpace (G k n ⧸ RationalTimesCentre k n) := ⟨rfl⟩
  have : MeasurableConstSMul (G k n) (G k n ⧸ RationalTimesCentre k n) := ⟨fun c => (continuous_const_smul c).measurable⟩
  have hs : ∀ y, F2 ψ (y, a, b) = MatrixCoefficientIntegrand ψ (b⁻¹ * a) (b⁻¹ • y) := by
    intro y
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
    have e : b⁻¹ • (QuotientGroup.mk g : G k n ⧸ RationalTimesCentre k n) = QuotientGroup.mk (b⁻¹ * g) := rfl
    rw [e, matrixCoefficientIntegrand_mk hψ, f2_mk hψ, _root_.mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]
  simp only [hs]
  exact integral_smul_eq_self (MatrixCoefficientIntegrand ψ (b⁻¹ * a))

omit [AdeleTopologyProperties k] in
theorem f2_bd (hψ : IsCuspForm ψ) : ∃ B, ∀ p, ‖F2 ψ p‖ ≤ B := by
  obtain ⟨C, hC⟩ := hψ.bdd
  refine ⟨C * C, fun p => ?_⟩
  unfold F2; rw [norm_mul, norm_star]
  exact mul_le_mul (hC _) (hC _) (norm_nonneg _) ((norm_nonneg _).trans (hC 1))

omit [SMulInvariantMeasure (G k n) _ μ] in
theorem mc_cont (hψ : IsCuspForm ψ) : Continuous (mc μ ψ) := by
  have : BorelSpace (G k n ⧸ RationalTimesCentre k n) := ⟨rfl⟩
  obtain ⟨B, hB⟩ := f2_bd hψ
  exact continuous_of_dominated (fun h => (continuous_matrixCoefficientIntegrand hψ h).aestronglyMeasurable) (fun h => .of_forall fun y => by simpa [F2] using hB (y, h, 1)) (integrable_const B)
    (.of_forall fun y => (hψ.cont.comp (continuous_const_mul _)).mul continuous_const)

omit [AdeleTopologyProperties k] [IsProbabilityMeasure μ] [SMulInvariantMeasure (G k n) _ μ] in
theorem mc_cen (hψ : IsCuspForm ψ) (z : (Ad k)ˣ) : ∃ w : ℂ, ‖w‖ = 1 ∧ ∀ x, mc μ ψ (blockScalarDiagonal n z * x) = w * mc μ ψ x := by
  obtain ⟨c, hc⟩ := hψ.cen z
  refine ⟨c, norm_eq_one hψ.bdd hψ.ne hc, fun x => ?_⟩
  unfold mc
  rw [← integral_const_mul]
  simp only [← mul_assoc, mul_scalar_comm₃]
  simp only [mul_assoc, hc]

theorem mc_one (hψ : IsCuspForm ψ) : mc μ ψ 1 ≠ 0 := by
  have : BorelSpace (G k n ⧸ RationalTimesCentre k n) := ⟨rfl⟩
  have : MeasurableConstSMul (G k n) (G k n ⧸ RationalTimesCentre k n) := ⟨fun c => (continuous_const_smul c).measurable⟩
  have : μ.IsOpenPosMeasure := ⟨fun U hU ⟨u, hu⟩ h0 => by
    have := measure_null_of_locally_null (μ := μ) Set.univ fun x _ => by
      obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (G k n) x u
      exact ⟨(g • ·) ⁻¹' U, mem_nhdsWithin_of_mem_nhds ((hU.preimage (continuous_const_smul g)).mem_nhds (by simpa [hg] using hu)), by rw [measure_preimage_smul, h0]⟩
    simp at this⟩
  obtain ⟨B, hB⟩ := f2_bd hψ
  have e : ∀ y, MatrixCoefficientIntegrand ψ 1 y = ((‖MatrixCoefficientIntegrand ψ 1 y‖ : ℝ) : ℂ) := fun y => by
    simp [MatrixCoefficientIntegrand, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  intro h
  replace h : ∫ y, MatrixCoefficientIntegrand ψ 1 y ∂μ = 0 := h
  rw [integral_congr_ae (.of_forall e), integral_complex_ofReal] at h
  have c := (continuous_matrixCoefficientIntegrand hψ 1).norm
  have h2 := (integral_eq_zero_iff_of_nonneg (fun y => norm_nonneg _) (Integrable.of_bound c.aestronglyMeasurable B (.of_forall fun y => by simpa [F2, MatrixCoefficientIntegrand] using hB (y, 1, 1)))).1 (by exact_mod_cast h)
  have h3 := (c.ae_eq_iff_eq μ continuous_const).1 h2
  refine hψ.ne (funext fun g => ?_)
  have : ‖MatrixCoefficientIntegrand ψ 1 (QuotientGroup.mk g⁻¹)‖ = 0 := congrFun h3 (QuotientGroup.mk g⁻¹)
  simpa [matrixCoefficientIntegrand_mk hψ] using this

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] {m : Measure X} [SFinite m] {β : X → ℂ} {j : X → G k n}

theorem matrixCoefficient_cb_eq_integral (hβ : Integrable β m) (hj : Continuous j) (w : AdelicBoundedContinuous k n) (hw : IsCuspForm w) (h : G k n) :
    mc μ (cb hβ hj.measurable w) h = ∫ x : X × X, β x.1 * conj (β x.2) * mc μ w ((j x.2)⁻¹ * h * j x.1) ∂m.prod m := by
  have : BorelSpace (G k n ⧸ RationalTimesCentre k n) := ⟨rfl⟩
  obtain ⟨B, hB⟩ := f2_bd hw
  have hβ' : Integrable (fun x : X × X => β x.1 * conj (β x.2)) (m.prod m) := hβ.mul_prod (Complex.conjCLE.toContinuousLinearMap.integrable_comp hβ)
  have := fubini_integral_weighted_integral_swap hβ' μ (fun y x => F2 w (y, h * j x.1, j x.2)) ((f2_cont hw).comp (by fun_prop)).measurable B fun _ _ => hB _
  simp only [f2_int hw, ← mul_assoc] at this
  rw [← this]
  unfold mc
  congr 1
  funext y
  rw [cb_apply_eq_integral, cb_apply_eq_integral, Complex.star_def, ← integral_conj, ← integral_prod_mul]
  congr 1
  funext x
  simp only [F2, map_mul, Complex.star_def, mul_assoc]
  ring

omit [SMulInvariantMeasure (G k n) _ μ] in
theorem integral_matrixCoefficient_eq_zero (hβ : Integrable β m) (hj : Continuous j) (hψ : IsCuspForm ψ) (h0 : ∀ g, ∫ x, β x * ψ (g * j x) ∂m = 0) (g : G k n) : ∫ x, β x * mc μ ψ (g * j x) ∂m = 0 := by
  have : BorelSpace (G k n ⧸ RationalTimesCentre k n) := ⟨rfl⟩
  obtain ⟨B, hB⟩ := f2_bd hψ
  have := fubini_integral_weighted_integral_swap hβ μ (fun y x => F2 ψ (y, g * j x, 1)) ((f2_cont hψ).comp (by fun_prop)).measurable B fun _ _ => hB _
  simp only [F2, mul_one, ← mul_assoc, integral_mul_const, h0, zero_mul, integral_zero] at this
  simpa only [mc, ← mul_assoc] using this.symm

end GeneralLinearForms.Proofs₂.GlobalSphericalParametersProof
