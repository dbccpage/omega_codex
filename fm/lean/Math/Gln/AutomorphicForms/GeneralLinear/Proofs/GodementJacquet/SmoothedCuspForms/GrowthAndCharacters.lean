import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.SmoothedCuspForms.NormTwists

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.GodementJacquet.SmoothedTwistedCuspForms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

section
variable [AdeleTopologyProperties k] {M : (Ad k)ˣ} {α : G k m → ℝ}

theorem convolution_add₂ (hK : Ker M α) {F H : G k m → ℂ} (hF : Continuous F) (hH : Continuous H) : cv α (F + H) = cv α F + cv α H := by
  funext g
  simp only [cv, Pi.add_apply, mul_add]
  exact integral_add (GeneralLinearForms.Proofs₂.KernelConvolutionRules.integrable_kernel_mul_translate₂ hK.cont hK.cpt hF g) (GeneralLinearForms.Proofs₂.KernelConvolutionRules.integrable_kernel_mul_translate₂ hK.cont hK.cpt hH g)

theorem convolution_smul₂ (a : ℂ) (F : G k m → ℂ) : cv α (a • F) = a • cv α F := by
  funext g
  simp only [cv, Pi.smul_apply, smul_eq_mul]
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun y => by ring)

theorem cv_dia_mul {F : G k m → ℂ} {z : (Ad k)ˣ} {w : ℂ} (h : ∀ g, F (blockScalarDiagonal m z * g) = w * F g) (g : G k m) :
    cv α F (blockScalarDiagonal m z * g) = w * cv α F g := by
  simp only [cv]
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun y => by
    show (α y : ℂ) * F (blockScalarDiagonal m z * g * y) = w * ((α y : ℂ) * F (g * y))
    rw [mul_assoc, h]; ring)

theorem Sat_cv_of_Sat (hb : St_base) (h1 : ConvolutionLevelProperties) (hK : Ker M α) {F : G k m → ℂ} (hF : Continuous F) (v : Pl k)
    (hM : ‖pv v M.val‖ = 1) {a : Multiset ℂ} (h : Sat v F a) : Sat v (cv α F) a := by
  have H := h1 k m M α F hK hF
  refine ⟨h.1, fun x hx g => H.2.1 _ g (GeneralLinearForms.Proofs₂.ConvolutionSpectralDecomposition.near_finEmbed_of_mem_maximalCompact (hb.bas k) (hb.cmp k m) v M hM x hx), fun ϖ hϖ i hi g => ?_⟩
  rw [← H.2.2.2.2.2 v ϖ hϖ i hi h.2.1]
  have e : hecke v (blockScalarDiagonal i ϖ) F = ((√(q v) : ℂ) ^ (i * (m - i)) * a.esymm i) • F := funext fun g => h.2.2 ϖ hϖ i hi g
  rw [e, convolution_smul₂]; rfl
end

theorem exists_hasModerateGrowthOfOrder_tw (hb : St_base) (ht : St_ht) (h2 : St_ht2) (y : ℂ) {F : G k m → ℂ} (hF : Continuous F) (hB : ∃ C, ∀ g, ‖F g‖ ≤ C) :
    ∃ r, HasModerateGrowthOfOrder r (tw y F) := by
  obtain ⟨C, hC⟩ := hB
  obtain ⟨c, hc, -⟩ := h2 k m
  refine ⟨⌈|y.re| * c⌉₊, tw_cont hb y hF, C * Real.exp ⌈|y.re| * c⌉₊, fun g => ?_⟩
  set r := ⌈|y.re| * c⌉₊ with hr
  have hr' : |y.re| * c ≤ r := Nat.le_ceil _
  have h1 : 1 ≤ hh g := ((ht k m).one g).1
  have hL : 0 ≤ Real.log (hh g) := Real.log_nonneg h1
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC g)
  have e1 : ‖exp (y * lnd g)‖ = Real.exp (y.re * lnd g) := by
    rw [Complex.norm_exp]; simp
  have e2 : y.re * lnd g ≤ r * (1 + Real.log (hh g)) := calc
    y.re * lnd g ≤ |y.re * lnd g| := le_abs_self _
    _ = |y.re| * |lnd g| := abs_mul _ _
    _ ≤ |y.re| * (c * (1 + Real.log (hh g))) := mul_le_mul_of_nonneg_left (hc g) (abs_nonneg _)
    _ = |y.re| * c * (1 + Real.log (hh g)) := by ring
    _ ≤ r * (1 + Real.log (hh g)) := mul_le_mul_of_nonneg_right hr' (by linarith)
  have e3 : Real.exp (r * (1 + Real.log (hh g))) = Real.exp r * hh g ^ r := by
    rw [mul_add, mul_one, Real.exp_add, Real.exp_nat_mul, Real.exp_log (by linarith)]
  show ‖F g * exp (y * lnd g)‖ ≤ _
  rw [norm_mul, e1, mul_assoc, ← e3]
  exact mul_le_mul (hC g) (Real.exp_le_exp.2 e2) (Real.exp_pos _).le hC0

theorem eventually_norm_pv_eq_one_of_md (hb : St_base) {M : (Ad k)ˣ} (hM : IsModulus₂ Set.univ M) : ∀ᶠ v in cofinite, ‖pv v M.val‖ = 1 := by
  filter_upwards [(hb.bas k).ae (M⁻¹).val] with v hv
  refine le_antisymm (hM.2.1 v) ?_
  have e : ‖pv v M.val‖ * ‖pv v (M⁻¹).val‖ = 1 := by
    rw [← norm_mul, ← map_mul, Units.mul_inv, map_one, norm_one]
  nlinarith [norm_nonneg (pv v M.val), norm_nonneg (pv v (M⁻¹).val)]

def ch (hl : IdeleLogNormProperties k) (m : ℕ) (c : ℂ) : (Ad k)ˣ →* ℂ where
  toFun z := exp (c * (m * ln z))
  map_one' := by rw [GeneralLinearForms.Proofs₂.CentralAverage.logNorm_one₂ hl]; simp
  map_mul' a b := by rw [hl.mul, ← Complex.exp_add]; push_cast; ring_nf

theorem ch_apply_eq_exp (hl : IdeleLogNormProperties k) (m : ℕ) (c : ℂ) (z : (Ad k)ˣ) : ch hl m c z = exp (c * (m * ln z)) := rfl

theorem isChar_mul_ch_mul_ch_neg_re (hl : IdeleLogNormProperties k) (m : ℕ) (y : ℂ) {η : (Ad k)ˣ →* ℂ} (h : IsChar η) :
    IsChar (η * ch hl m y * ch hl m (-(y.re : ℂ))) := by
  have hc : ∀ c : ℂ, Continuous (ch hl m c) := fun c =>
    continuous_exp.comp (continuous_const.mul (continuous_const.mul (continuous_ofReal.comp hl.cont)))
  refine ⟨(h.cont.mul (hc _)).mul (hc _), fun z => ?_, fun x => ?_⟩
  · simp only [MonoidHom.mul_apply, ch_apply_eq_exp, norm_mul, h.abs, Complex.norm_exp, one_mul]
    rw [← Real.exp_add]; simp
  · simp only [MonoidHom.mul_apply, ch_apply_eq_exp, h.triv, hl.rat]; simp

theorem fin_span {E E' : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup E'] [Module ℂ E'] (A : Set E) (P : Submodule ℂ E)
    (hA : A ⊆ P) (L : P →ₗ[ℂ] E') (hf : FiniteDimensional ℂ (Submodule.span ℂ A)) (B : Set E')
    (hB : ∀ b ∈ B, ∃ a, ∃ h : a ∈ A, b = L ⟨a, hA h⟩) : FiniteDimensional ℂ (Submodule.span ℂ B) := by
  have hle : Submodule.span ℂ A ≤ P := Submodule.span_le.2 hA
  have : Submodule.span ℂ B ≤ LinearMap.range (L ∘ₗ Submodule.inclusion hle) := by
    refine Submodule.span_le.2 fun b hb => ?_
    obtain ⟨a, ha, rfl⟩ := hB b hb
    exact ⟨⟨a, Submodule.subset_span ha⟩, rfl⟩
  exact Submodule.finiteDimensional_of_le this

end GeneralLinearForms.GodementJacquet.SmoothedTwistedCuspForms
