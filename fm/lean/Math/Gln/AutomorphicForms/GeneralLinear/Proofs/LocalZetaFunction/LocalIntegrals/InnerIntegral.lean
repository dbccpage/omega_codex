import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.LocalIntegrals.FiniteTranslateSums

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalIntegralOneSide
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SpinorDefinitions

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

theorem Phi_lev [AdeleTopologyProperties k] (hb : AdeleComponentProperties k) {t : v.adicCompletion k} {φ : G k n → ℂ} (Lφ : HasLevelAlong v (finitePlaceEmbedding v) t φ) {χ : (Ad k)ˣ →* ℂ} {ζ : ℂ} (hζ : IsUnramifiedWithValueAt χ v ζ) :
    HasLevelAlong v (finitePlaceEmbedding v) t (fun g : G k n => TranslatedInnerProduct φ φ g * χ (GeneralLinearGroup.det g)) := by
  intro κ hκ g
  show TranslatedInnerProduct φ φ (g * finitePlaceEmbedding v κ) * χ (GeneralLinearGroup.det (g * finitePlaceEmbedding v κ)) = _
  rw [← pi_tr, show (fun g => φ (g * finitePlaceEmbedding v κ)) = φ from funext fun g => Lφ κ hκ g, map_mul, map_mul, chi_k hb hζ κ hκ.1, mul_one]

theorem innerIntegral_matrixCoefficient [TrivialFieldCondition k] [AdeleTopologyProperties k] (hb : AdeleComponentProperties k) (hc : St_cmp) (hfs : TruncatedOperatorFiniteSum) (hio : IntegralOperatorLevel) (hlev : LevelIffLocalLevel) (hpi : St_pi) (hsch : St_schur)
    (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (f : Form k) {φ : G k f.n → ℂ} {M : (Ad k)ˣ} (hφ : InCuspidalClass f φ) (hM : ‖pv v M.val‖ < 1) (hS : IsSimpleVector v M φ)
    (ω : (Ad k)ˣ → ℂ) (hω : ∀ z, ‖ω z‖ = 1) (hA : ∀ ψ ∈ spn {v} φ, Au ω ψ) (hP : TranslatedInnerProduct φ φ 1 ≠ 0) {χ : (Ad k)ˣ →* ℂ} {ζ : ℂ} (hζ : IsUnramifiedWithValueAt χ v ζ)
    {Ψ : Mx f.n (v.adicCompletion k) → ℂ} (hΨ : Ψ ∈ TsF (v.adicCompletion k) f.n) (hBi : IsCongruenceBiInvariant v (pv v M.val) Ψ) (e : ℤ) {y : G k f.n} (hy : y ∈ CongruenceSetAt v f.n (pv v M.val)) :
    LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e Ψ) (fun g : G k f.n => TranslatedInnerProduct φ φ g * χ (GeneralLinearGroup.det g)) y =
      χ (GeneralLinearGroup.det y) * ζ ^ e * (tc v μ Ψ φ e * TranslatedInnerProduct φ φ y / TranslatedInnerProduct φ φ 1) := by
  have C := hc k f.n
  have ht0 : pv v M.val ≠ 0 := (M.isUnit.map (pv v)).ne_zero
  have Lφ : HasLevelAlong v (finitePlaceEmbedding v) (pv v M.val) φ := (hlev k v f.n M φ).1 hS.1
  obtain ⟨m, hm1, hm2⟩ := hfs k v f.n μ (pv v M.val) e ht0 Ψ hΨ
  have T_eq : LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e Ψ) φ = ∑ z ∈ m.support, m z • fun g => φ (g * finitePlaceEmbedding v z) := funext fun g => by
    rw [hm2 _ _ φ Lφ g]; simp [Finsupp.sum, Finset.sum_apply]
  have TEM : LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e Ψ) φ ∈ LevelPartOfTranslateSpan v M φ :=
    ⟨T_eq ▸ sum_translate_mem_span_translates C φ m m.support, (hlev k v f.n M _).2 (hio k v f.n μ (pv v M.val) _ (finitePlaceEmbedding v) φ (restrictToDetValuation e Ψ) hM.le (cut_inv hb hBi e))⟩
  have sch := hsch k v f φ M hφ hM.le hS _ TEM φ ⟨self_mem_span_translates C φ, hS.1⟩ y hy
  have e1 : TranslatedInnerProduct (LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e Ψ) φ) φ y = ∑ z ∈ m.support, m z * TranslatedInnerProduct φ φ (y * finitePlaceEmbedding v z) := by
    rw [T_eq]; exact pi_sum hpi C f.pos ω hω φ hA m m.support y
  rw [hm2 _ _ _ (Phi_lev hb Lφ hζ) y, Finsupp.sum]
  have e2 : tc v μ Ψ φ e * TranslatedInnerProduct φ φ y / TranslatedInnerProduct φ φ 1 = ∑ z ∈ m.support, m z * TranslatedInnerProduct φ φ (y * finitePlaceEmbedding v z) := by
    rw [← e1, div_eq_iff hP, sch]; rfl
  rw [e2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [map_mul, map_mul, chi_j hζ z e (hm1 z hz)]
  ring

theorem inner [AdeleTopologyProperties k] (C : AdelicGLComponentProperties k n) (hc : St_cmp) (hl : AllIdeleLogNormProperties) (μ : Measure (v.adicCompletion k)) {t : v.adicCompletion k} (Φ Γ : G k n → ℂ) (hΓ : ∀ y x, Γ (y * finitePlaceEmbedding v x) = Γ y) (w : ℂ)
    {Ψ : Mx n (v.adicCompletion k) → ℂ} (hBi : IsCongruenceBiInvariant v t Ψ) {y : G k n} (hy : y ∈ CongruenceSetAt v n t) :
    ∫ x, ex0 (fun z => Ψ (gv v (y * finitePlaceEmbedding v z)).val * Γ (y * finitePlaceEmbedding v z) * Φ (y * finitePlaceEmbedding v z) * exp (w * lnd (y * finitePlaceEmbedding v z))) x * ((‖(of x).det‖ ^ n)⁻¹ : ℝ) ∂muM μ n n =
      Γ y * exp (w * lnd y) * LocalGodementJacquetZeta μ (finitePlaceEmbedding v) Ψ Φ (w - (n - 1) / 2) y := by
  unfold LocalGodementJacquetZeta
  rw [← integral_const_mul]
  congr 1
  funext x
  unfold ex0
  split_ifs with h
  · have a1 : Ψ (gv v (y * finitePlaceEmbedding v h.unit)).val = Ψ x := by
      rw [map_mul, (C.jF v _).2.1, Units.val_mul, h.unit_spec]; exact (hBi _ hy x).1
    have hr : 0 < ‖(of x).det‖ := norm_pos_iff.2 ((Matrix.isUnit_iff_isUnit_det _).1 h).ne_zero
    have a2 : lnd (y * finitePlaceEmbedding v h.unit) = lnd y + Real.log ‖(of x).det‖ := by
      rw [GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds.logDet_mul₄ hl, GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds.logDet_localEmbed hc hl, h.unit_spec]
    have a3 : (((‖(of x).det‖ ^ n)⁻¹ : ℝ) : ℂ) = exp (-(n * (Real.log ‖(of x).det‖ : ℂ))) := by
      have : (‖(of x).det‖ ^ n)⁻¹ = Real.exp (-(n * Real.log ‖(of x).det‖)) := by
        rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hr]
      rw [this]; push_cast; rfl
    beta_reduce
    rw [a1, hΓ, a2, a3]
    have a4 : exp ((w - (n - 1) / 2 - (n + 1) / 2) * (Real.log ‖(of x).det‖ : ℂ)) = exp (w * (Real.log ‖(of x).det‖ : ℂ)) * exp (-(n * (Real.log ‖(of x).det‖ : ℂ))) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [a4]
    push_cast
    rw [mul_add, Complex.exp_add]
    ring
  · simp

end GeneralLinearForms.Proofs₂.LocalIntegralOneSide
