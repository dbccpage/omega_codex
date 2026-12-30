import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.TorusTerm
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.RankinSelbergHolomorphy.Integrability
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.EulerProduct.CellIntegral

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalTorusElements
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds GeneralLinearForms.Proofs₂.RankinSelbergEulerProduct₃ GeneralLinearForms.Proofs₂.EulerProductOnePlace

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem tor' (hm : St_mat) (hb : AdeleComponentProperties k) (hc : AdelicGLComponentProperties k n) (v : Pl k) (w : Fin n → (v.adicCompletion k)ˣ) :
    ∃ t : Fin n → (Ad k)ˣ, dg t = finitePlaceEmbedding v (dg w) := by
  choose t h1 h2 h3 using fun i => cell_integral_lemma hb v (w i)
  refine ⟨t, hc.ext _ _ ?_ fun u => ?_⟩
  · rw [(hc.jF v _).1]
    show GeneralLinearGroup.map pinf (dg t) = 1
    rw [((hm _ n).map _ pinf).2.2.1 t, ← diagonalGL_fun_one₂]
    congr 1; funext i; exact Units.ext (h1 i)
  · by_cases hw : u = v
    · subst hw
      rw [(hc.jF u _).2.1]
      show GeneralLinearGroup.map (pv u) (dg t) = _
      rw [((hm _ n).map _ (pv u)).2.2.1 t]
      congr 1; funext i; exact Units.ext (h2 i)
    · rw [(hc.jF v _).2.2 u hw]
      show GeneralLinearGroup.map (pv u) (dg t) = 1
      rw [((hm _ n).map _ (pv u)).2.2.1 t, ← diagonalGL_fun_one₂]
      congr 1; funext i; exact Units.ext (h3 i u hw)

theorem diagonalUnits_inv (hm : St_mat) {R : Type} [CommRing R] (t : Fin n → Rˣ) : dg t⁻¹ = (dg t)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← ((hm R n).dg.1 _ _), inv_mul_cancel]
  exact diagonalGL_fun_one₂

theorem main : AdelicBasicFactsHold → EisensteinSums.MirabolicCoefficientProperties → ConverseTheoremPreliminaries.St_L1 → WhittakerSummandGaugeDominated → TranslatedIntegrandIntegrable := by
  intro K hC hL1 hG k _ _ _ _ J c S a l F Θ aw ws g hg
  obtain ⟨hGg, hNE, -⟩ := hG k J c S a l F Θ aw ws g hg
  obtain ⟨σ₀, hσ⟩ := hL1 k (J + 1) (RestrictedWhittakerTranslate c F g) hGg
  refine ⟨σ₀ + 1 / 2, fun φ u ϖ lam s hφc hφb hφi hs f hf => ?_⟩
  obtain ⟨C, hC'⟩ := hφb
  have hs1 : s.re - 1 / 2 ≥ σ₀ := by linarith
  obtain ⟨hc, hI⟩ := integrable_mul_whittakerCoeff_mul_exp_logDet K hC c (RestrictedWhittakerTranslate c F g) hGg.1 (BoundedContinuousFunction.ofNormedAddCommGroup φ hφc C hC') hφi s
    (hσ _ hs1 _)
  have hB := unipotent_invariant_mul_whittakerCoeff K hC c (RestrictedWhittakerTranslate c F g) hNE φ hφc hφi
  have hcoe : ⇑(BoundedContinuousFunction.ofNormedAddCommGroup φ hφc C hC') = φ := rfl
  rw [hcoe] at hc hI
  set f₀ : G k (J + 1) → ℂ := fun h => RestrictedWhittakerTranslate c F g h * co (-c) 0 φ h * exp ((s - 1 / 2) * lnd h) with hf₀
  have hZ : IsInvariantUnipotentTrivialColumns 0 f₀ := by
    intro y h hy
    have e : RestrictedWhittakerTranslate c F g (y * h) * co (-c) 0 φ (y * h) = RestrictedWhittakerTranslate c F g h * co (-c) 0 φ h := hB y h hy
    show RestrictedWhittakerTranslate c F g (y * h) * co (-c) 0 φ (y * h) * exp ((s - 1 / 2) * lnd (y * h)) = _
    rw [logDet_mul₄ K.ln, logDet_eq_zero_of_unipotent K y hy.1, zero_add, e]
  obtain ⟨t, ht⟩ := tor' K.mat (K.bas k) (K.cmp k (J + 1)) u fun j => ϖ ^ lam j
  have hff : f = fun h => f₀ (dg t * h) := by rw [hf, ht]
  have hcf : Continuous f := by rw [hff]; exact hc.comp (continuous_const.mul continuous_id)
  refine ⟨hcf, ?_, hcf.aestronglyMeasurable, ?_⟩
  · intro y h hy
    rw [hff]
    show f₀ (dg t * (y * h)) = f₀ (dg t * h)
    have e : dg t * (y * h) = ((dg t⁻¹)⁻¹ * y * dg t⁻¹) * (dg t * h) := by rw [diagonalUnits_inv K.mat]; group
    rw [e, hZ _ _ ((K.mat (Ad k) (J + 1)).dg.2.2.2 0 t⁻¹ y hy)]
  · rw [hasFiniteIntegral_iff_enorm, hff]
    have := (K.mod k (J + 1)).1 (fun h => ‖f₀ h‖ₑ) t hc.measurable.enorm (fun y h hy => by
      show ‖f₀ (y * h)‖ₑ = ‖f₀ h‖ₑ
      rw [hZ y h hy])
    rw [this]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hI.2

end GeneralLinearForms.Proofs₂.LocalTorusElements
