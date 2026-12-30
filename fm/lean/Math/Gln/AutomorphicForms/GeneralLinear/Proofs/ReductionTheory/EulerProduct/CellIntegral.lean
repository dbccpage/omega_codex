import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.EulerProduct.IwasawaCells

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.EulerProductOnePlace
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem cell_integral_lemma (hb : AdeleComponentProperties k) (v : Pl k) (u : (v.adicCompletion k)ˣ) :
    ∃ a : (Ad k)ˣ, pinf a.val = 1 ∧ pv v a.val = u.val ∧ ∀ w ≠ v, pv w a.val = 1 := by
  have key : ∀ u u' : v.adicCompletion k, u * u' = 1 → (1 + ev v (u - 1)) * (1 + ev v (u' - 1)) = 1 := by
    intro u u' h
    refine hb.ext _ _ ?_ fun w => ?_
    · simp [(hb.ev v _).1]
    · by_cases hw : w = v
      · subst hw; simp [(hb.ev w _).2.1, h]
      · simp [(hb.ev v _).2.2 w hw]
  refine ⟨⟨1 + ev v (u.val - 1), 1 + ev v (u.inv - 1), key _ _ u.val_inv, key _ _ u.inv_val⟩, ?_, ?_, fun w hw => ?_⟩
  · simp [(hb.ev v _).1]
  · simp [(hb.ev v _).2.1]
  · simp [(hb.ev v _).2.2 w hw]

theorem tor (hm : St_mat) (hb : AdeleComponentProperties k) (hl : IdeleLogNormProperties k) (hc : AdelicGLComponentProperties k n) (v : Pl k) (ϖ : (v.adicCompletion k)ˣ) (hϖ : Unif v ϖ)
    (l : Fin n → ℤ) : ∃ t : Fin n → (Ad k)ˣ, dg t = finitePlaceEmbedding v (dg (wt v ϖ l)) ∧ ∀ i, ln (t i) = -(l i : ℝ) * Real.log (q v) := by
  choose t h1 h2 h3 using fun i => cell_integral_lemma hb v (wt v ϖ l i)
  refine ⟨t, ?_, fun i => ?_⟩
  · refine hc.ext _ _ ?_ fun w => ?_
    · rw [(hc.jF v _).1]
      show GeneralLinearGroup.map pinf (dg t) = 1
      rw [((hm _ n).map _ pinf).2.2.1 t, ← diagonalGL_fun_one₂]
      congr 1; funext i; exact Units.ext (h1 i)
    · by_cases hw : w = v
      · subst hw
        rw [(hc.jF w _).2.1]
        show GeneralLinearGroup.map (pv w) (dg t) = _
        rw [((hm _ n).map _ (pv w)).2.2.1 t]
        congr 1; funext i; exact Units.ext (h2 i)
      · rw [(hc.jF v _).2.2 w hw]
        show GeneralLinearGroup.map (pv w) (dg t) = 1
        rw [((hm _ n).map _ (pv w)).2.2.1 t, ← diagonalGL_fun_one₂]
        congr 1; funext i; exact Units.ext (h3 i w hw)
  · rw [hl.fin (t i) {v} (h1 i) (fun w hw => by rw [h3 i w (by simpa using hw)]; exact norm_one), Finset.sum_singleton, h2 i]
    have : ‖((wt v ϖ l i : (v.adicCompletion k)ˣ) : v.adicCompletion k)‖ = q v ^ (-(l i)) := by
      rw [← (hb.nrm v _).2.1 (l i)]
      simp only [wt, Units.val_zpow_eq_zpow_val, map_zpow₀]
      rw [show Valued.v ϖ.val = WithZero.exp (-1 : ℤ) from hϖ, ← WithZero.exp_zsmul]
      simp
    rw [this, Real.log_zpow]; push_cast; ring

variable [AdeleTopologyProperties k]

theorem shiftL (hm : St_mat) (hmod : St_mod) (hb : AdeleComponentProperties k) (hl : IdeleLogNormProperties k) (hc : AdelicGLComponentProperties k n) (v : Pl k) (hq : 0 < q v)
    (ϖ : (v.adicCompletion k)ˣ) (hϖ : Unif v ϖ) (l : Fin n → ℤ) (f : G k n → ℝ≥0∞) (hf : Measurable f) (hz : IsInvariantUnipotentTrivialColumns 0 f) :
    ∫⁻ g, f g ∂qm k n 0 = ENNReal.ofReal (q v ^ twoRhoPairing l) * ∫⁻ g, f (finitePlaceEmbedding v (dg (wt v ϖ l)) * g) ∂qm k n 0 := by
  obtain ⟨t, ht, hln⟩ := tor hm hb hl hc v ϖ hϖ l
  have := (hmod k n).1 f t hf hz
  rw [ht] at this
  have e : Real.exp (∑ i : Fin n, ((n : ℝ) - 1 - 2 * i.val) * ln (t i)) = (q v ^ twoRhoPairing l)⁻¹ := by
    have : ∑ i : Fin n, ((n : ℝ) - 1 - 2 * i.val) * ln (t i) = ((-twoRhoPairing l : ℤ) : ℝ) * Real.log (q v) := by
      simp only [hln, twoRhoPairing]; push_cast; rw [← Finset.sum_neg_distrib, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, mul_comm, Real.exp_mul, Real.exp_log hq, Real.rpow_intCast, _root_.zpow_neg]
  rw [this, e, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity)]
  simp

theorem pieceL (hi : LocalIwasawaDecomposition₃) (hm : St_mat) (hmod : St_mod) (hb : AdeleComponentProperties k) (hl : IdeleLogNormProperties k) (hc : AdelicGLComponentProperties k n) (v : Pl k) (hq : 0 < q v)
    (ϖ : (v.adicCompletion k)ˣ) (hϖ : Unif v ϖ) (l : Fin n → ℤ) (f : G k n → ℝ≥0∞) (hf : Measurable f) (hz : IsInvariantUnipotentTrivialColumns 0 f) :
    ∫⁻ g in P v ϖ l, f g ∂qm k n 0 =
      ENNReal.ofReal (q v ^ twoRhoPairing l) * ∫⁻ g in {g | NK v g}, f (finitePlaceEmbedding v (dg (wt v ϖ l)) * g) ∂qm k n 0 := by
  have mP := (P_clopen hi hb hc v ϖ hϖ l).2.measurableSet
  have mN : MeasurableSet {g : G k n | NK v g} := by rw [← P_zero hm v ϖ]; exact (P_clopen hi hb hc v ϖ hϖ 0).2.measurableSet
  rw [← lintegral_indicator mP, ← lintegral_indicator mN,
    shiftL hm hmod hb hl hc v hq ϖ hϖ l _ (hf.indicator mP) ?_]
  · congr 1
    refine lintegral_congr fun g => ?_
    by_cases h : NK v g
    · rw [Set.indicator_of_mem ((P_shift hm hc v ϖ l g).2 h), Set.indicator_of_mem (show g ∈ {g | NK v g} from h)]
    · rw [Set.indicator_of_notMem (fun h' => h ((P_shift hm hc v ϖ l g).1 h')),
        Set.indicator_of_notMem (show g ∉ {g | NK v g} from h)]
  · intro y g hy
    by_cases h : g ∈ P v ϖ l
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((P_left hm v ϖ l y g hy).2 h), hz y g hy]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun h' => h ((P_left hm v ϖ l y g hy).1 h'))]

end GeneralLinearForms.Proofs₂.EulerProductOnePlace
