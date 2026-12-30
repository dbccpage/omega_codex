import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.RankinSelberg.EqualRankZetaIntegral
import Gln.AutomorphicForms.GeneralLinear.Proofs.ForcedZeros.RankinSelberg.Part01
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.TestFunctions.GaugeVectors

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RankinSelbergEisensteinIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.Proofs₂.L_c69

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ}

theorem co_smul {c : k} (C1 : CoefficientOperatorProperties k n c) (p : ℕ) (z : ℂ) (w : AdelicBoundedContinuous k n) (g : G k n) : co c p (⇑(z • w)) g = z * co c p w g := by
  obtain ⟨L, -, hL⟩ := C1.clm p
  rw [← hL, ← hL, map_smul]; rfl

theorem aW_eq_mul_aW_one (w : AdelicBoundedContinuous k n) (r : (Fin n → EE k) → ℂ) (P : (Fin n → Ad k) → Prop) (p : ℕ) (g : G k n) :
    cutoffCoefficient le_rfl w r P p g = r (pinf ∘ lastRow₄ g) * cutoffCoefficient le_rfl w (fun _ => 1) P p g := by
  unfold cutoffCoefficient; split_ifs <;> simp

def CutoffVectorFunction (T : AdelicBoundedContinuous k n →L[ℂ] AdelicBoundedContinuous k n) (v : AdelicBoundedContinuous k n) (r : (Fin n → EE k) → ℂ) (Mc : (Ad k)ˣ) (x : Fin n → Ad k) : AdelicBoundedContinuous k n :=
  if cut Mc x then T (r (pinf ∘ x) • v) else 0

theorem co_Ph_eq_aW (hm : St_mat) (C1 : CoefficientOperatorProperties k n 1) (T : AdelicBoundedContinuous k n →L[ℂ] AdelicBoundedContinuous k n) (v : AdelicBoundedContinuous k n) (r : (Fin n → EE k) → ℂ) (Mc : (Ad k)ˣ) (p : ℕ) (g : G k n) :
    co 1 p (CutoffVectorFunction T v r Mc (lastRow₄ g)) g = cutoffCoefficient le_rfl (T v) r (cut Mc) p g := by
  unfold cutoffCoefficient CutoffVectorFunction
  rw [(hm _ n).reductionTheoryField1.1]
  split_ifs
  · rw [map_smul, co_smul C1]
  · rw [EqualRankTestFamily.co_zero C1]; rfl

theorem continuous_Ph_level (hb : AdeleComponentProperties k) (T : AdelicBoundedContinuous k n →L[ℂ] AdelicBoundedContinuous k n) (v : AdelicBoundedContinuous k n) (r : (Fin n → EE k) → ℂ) (hr : Continuous r) (Mc : (Ad k)ˣ) :
    Continuous (CutoffVectorFunction T v r Mc) := by
  have hc0 := EqualRankTestFamily.cut_clopen (n := n) hb Mc
  refine continuous_if (fun a ha' => by rw [hc0.frontier_eq] at ha'; exact absurd ha' (Set.notMem_empty a)) ?_ continuousOn_const
  exact (T.continuous.comp ((hr.comp (continuous_pi fun i => hb.cont.1.comp (continuous_apply i))).smul continuous_const)).continuousOn

theorem le1 {M M₁ : (Ad k)ˣ} (h : IsIntegralAdele₂ (M * M₁⁻¹).val) (u : Pl k) : ‖pv u M.val‖ ≤ ‖pv u M₁.val‖ := by
  have a := h u
  rw [Units.val_mul, map_mul, norm_mul] at a
  calc ‖pv u M.val‖ = ‖pv u M.val‖ * (‖pv u (M₁⁻¹).val‖ * ‖pv u M₁.val‖) := by rw [TestFunctionGauge.norm_localPart_inv_mul_norm, mul_one]
    _ = ‖pv u M.val‖ * ‖pv u (M₁⁻¹).val‖ * ‖pv u M₁.val‖ := by ring
    _ ≤ 1 * ‖pv u M₁.val‖ := mul_le_mul_of_nonneg_right a (norm_nonneg _)
    _ = _ := one_mul _

theorem le2 {S : Set (Pl k)} {M : (Ad k)ˣ} (h : IsModulus₂ S M) {e : ℕ} (he : 0 < e) (u : Pl k) : ‖pv u (M ^ e).val‖ ≤ ‖pv u M.val‖ := by
  rw [Units.val_pow_eq_pow_val, map_pow, norm_pow]
  exact pow_le_of_le_one (norm_nonneg _) (h.2.1 u) he.ne'

theorem operator_apply_smooth_and_level_pow (hfmT : TranslateMeanProperties) (hc : AdelicGLComponentProperties k n) (hrt : RightTranslationProperties k n) (X : Dat k k) (S : Finset (Pl k)) (M₁ M : (Ad k)ˣ) (e l : ℕ) (T : AdelicBoundedContinuous k n →L[ℂ] AdelicBoundedContinuous k n)
    (P : (Fin n → Ad k) → Prop) (st : RamifiedCutoffData X le_rfl S M₁ M e l T P) (η : (Ad k)ˣ →* ℂ) (A : Sys k) (v : AdelicBoundedContinuous k n) (hin : In η S A v) (hs : IsSmoothVector₃ v)
    (hl : Lev Set.univ M₁ v) : In η S A (T v) ∧ IsSmoothVector₃ (T v) ∧ Lev Set.univ (M ^ e) (T v) := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := hfmT k k n X.toExt S (M ^ e) T st.kf.1
  have kf2 := st.kf.2 v hin.1.1
  rw [placesOver_self₂, unitsMap_eq_id X.toExt st.id] at kf2
  rw [placesOver_self₂] at f5
  simp only [MonoidHom.id_apply] at kf2
  have L1 : Lev (S : Set (Pl k)) M v := fun y g hy => hl y g (TestFunctionGauge.near_mono hy (Set.subset_univ _) (le1 st.le))
  refine ⟨f5 η A v (fun u hu => (hin.2.2 u hu).1) hin, (f4 v hs).1, hc.lev Set.univ _ _ (T v).continuous fun u _ => ?_⟩
  by_cases hu : u ∈ (S : Set (Pl k))
  · exact fun y g hy => (kf2 L1).1 y g (TestFunctionGauge.near_mono hy (by rintro _ rfl; exact hu) fun _ => le_rfl)
  · intro y g hy
    have hoff : Off (S : Set (Pl k)) y := fun w hw => hy.2.1 w (by rw [placesOver_self₂] at hw; rintro rfl; exact hu hw)
    have e1 : RightTranslationOperator₂ y v = v := by
      ext g'
      rw [hrt.app]
      exact hl y g' (TestFunctionGauge.near_mono hy (Set.subset_univ _) fun w => (le2 st.md st.epos w).trans (le1 st.le w))
    have e2 : RightTranslationOperator₂ y (T v) = T v := by
      have := congrArg (fun L : AdelicBoundedContinuous k n →L[ℂ] AdelicBoundedContinuous k n => L v) (f3 y hoff)
      simp only [ContinuousLinearMap.mul_apply] at this
      rw [← this, e1]
    rw [← hrt.app, e2]

end GeneralLinearForms.Proofs₂.RankinSelbergEisensteinIntegral
