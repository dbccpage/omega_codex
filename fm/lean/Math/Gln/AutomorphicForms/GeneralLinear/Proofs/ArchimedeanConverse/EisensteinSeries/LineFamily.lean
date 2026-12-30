import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.EisensteinSeries.TranslationStability

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.LineFamily₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.HolomorphicMeanGluing
open GeneralLinearForms.Proofs₂.EisensteinSections (gaugeCondition_const_mul gaugeCondition_congr)

theorem main : NumberFieldPlaces.St_q1 → SymmetricFunctions.St_cos → AdelicAnalysis.St_bas → AdelicAnalysis.St_box → AdelicAnalysis.St_cmp → AdelicAnalysis.AllIdeleLogNormProperties → AdelicAnalysis.St_psi → AdelicAnalysis.St_avg → ReductionTheory.St_mat → MirabolicExpansion.St_co1 → GodementJacquet.St_ht → EisensteinSums.MirabolicCoefficientProperties → EisensteinSums.ArchimedeanHaarUnimodular → EisensteinSums.St_kern → EisensteinSums.CutoffDataExists → EisensteinSums.St_sh → EisensteinSums.ArchimedeanKernelConvolution → EisensteinSums.CutoffVectorFiniteExpansion₂ → EisensteinSums.CutoffVectorFiniteExpansion → EisensteinSums.St_dens → ArchimedeanRankinSelberg.WeakEquationPermTranslateInvariance → GodementJacquetEquationOfIntegral → EisensteinGodementJacquetEquation := by
  intro _ hcos _ _ hc _ _ _ _ _ hht _ hH hK hCD hSh hcv h4 h4F hd hP hC k _ _ _ _ A m l S a b β₁ β₂ ω ω' M ε₀ Wf Wf' R C r E E' cc cc' hS hU hR hM hab W1 W2 L1 L2 Q1 Q2
  set c : k := 1 with hc1
  have c0 : c ≠ 0 := hU.1
  have R0 : (0 : ℝ) < R := by exact_mod_cast hR
  obtain ⟨ν, hν⟩ := (hH k (m + 1)).1
  have := hν
  obtain ⟨ε₁, p1, q1, n1⟩ := near_one (Wf 0) W1.pos (half_pos (norm_pos_iff.2 W1.ne)) (W1.cont 0)
  obtain ⟨ε₂, p2, q2, n2⟩ := near_one (Wf' 0) W2.pos (half_pos (norm_pos_iff.2 W2.ne)) (W2.cont 0)
  set ε : ℝ := min (min ε₁ ε₂) (1 / 2) with hε
  have εp : 0 < ε := lt_min (lt_min p1 p2) (by norm_num)
  have e1 : ε ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
  have e2 : ε ≤ ε₂ := (min_le_left _ _).trans (min_le_right _ _)
  have eh : ε ≤ 1 / 2 := min_le_right _ _
  have e0 : ε ≤ ε₀ := e1.trans q1
  obtain ⟨β, κ, ak, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11⟩ := hK k m c r ε ν c0 εp
  have KD : ArchimedeanKernelData c r ε ν β κ ak := ⟨k1, k2, k3, k4, ⟨k5, k6⟩, k7, k8, k9, k10, k11⟩
  obtain ⟨d1, b1, z1⟩ := weightedMean_differentiable_bounded_ne_zero KD W1 e0 fun t ht => n1 t (ht.trans e1)
  obtain ⟨d2, b2, z2⟩ := weightedMean_differentiable_bounded_ne_zero KD W2 e0 fun t ht => n2 t (ht.trans e2)
  obtain ⟨μ, M', U, CD⟩ := hCD k (m + 1) c S M 0 m c0 (Nat.zero_le _) (Nat.lt_succ_self m) hS hM
  obtain ⟨Sh, shE, sh1, shD, shF⟩ := hSh k (m + 1) c S a b hU hab
  obtain ⟨B1, hB1⟩ := b1 R
  obtain ⟨B2, hB2⟩ := b2 R
  have a1 : ∀ z : ℂ, z.re = R → |z.re| ≤ R := fun z hz => by rw [hz, abs_of_pos R0]
  have a2 : ∀ z : ℂ, z.re = -(R : ℝ) → |z.re| ≤ R := fun z hz => by rw [hz, abs_neg, abs_of_pos R0]
  have P1 := line hc hcos (hht k (m + 1)) hcv (Nat.succ_pos m) L1 ν KD.kernelData₂ CD (fun z => wI ν β Wf' z / cc z) (2 * B2)
    fun z hz => sbd (hB2 z (a1 z hz)) (L1.cge z hz)
  have P2 := line hc hcos (hht k (m + 1)) hcv (Nat.succ_pos m) L2 ν KD.kernelData₂ CD (fun z => wI ν β Wf z / cc' z) (2 * B1)
    fun z hz => sbd (hB1 z (a2 z hz)) (L2.cge z hz)
  have V1 := fun (z : ℂ) (hz : z.re = R) => val2 (w' := wI ν β Wf' z) (L1.cge z hz) (vals h4 L1 ν c0 eh e0 KD CD sh1 shD shF z hz)
  have V2 := fun (z : ℂ) (hz : z.re = -(R : ℝ)) => val2 (w' := wI ν β Wf z) (L2.cge z hz) (vals h4 L2 ν c0 eh e0 KD CD sh1 shD shF z hz)
  set G1 : ℂ → G k (m + 1) → ℂ := fun z g => act μ (cvE ν κ (E z)) g * (wI ν β Wf' z / cc z) with hG1
  set G2 : ℂ → G k (m + 1) → ℂ := fun z g => act μ (cvE ν κ (E' z)) g * (wI ν β Wf z / cc' z) with hG2
  set D : Set (G k (m + 1)) := {g | ∃ γ x, IsTrivialAtInfinityAndOn S x ∧ g = rat γ * x} with hD
  refine ⟨gluing₂ R G1 G2, fun g z => if h : g ∈ D then wI ν β Wf z * wI ν β Wf' z * Ser c S ak U Sh h.choose_spec.choose z else 0,
    fun z => wI ν β Wf z * wI ν β Wf' z, D, ⟨glue (hht k (m + 1)) R0 P1 P2 CD.md (hd k (m + 1) S) (fun g hg => ?_)
    ⟨d1.mul d2, ⟨B1 * B2, fun z hz => ?_⟩, mul_ne_zero z1 z2, fun z hz => ?_⟩, fun z hz τ => ?_⟩⟩
  · obtain ⟨hx, hgx⟩ := hg.choose_spec.choose_spec
    set γ := hg.choose
    set x := hg.choose_spec.choose
    have eF : (fun z => if h : g ∈ D then wI ν β Wf z * wI ν β Wf' z * Ser c S ak U Sh h.choose_spec.choose z else 0) =
        fun z => wI ν β Wf z * wI ν β Wf' z * Ser c S ak U Sh x z := by
      funext z; rw [dif_pos hg]
    obtain ⟨sd, sb⟩ := ser_ent (h4F k m c S r ε ν β κ ak M μ M' U eh KD CD x hx) shD hx shE
    obtain ⟨B3, hB3⟩ := sb R
    have qs : IsUnipotentFromRow (m + 1) γ := fun i _ hi => absurd i.isLt (not_lt.2 hi)
    simp only [dif_pos hg]
    refine ⟨(d1.mul d2).mul sd, ⟨B1 * B2 * B3, fun z hz => ?_⟩, fun z hz => ?_⟩
    · rw [norm_mul, norm_mul]
      have h1 := hB1 z hz
      have h2 := hB2 z hz
      have h12 : ‖wI ν β Wf z‖ * ‖wI ν β Wf' z‖ ≤ B1 * B2 := mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
      exact mul_le_mul h12 (hB3 z hz) (norm_nonneg _) ((mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans h12)
    · rcases glue_eq_left_or_right_of_abs_re_eq R0 G1 G2 hz with ⟨h, e⟩ | ⟨h, e⟩ <;> rw [e]
      · rw [(congrArg (G1 z) hgx).trans (P1.inv z h γ x qs)]
        exact ((V1 z h).2 x hx).symm
      · rw [(congrArg (G2 z) hgx).trans (P2.inv z h γ x qs), mul_comm (wI ν β Wf z)]
        exact ((V2 z h).2 x hx).symm
  · rw [norm_mul]
    have h1 := hB1 z hz
    exact mul_le_mul h1 (hB2 z hz) (norm_nonneg _) ((norm_nonneg _).trans h1)
  · rcases glue_eq_left_or_right_of_abs_re_eq R0 G1 G2 hz with ⟨h, e⟩ | ⟨h, e⟩ <;> rw [e]
    · exact (V1 z h).1
    · rw [mul_comm (wI ν β Wf z)]
      exact (V2 z h).1
  · have : SigmaFinite ν := ((hH k (m + 1)).2 ν inferInstance).2.2
    obtain ⟨K₀, K₁, H⟩ := hcv k (m + 1) r ν κ (Nat.succ_pos m) KD.kernelData₂
    rcases glue_eq_left_or_right_of_abs_re_eq R0 G1 G2 hz with ⟨h, e⟩ | ⟨h, e⟩ <;> rw [e]
    · have H' := H (E z) C (L1.cont z h) (L1.le z h)
      exact gaugeCondition_congr volume _ _ (gaugeCondition_const_mul volume _ _ _ (gaugeClass_act (hht k (m + 1)) hP hC A τ _ μ H'.1 H'.2.1
        (gaugeClass_archConvolution hc hht hP hC A τ _ ν KD.kernelData₂ (L1.cont z h) (L1.le z h) (Q1 z h τ))) (wI ν β Wf' z / cc z)) fun g => mul_comm _ _
    · have H' := H (E' z) C (L2.cont z h) (L2.le z h)
      exact gaugeCondition_congr volume _ _ (gaugeCondition_const_mul volume _ _ _ (gaugeClass_act (hht k (m + 1)) hP hC A τ _ μ H'.1 H'.2.1
        (gaugeClass_archConvolution hc hht hP hC A τ _ ν KD.kernelData₂ (L2.cont z h) (L2.le z h) (Q2 z h τ))) (wI ν β Wf z / cc' z)) fun g => mul_comm _ _

end GeneralLinearForms.Proofs₂.LineFamily₂
