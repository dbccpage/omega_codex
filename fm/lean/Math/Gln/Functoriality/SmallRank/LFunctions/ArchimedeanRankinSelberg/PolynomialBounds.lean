import Gln.Functoriality.SmallRank.LFunctions.ArchimedeanRankinSelberg.ThreeCircles
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.GaugeTranslation
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.LocalIntegrands
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.SphericalFunctions
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.PolynomialGrowth
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.IsotypicModules
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.IwasawaIntegral
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.JacquetIntegralsInCone
import Gln.Functoriality.SmallRank.RealGroups.JacquetIntegrals.ArchimedeanHeight
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal Matrix.Norms.Operator
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.I.OnePlacePolynomialBounds
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.GodementSections
open SymplecticTransfer (rt)
variable {n : ℕ}
def HasLocalPolynomialGrowth (φ : Fn n) : Prop := ∃ (C : ℝ) (r : ℕ), 0 ≤ C ∧ ∀ g, ‖φ g‖ ≤ C * hM g ^ r
def S1 (g : Gc n) : ℝ := ∑ i, ∑ j, ‖g.val i j‖
theorem S1_nn (g : Gc n) : 0 ≤ S1 g := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
theorem hM_eq (g : Gc n) : hM g = 1 + S1 g + S1 g⁻¹ := rfl
theorem hM_ge (g : Gc n) : 1 ≤ hM g := by
  rw [hM_eq]; linarith [S1_nn g, S1_nn g⁻¹]
theorem hM_pos (g : Gc n) : 0 < hM g := lt_of_lt_of_le one_pos (hM_ge g)
theorem S1_mul (g x : Gc n) : S1 (g * x) ≤ S1 g * S1 x := by
  have hB : ∀ k, ∑ j, ‖x.val k j‖ ≤ S1 x := fun k => Finset.single_le_sum (f := fun k => ∑ j, ‖x.val k j‖)
    (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ k)
  show ∑ i, ∑ j, ‖(g * x).val i j‖ ≤ (∑ i, ∑ k, ‖g.val i k‖) * S1 x
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_mul]
  calc ∑ j, ‖(g * x).val i j‖ ≤ ∑ j, ∑ k, ‖g.val i k‖ * ‖x.val k j‖ := Finset.sum_le_sum fun j _ => by
        rw [Units.val_mul, Matrix.mul_apply]; exact (norm_sum_le _ _).trans_eq (by simp)
    _ = ∑ k, ‖g.val i k‖ * ∑ j, ‖x.val k j‖ := by rw [Finset.sum_comm]; simp only [Finset.mul_sum]
    _ ≤ _ := Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hB k) (norm_nonneg _)
theorem matrixHeight_mul_le (g x : Gc n) : hM (g * x) ≤ hM g * hM x := by
  have a := S1_mul g x
  have b := S1_mul x⁻¹ g⁻¹
  rw [← _root_.mul_inv_rev] at b
  simp only [hM_eq]
  nlinarith [S1_nn g, S1_nn x, S1_nn g⁻¹, S1_nn x⁻¹, mul_nonneg (S1_nn g) (S1_nn x⁻¹), mul_nonneg (S1_nn g⁻¹) (S1_nn x), mul_nonneg (S1_nn g) (S1_nn x), mul_nonneg (S1_nn g⁻¹) (S1_nn x⁻¹)]
theorem continuous_matrixHeight₂ : Continuous (hM : Gc n → ℝ) := by
  have e : ∀ i j, Continuous fun g : Gc n => g.val i j := fun i j => (continuous_id.matrix_elem i j).comp Units.continuous_val
  have e' : ∀ i j, Continuous fun g : Gc n => (g⁻¹).val i j := fun i j => (e i j).comp continuous_inv
  unfold hM
  exact (continuous_const.add (continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ => (e i j).norm)).add
    (continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ => (e' i j).norm)
theorem op_le (x : Matrix (Fin n) (Fin n) ℂ) : ‖x‖ ≤ ∑ i, ∑ j, ‖x i j‖ := by
  rw [Matrix.linfty_opNorm_def]
  have h : (Finset.univ.sup fun i => ∑ j, ‖x i j‖₊) ≤ ∑ i, ∑ j, ‖x i j‖₊ :=
    Finset.sup_le fun i _ => Finset.single_le_sum (f := fun i => ∑ j, ‖x i j‖₊) (fun _ _ => by positivity) (Finset.mem_univ i)
  simpa only [NNReal.coe_sum, coe_nnnorm] using NNReal.coe_le_coe.2 h
theorem one_add_norm_add_norm_inv_le_matrixHeight (x : Gc n) : 1 + ‖x.val‖ + ‖(x⁻¹).val‖ ≤ hM x := by
  have := op_le x.val
  have := op_le (x⁻¹).val
  unfold hM; linarith
theorem HasLocalPolynomialGrowth.mul_r {φ : Fn n} (h : HasLocalPolynomialGrowth φ) : ∃ (C : ℝ) (r : ℕ), 0 ≤ C ∧ ∀ g x : Gc n, ‖φ (g * x)‖ ≤ C * hM g ^ r * hM x ^ r := by
  obtain ⟨C, r, c0, hb⟩ := h
  refine ⟨C, r, c0, fun g x => (hb _).trans ?_⟩
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hM_pos _).le (matrixHeight_mul_le g x) r) c0
theorem exists_gg_le_mul_hM_pow (hG : GT2) {β : ℝ} (hβ : 0 ≤ β) (N : ℕ) : ∃ (C : ℝ) (r : ℕ), 0 ≤ C ∧ ∀ g : Gc n, gg β N g ≤ C * hM g ^ r := by
  obtain ⟨C, r, h⟩ := hG.1 n β N hβ
  refine ⟨|C * gg β N (1 : Gc n)|, r, abs_nonneg _, fun g => ?_⟩
  have h1 := h 1 g
  rw [one_mul] at h1
  calc _ ≤ _ := h1
    _ = C * gg β N (1 : Gc n) * hM g ^ r := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg (hM_pos g).le r)
theorem whittakerGauge_nonneg (β : ℝ) (N : ℕ) (g : Gc n) : 0 ≤ gg β N g := by
  have d0 : ∀ a, 0 ≤ dI g a := fun a => norm_nonneg _
  unfold gg
  refine mul_nonneg (Finset.prod_nonneg fun a _ => mul_nonneg (Real.rpow_nonneg (d0 a) _)
    (Real.rpow_nonneg (le_max_of_le_left (d0 a)) _)) (Finset.prod_nonneg fun p _ => inv_nonneg.2 (pow_nonneg ?_ _))
  have := div_nonneg (d0 p.1.1) (d0 p.1.2)
  linarith
theorem bnd_of_wh (hG : GT2) {b α} (hα : 0 ≤ α) {W : Fn n} (h : WhittakerWithSharpGauge b α W) : HasLocalPolynomialGrowth W := by
  obtain ⟨C, hC⟩ := h.bd 1 one_pos 0
  obtain ⟨D, r, d0, hD⟩ := exists_gg_le_mul_hM_pow (n := n) hG (β := α + 1) (by linarith) 0
  refine ⟨|C| * D, r, by positivity, fun g => (hC g).trans ?_⟩
  calc C * gg (α + 1) 0 g ≤ |C| * gg (α + 1) 0 g := mul_le_mul_of_nonneg_right (le_abs_self _) (whittakerGauge_nonneg _ _ _)
    _ ≤ |C| * (D * hM g ^ r) := mul_le_mul_of_nonneg_left (hD g) (abs_nonneg _)
    _ = _ := by ring
theorem bnd_of_lsec {l μ} {f : Fn n} (h : IsLowerBorelSection (chs l μ n) f) : HasLocalPolynomialGrowth f := by
  let J : Gc n := SymplecticTransfer.Jn n ℂ
  let χ : Fin n → ℂ → ℂ := fun a => chs l μ n a.rev
  have h' : IsLowerBorelSection (fun a => χ a.rev) f := by
    have : (fun a : Fin n => χ a.rev) = chs l μ n := funext fun a => by simp [χ]
    rw [this]; exact h
  have e : Eqv χ fun g => f (J * g) := fun b g hb => ArchimedeanWhittakerTheory.ArchimedeanLocalIntegrands.imageSectionToRestrict_of h' b g hb
  let ν : Fin n → ℝ := fun a => (μ a.rev).re
  have nm : LocalHarmonicAnalysis.Lr.L.HasRealExponents χ ν := fun a x hx => by
    have : dk ℂ = 2 := Complex.finrank_real_complex
    simp only [χ, chs, ν, this]
    rw [Z.chC_norm _ _ hx]; norm_num
  have cK : Continuous fun k : MaximalCompactGL ℂ n => f (J * k.1) :=
    h.1.comp (continuous_const.mul continuous_subtype_val)
  obtain ⟨B, hB⟩ := (isCompact_univ (X := MaximalCompactGL ℂ n)).exists_bound_of_continuousOn cK.continuousOn
  have B0 : 0 ≤ B := (norm_nonneg _).trans (hB 1 (mem_univ _))
  obtain ⟨C, r, c0, hC⟩ := ArchimedeanWhittakerTheory.dec.localGauge_le_polynomial (𝕜 := ℂ) ν
  have b1 : ∀ g, ‖f (J * g)‖ ≤ B * (C * hM g ^ r) := fun g => by
    refine (LocalHarmonicAnalysis.Lr.L.norm_le_mul_ph_of_eqv ext nm e (B := B) (fun k hk => hB ⟨k, hk⟩ (mem_univ _)) g).trans
      (mul_le_mul_of_nonneg_left ((hC g).trans (mul_le_mul_of_nonneg_left ?_ c0)) B0)
    exact pow_le_pow_left₀ (by positivity) (one_add_norm_add_norm_inv_le_matrixHeight g) r
  refine ⟨B * C * hM J⁻¹ ^ r, r, by have := hM_pos J⁻¹; positivity, fun x => ?_⟩
  have := b1 (J⁻¹ * x)
  rw [mul_inv_cancel_left] at this
  refine this.trans ?_
  have p : hM (J⁻¹ * x) ^ r ≤ hM J⁻¹ ^ r * hM x ^ r := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (hM_pos _).le (matrixHeight_mul_le _ _) r
  calc B * (C * hM (J⁻¹ * x) ^ r) ≤ B * (C * (hM J⁻¹ ^ r * hM x ^ r)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left p c0) B0
    _ = _ := by ring
end CyclicBaseChange.I.OnePlacePolynomialBounds
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.I.OnePlacePolynomialBounds
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.GodementSections
open SymplecticTransfer (rt)
variable {n : ℕ} {X : Type} [MeasurableSpace X] {ν : Measure X} [SFinite ν]
theorem cont_k {ξ : X → Gc n} {κ : X → ℂ} (hm : AEStronglyMeasurable κ ν)
    (hκ : ∀ r : ℕ, Integrable (fun x => ‖κ x‖ * hM (ξ x) ^ r) ν) (hξ : Measurable ξ) {φ : Fn n} (hc : Continuous φ) (hb : HasLocalPolynomialGrowth φ) :
    Continuous fun y => ∫ x, κ x * φ (y * ξ x) ∂ν := by
  obtain ⟨C, r, c0, h⟩ := hb.mul_r
  refine continuous_iff_continuousAt.2 fun y0 => ?_
  have ev : ∀ᶠ y in 𝓝 y0, hM y ≤ hM y0 + 1 :=
    (continuous_matrixHeight₂.continuousAt.eventually (gt_mem_nhds (lt_add_one (hM y0)))).mono fun g h => h.le
  refine continuousAt_of_dominated (bound := fun x => C * (hM y0 + 1) ^ r * (‖κ x‖ * hM (ξ x) ^ r))
    (.of_forall fun y => hm.mul ((hc.comp (continuous_const.mul continuous_id)).measurable.comp hξ).aestronglyMeasurable) ?_
    ((hκ r).const_mul _) (.of_forall fun x => (continuous_const.mul (hc.comp (continuous_id.mul continuous_const))).continuousAt)
  filter_upwards [ev] with y hy
  refine .of_forall fun x => ?_
  rw [norm_mul]
  have e1 := h y (ξ x)
  have e2 : hM y ^ r ≤ (hM y0 + 1) ^ r := pow_le_pow_left₀ (hM_pos _).le hy r
  have p := pow_pos (hM_pos (ξ x)) r
  calc ‖κ x‖ * ‖φ (y * ξ x)‖ ≤ ‖κ x‖ * (C * (hM y0 + 1) ^ r * hM (ξ x) ^ r) := mul_le_mul_of_nonneg_left
        (e1.trans (by gcongr)) (norm_nonneg _)
    _ = _ := by ring
theorem em_cont : Continuous (em : Gc n → Gc (n + 1)) := ArchimedeanWhittakerTheory.ArchimedeanLocalIntegrands.em_cont
theorem fubini_compact_prod {ξ : X → Gc n} {κ : X → ℂ} (hm : AEStronglyMeasurable κ ν)
    (hκ : ∀ r : ℕ, Integrable (fun x => ‖κ x‖ * hM (ξ x) ^ r) ν) (hξ : Measurable ξ) {f h : Fn n} (hc : Continuous f) (hb : HasLocalPolynomialGrowth f)
    (hh : Continuous h) : ∫ k : MaximalCompactGL ℂ n, (∫ x, κ x * f (k.1 * ξ x) ∂ν) * h k ∂LocalHarmonicAnalysis.Lr.hm _ = ∫ x, κ x * pr (rt (ξ x) f) h ∂ν := by
  have := isProbabilityMeasure_hm (MaximalCompactGL ℂ n)
  obtain ⟨C, r, c0, hC⟩ := hb.mul_r
  have cM : Continuous fun k : MaximalCompactGL ℂ n => hM k.1 := continuous_matrixHeight₂.comp continuous_subtype_val
  have cH : Continuous fun k : MaximalCompactGL ℂ n => h k.1 := hh.comp continuous_subtype_val
  obtain ⟨B1, hB1⟩ := (isCompact_univ (X := MaximalCompactGL ℂ n)).exists_bound_of_continuousOn cM.continuousOn
  obtain ⟨B2, hB2⟩ := (isCompact_univ (X := MaximalCompactGL ℂ n)).exists_bound_of_continuousOn cH.continuousOn
  have b20 : 0 ≤ B2 := (norm_nonneg _).trans (hB2 1 (mem_univ _))
  have b10 : 0 ≤ B1 := (norm_nonneg _).trans (hB1 1 (mem_univ _))
  set Ψ : MaximalCompactGL ℂ n × X → ℂ := fun p => κ p.2 * f (p.1.1 * ξ p.2) * h p.1.1 with hΨ
  have mΨ : AEStronglyMeasurable Ψ ((LocalHarmonicAnalysis.Lr.hm (MaximalCompactGL ℂ n)).prod ν) := by
    refine (AEStronglyMeasurable.mul hm.comp_snd ?_).mul ?_
    · exact ((hc.comp continuous_mul).measurable.comp
        ((measurable_subtype_coe.comp measurable_fst).prodMk (hξ.comp measurable_snd))).aestronglyMeasurable
    · exact (cH.measurable.comp measurable_fst).aestronglyMeasurable
  have iΨ : Integrable Ψ ((LocalHarmonicAnalysis.Lr.hm (MaximalCompactGL ℂ n)).prod ν) := by
    refine (((hκ r).const_mul (C * B1 ^ r * B2)).comp_snd (LocalHarmonicAnalysis.Lr.hm (MaximalCompactGL ℂ n))).mono' mΨ (.of_forall fun p => ?_)
    have e1 := hC p.1.1 (ξ p.2)
    have e2 : hM p.1.1 ^ r ≤ B1 ^ r := pow_le_pow_left₀ (hM_pos _).le
      ((le_abs_self _).trans (by simpa using hB1 p.1 (mem_univ _))) r
    have e3 : ‖h p.1.1‖ ≤ B2 := hB2 p.1 (mem_univ _)
    have e4 := pow_pos (hM_pos (ξ p.2)) r
    simp only [hΨ, norm_mul]
    calc ‖κ p.2‖ * ‖f (p.1.1 * ξ p.2)‖ * ‖h p.1.1‖ ≤ ‖κ p.2‖ * (C * B1 ^ r * hM (ξ p.2) ^ r) * B2 := by
          gcongr
          exact e1.trans (by gcongr)
      _ = _ := by ring
  have e1 : ∫ k : MaximalCompactGL ℂ n, (∫ x, κ x * f (k.1 * ξ x) ∂ν) * h k ∂LocalHarmonicAnalysis.Lr.hm _ = ∫ k : MaximalCompactGL ℂ n, ∫ x, Ψ (k, x) ∂ν ∂LocalHarmonicAnalysis.Lr.hm _ := by
    simp only [hΨ, integral_mul_const]
  have e2 : ∫ x, κ x * pr (rt (ξ x) f) h ∂ν = ∫ x, ∫ k : MaximalCompactGL ℂ n, Ψ (k, x) ∂LocalHarmonicAnalysis.Lr.hm _ ∂ν := by
    simp only [hΨ, pr, mul_assoc, integral_const_mul]
    rfl
  rw [e1, e2]
  exact integral_integral_swap iΨ
theorem fubini_prod_mirabolic (hI : IwasawaMeasureFormula) (hG : GT2) {ξ : X → Gc (n + 1)} {κ : X → ℂ} (hm : AEStronglyMeasurable κ ν)
    (hκ : ∀ r : ℕ, Integrable (fun x => ‖κ x‖ * hM (ξ x) ^ r) ν) (hξ : Measurable ξ) {b b' : Bool} {α : ℝ} (a0 : 0 ≤ α) (a1 : α < 1 / 2)
    {W W' : Fn (n + 1)} (hW : WhittakerWithSharpGauge b α W) (hW' : WhittakerWithSharpGauge b' α W') :
    Integrable (fun t : Gc n => (∫ x, κ x * W (em t * ξ x) ∂ν) * W' (em t)) (νS ℂ n) ∧
    ∫ t, (∫ x, κ x * W (em t * ξ x) ∂ν) * W' (em t) ∂νS ℂ n = ∫ x, κ x * ∫ t, W (em t * ξ x) * W' (em t) ∂νS ℂ n ∂ν := by
  have : SFinite (νS ℂ n) := (hI ℂ n).1
  set ε : ℝ := (1 / 2 - α) / 2 with hε
  have ε0 : 0 < ε := by rw [hε]; linarith
  set β := α + ε with hβ
  have β0 : 0 ≤ β := by linarith
  obtain ⟨N, -, i2⟩ := hG.2 n (n + 1) (lt_add_one n) β β 1 β0 β0 (by rw [hβ, hε]; linarith)
  obtain ⟨C, r, hC⟩ := hG.1 (n + 1) β N β0
  obtain ⟨C1, h1⟩ := hW.bd ε ε0 N
  obtain ⟨C2, h2⟩ := hW'.bd ε ε0 0
  have i3 : Integrable (fun t : Gc n => gg β N (em t) * gg β 0 (em t)) (νS ℂ n) := by
    refine i2.congr (.of_forall fun t => ?_)
    have : (2 * (1 - (((n + 1 : ℕ) : ℝ) - (n : ℝ)))) = 0 := by push_cast; ring
    simp only [this, Real.rpow_zero, mul_one]
    rfl
  set Φ : X × Gc n → ℂ := fun p => κ p.1 * W (em p.2 * ξ p.1) * W' (em p.2) with hΦ
  have mΦ : AEStronglyMeasurable Φ (ν.prod (νS ℂ n)) := by
    refine (AEStronglyMeasurable.mul hm.comp_fst ?_).mul ?_
    · exact ((hW.cont.comp continuous_mul).measurable.comp
        ((em_cont.measurable.comp measurable_snd).prodMk (hξ.comp measurable_fst))).aestronglyMeasurable
    · exact ((hW'.cont.comp em_cont).measurable.comp measurable_snd).aestronglyMeasurable
  have iΦ : Integrable Φ (ν.prod (νS ℂ n)) := by
    refine (((hκ r).const_mul (|C1| * |C| * |C2|)).mul_prod i3).mono' mΦ (.of_forall fun p => ?_)
    have e1 := (h1 (em p.2 * ξ p.1)).trans (mul_le_mul_of_nonneg_right (le_abs_self C1) (whittakerGauge_nonneg _ _ _))
    have e2 := (hC (em p.2) (ξ p.1)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self C) (pow_pos (hM_pos _) r).le) (whittakerGauge_nonneg _ _ _))
    have e3 := (h2 (em p.2)).trans (mul_le_mul_of_nonneg_right (le_abs_self C2) (whittakerGauge_nonneg _ _ _))
    have e5 := pow_pos (hM_pos (ξ p.1)) r
    have e6 := whittakerGauge_nonneg β N (em p.2)
    have e7 := whittakerGauge_nonneg β 0 (em p.2)
    simp only [hΦ, norm_mul]
    calc ‖κ p.1‖ * ‖W (em p.2 * ξ p.1)‖ * ‖W' (em p.2)‖
        ≤ ‖κ p.1‖ * (|C1| * (|C| * hM (ξ p.1) ^ r * gg β N (em p.2))) * (|C2| * gg β 0 (em p.2)) := by
          gcongr
          exact e1.trans (by gcongr)
      _ = _ := by ring
  refine ⟨?_, ?_⟩
  · refine iΦ.integral_prod_right.congr (.of_forall fun t => ?_)
    simp only [hΦ, integral_mul_const]
  · have e1 : ∫ t, (∫ x, κ x * W (em t * ξ x) ∂ν) * W' (em t) ∂νS ℂ n = ∫ t, ∫ x, Φ (x, t) ∂ν ∂νS ℂ n := by
      simp only [hΦ, integral_mul_const]
    have e2 : ∫ x, κ x * ∫ t, W (em t * ξ x) * W' (em t) ∂νS ℂ n ∂ν = ∫ x, ∫ t, Φ (x, t) ∂νS ℂ n ∂ν := by
      simp only [hΦ, mul_assoc, integral_const_mul]
    rw [e1, e2]
    exact (integral_integral_swap iΦ).symm
theorem step (hI : IwasawaMeasureFormula) (hG : GT2) (hPI : PI) (hSp : Span) (hKP : KP) (hSB : SB) {b : Bool} {l : ℕ → ℤ} {μ : ℕ → ℂ} {α : ℝ}
    (hs : Sm α μ (n + 1)) {ξ : X → Gc (n + 1)} (hξ : Measurable ξ) {I : Type} [Fintype I] {κ : I → X → ℂ}
    (hm : ∀ i, AEStronglyMeasurable (κ i) ν)
    (hκ : ∀ i (r : ℕ), Integrable (fun x => ‖κ i x‖ * hM (ξ x) ^ r) ν) {u : I → Fn (n + 1) × Fn (n + 1)}
    (hu : ∀ i, u i ∈ S b l μ (n + 1))
    (h0 : ∀ t : Gc n, ∑ i, ∫ x, κ i x * (u i).2 (em t * ξ x) ∂ν = 0) (y : Gc (n + 1)) :
    ∑ i, ∫ x, κ i x * (u i).1 (y * ξ x) ∂ν = 0 := by
  have hsn : Sm α (-μ) (n + 1) := ⟨hs.1, hs.2.1, fun a ha => by simpa using hs.2.2 a ha⟩
  have hE := fun i => (hSB b l μ α (n + 1) hs (u i) (hu i))
  have hL : ∀ i, IsLowerBorelSection (chs l μ (n + 1)) (u i).1 := fun i => (hE i).1.1
  have hB : ∀ i, HasLocalPolynomialGrowth (u i).1 := fun i => bnd_of_lsec (hL i)
  set Q : Fn (n + 1) := fun y => ∑ i, ∫ x, κ i x * (u i).1 (y * ξ x) ∂ν with hQ
  have cQ : ∀ i, Continuous fun y => ∫ x, κ i x * (u i).1 (y * ξ x) ∂ν := fun i =>
    cont_k (hm i) (hκ i) hξ (hL i).1 (hB i)
  have lQ : IsLowerBorelSection (chs l μ (n + 1)) Q := ⟨continuous_finset_sum _ fun i _ => cQ i, fun b' g hb => by
    simp only [hQ, Finset.mul_sum, ← integral_const_mul]
    refine Finset.sum_congr rfl fun i _ => integral_congr_ae (.of_forall fun x => ?_)
    show κ i x * (u i).1 (b' * g * ξ x) = _ * (κ i x * (u i).1 (g * ξ x))
    rw [mul_assoc b', (hL i).2 b' _ hb]; ring⟩
  suffices hq : Q = 0 from congrFun hq y
  refine ((hKP (n + 1)).2.2.2 l μ).2.2.1 Q lQ fun h hh => ?_
  obtain ⟨W', hW'⟩ := hSp (!b) (-l) (-μ) α (n + 1) hsn h hh
  obtain ⟨c, c0, hc⟩ := hPI (n + 1)
  have := isProbabilityMeasure_hm (MaximalCompactGL ℂ (n + 1))
  have hWh' := (hSB (!b) (-l) (-μ) α (n + 1) hsn (h, W') hW').2.1
  have hcon : Continuous h := hh.1.1
  have r1 : ∀ f : Fn (n + 1), rt (1 : Gc (n + 1)) f = f := fun f => funext fun g => by simp [rt]
  have ex : ∀ i, ∫ k : MaximalCompactGL ℂ (n + 1), (∫ x, κ i x * (u i).1 (k.1 * ξ x) ∂ν) * h k ∂LocalHarmonicAnalysis.Lr.hm _ =
      c * ∫ t, (∫ x, κ i x * (u i).2 (em t * ξ x) ∂ν) * W' (em t) ∂νS ℂ n := fun i => by
    rw [fubini_compact_prod (hm i) (hκ i) hξ (hL i).1 (hB i) hcon, (fubini_prod_mirabolic hI hG (hm i) (hκ i) hξ hs.1 hs.2.1 (hE i).2.1 hWh').2,
      ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    have e := hc b l μ α hs (u i) (hu i) (h, W') hW' 1 (ξ x)
    simp only [r1] at e
    show κ i x * pr (rt (ξ x) (u i).1) h = c * (κ i x * ∫ t, (u i).2 (em t * ξ x) * W' (em t) ∂νS ℂ n)
    rw [e]
    simp only [bt]
    rw [mul_left_comm]
    rfl
  show ∫ k : MaximalCompactGL ℂ (n + 1), Q k * h k ∂LocalHarmonicAnalysis.Lr.hm _ = 0
  simp only [hQ, Finset.sum_mul]
  have ik : ∀ i, Integrable (fun k : MaximalCompactGL ℂ (n + 1) => (∫ x, κ i x * (u i).1 (k.1 * ξ x) ∂ν) * h k) (LocalHarmonicAnalysis.Lr.hm _) := fun i =>
    Continuous.integrable_of_hasCompactSupport (((cQ i).comp continuous_subtype_val).mul (hcon.comp continuous_subtype_val))
      (HasCompactSupport.of_compactSpace _)
  rw [integral_finset_sum _ fun i _ => ik i]
  simp only [ex]
  rw [← Finset.mul_sum, ← integral_finset_sum _ fun i _ => (fubini_prod_mirabolic hI hG (hm i) (hκ i) hξ hs.1 hs.2.1 (hE i).2.1 hWh').1]
  simp only [← Finset.sum_mul, h0]
  simp
end CyclicBaseChange.I.OnePlacePolynomialBounds
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal Matrix.Norms.Operator
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.I.GodementJacquetPairing
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.GodementSections
open ArchimedeanWhittakerTheory.SchwartzFiniteDifferences₂ (TwistedMatrixConvolution IsMultiplierOfExponent IsContinuousRapidlyDecreasing mj ph0 decayWeight_pos continuous_decayWeight exists_integrable_mj_integral_le isContinuousRapidlyDecreasing_schwartz SquareArraySpace whittaker_norm_le_gauge)
open SymplecticTransfer (rt)
open OnePlacePolynomialBounds (hM_ge hM_pos continuous_matrixHeight₂)
variable {n : ℕ}
def act (y : Gc n) (x : SquareArraySpace ℂ n) : SquareArraySpace ℂ n := (y.val * of x : Matrix (Fin n) (Fin n) ℂ)
theorem act_mv (y x : Gc n) : act y (EuclideanFourierIntegrals.mv x) = EuclideanFourierIntegrals.mv (y * x) := rfl
theorem act_act (a b : Gc n) (x : SquareArraySpace ℂ n) : act a (act b x) = act (a * b) x := by
  show (a.val * (b.val * of x) : Matrix (Fin n) (Fin n) ℂ) = (a * b).val * of x
  rw [Units.val_mul, Matrix.mul_assoc]
theorem act_one (x : SquareArraySpace ℂ n) : act 1 x = x := by
  show ((1 : Gc n).val * of x : Matrix (Fin n) (Fin n) ℂ) = x
  rw [Units.val_one, Matrix.one_mul]; rfl
theorem act_le (y : Gc n) (x : SquareArraySpace ℂ n) : ‖act y x‖ ≤ hM y * ‖x‖ := by
  have hx := norm_nonneg x
  have h1 := hM_pos y
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun b => ?_
  have e : act y x a b = ∑ k, y.val a k * x k b := rfl
  rw [e]
  have hs : ∑ k, ‖y.val a k‖ ≤ hM y := by
    have p : ∑ k, ‖y.val a k‖ ≤ ∑ i, ∑ k, ‖y.val i k‖ :=
      Finset.single_le_sum (f := fun i => ∑ k, ‖y.val i k‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ a)
    have q : 0 ≤ ∑ i, ∑ k, ‖(y⁻¹).val i k‖ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
    unfold hM; linarith
  calc ‖∑ k, y.val a k * x k b‖ ≤ ∑ k, ‖y.val a k‖ * ‖x‖ := (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => by
        rw [norm_mul]; gcongr; exact (norm_le_pi_norm (x k) b).trans (norm_le_pi_norm x k))
    _ = (∑ k, ‖y.val a k‖) * ‖x‖ := by rw [Finset.sum_mul]
    _ ≤ _ := by gcongr
theorem ph0_act_le (M : ℕ) (y : Gc n) (x : SquareArraySpace ℂ n) : ph0 M (act y x) ≤ hM y⁻¹ ^ M * ph0 M x := by
  have h := act_le y⁻¹ (act y x)
  rw [act_act, inv_mul_cancel, act_one] at h
  have H1 := hM_ge y⁻¹
  set H := hM y⁻¹
  have hA : 0 < 1 + ‖x‖ := by positivity
  have hB : 0 < 1 + ‖act y x‖ := by positivity
  have hn := norm_nonneg (act y x)
  have key : 1 + ‖x‖ ≤ H * (1 + ‖act y x‖) := by nlinarith
  unfold ph0
  rw [← inv_pow, ← inv_pow, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ M
  rw [← div_eq_mul_inv, le_div_iff₀ hA]
  calc (1 + ‖act y x‖)⁻¹ * (1 + ‖x‖) ≤ (1 + ‖act y x‖)⁻¹ * (H * (1 + ‖act y x‖)) := by gcongr
    _ = H := by field_simp
def HasShiftedGauge (T : Gc n) (β : ℝ) (φ : Fn n) : Prop := Continuous φ ∧ ∃ A : ℝ, 0 ≤ A ∧ ∀ g, ‖φ g‖ ≤ A * gg β 0 (T * g)
theorem whittakerGauge_mono {β β' : ℝ} (h : β ≤ β') (N : ℕ) (g : Gc n) : gg β N g ≤ gg β' N g := by
  unfold gg
  have dp := fun a => LocalHarmonicAnalysis.Lr.B.iwasawaDiag_pos g a
  have dk0 : (0 : ℝ) ≤ dk ℂ := by positivity
  refine mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀ (fun a _ => ?_) fun a _ => ?_) (Finset.prod_nonneg fun p _ => inv_nonneg.2 (pow_nonneg (by have := dp p.1.1; have := dp p.1.2; positivity) _))
  · have := dp a
    positivity
  · have p := dp a
    have m1 : 1 ≤ max (dI g a) (dI g a)⁻¹ := by
      by_cases c : 1 ≤ dI g a
      · exact c.trans (le_max_left _ _)
      · exact (one_le_inv₀ p).2 (not_le.1 c).le |>.trans (le_max_right _ _)
    gcongr
theorem HasShiftedGauge.mono {T : Gc n} {β β' φ} (h : HasShiftedGauge T β φ) (hb : β ≤ β') : HasShiftedGauge T β' φ := by
  obtain ⟨c, A, A0, hA⟩ := h
  exact ⟨c, A, A0, fun g => (hA g).trans (by have := whittakerGauge_mono hb 0 (T * g); gcongr)⟩
theorem ga_one_of_wh {b α β} {W : Fn n} (h : WhittakerWithSharpGauge b α W) (hβ : α < β) : HasShiftedGauge 1 β W := by
  obtain ⟨A, A0, hA⟩ := whittaker_norm_le_gauge h hβ 0
  exact ⟨h.cont, A, A0, fun g => by simpa using hA g⟩
theorem ga_of_lsec {l μ} {α : ℝ} {f : Fn n} (hS : ∀ a < n, |(μ a).re| ≤ α) (h : IsLowerBorelSection (chs l μ n) f) : HasShiftedGauge (SymplecticTransfer.Jn n ℂ)⁻¹ α f := by
  let J : Gc n := SymplecticTransfer.Jn n ℂ
  let χ : Fin n → ℂ → ℂ := fun a => chs l μ n a.rev
  have h' : IsLowerBorelSection (fun a => χ a.rev) f := by
    have : (fun a : Fin n => χ a.rev) = chs l μ n := funext fun a => by simp [χ]
    rw [this]; exact h
  have e : Eqv χ fun g => f (J * g) := fun b g hb => ArchimedeanWhittakerTheory.ArchimedeanLocalIntegrands.imageSectionToRestrict_of h' b g hb
  let ν : Fin n → ℝ := fun a => (μ a.rev).re
  have nm : LocalHarmonicAnalysis.Lr.L.HasRealExponents χ ν := fun a x hx => by
    have : dk ℂ = 2 := Complex.finrank_real_complex
    simp only [χ, chs, ν, this]
    rw [Z.chC_norm _ _ hx]; norm_num
  have cK : Continuous fun k : MaximalCompactGL ℂ n => f (J * k.1) :=
    h.1.comp (continuous_const.mul continuous_subtype_val)
  obtain ⟨B, hB⟩ := (isCompact_univ (X := MaximalCompactGL ℂ n)).exists_bound_of_continuousOn cK.continuousOn
  have B0 : 0 ≤ B := (norm_nonneg _).trans (hB 1 (mem_univ _))
  have b1 : ∀ g, ‖f (J * g)‖ ≤ B * ph ν g := fun g =>
    LocalHarmonicAnalysis.Lr.L.norm_le_mul_ph_of_eqv LocalHarmonicAnalysis.Lr.ext nm e (B := B) (fun k hk => hB ⟨k, hk⟩ (mem_univ _)) g
  have b2 : ∀ g : Gc n, ph ν g ≤ gg α 0 g := fun g => by
    unfold ph gg
    simp only [pow_zero, inv_one, Finset.prod_const_one, mul_one]
    refine Finset.prod_le_prod₀ (fun a _ => (Real.rpow_pos_of_pos (LocalHarmonicAnalysis.Lr.B.iwasawaDiag_pos g a) _).le) fun a _ => ?_
    have p := LocalHarmonicAnalysis.Lr.B.iwasawaDiag_pos g a
    have dk0 : (0 : ℝ) ≤ dk ℂ := by positivity
    rw [mul_add, Real.rpow_add p, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_pos_of_pos p _).le
    have na : |ν a| ≤ α := hS _ a.rev.2
    have m1 : 1 ≤ max (dI g a) (dI g a)⁻¹ := by
      by_cases c : 1 ≤ dI g a
      · exact c.trans (le_max_left _ _)
      · exact (one_le_inv₀ p).2 (not_le.1 c).le |>.trans (le_max_right _ _)
    by_cases c : 1 ≤ dI g a
    · calc dI g a ^ (dk ℂ * ν a) ≤ dI g a ^ (dk ℂ * α) := Real.rpow_le_rpow_of_exponent_le c
            (mul_le_mul_of_nonneg_left ((le_abs_self _).trans na) dk0)
        _ ≤ _ := Real.rpow_le_rpow p.le (le_max_left _ _) (by have := (abs_nonneg _).trans na; positivity)
    · have c' : 1 ≤ (dI g a)⁻¹ := (one_le_inv₀ p).2 (not_le.1 c).le
      calc dI g a ^ (dk ℂ * ν a) = (dI g a)⁻¹ ^ (dk ℂ * -ν a) := by
            rw [Real.inv_rpow p.le, ← Real.rpow_neg p.le]; congr 1; ring
        _ ≤ (dI g a)⁻¹ ^ (dk ℂ * α) := Real.rpow_le_rpow_of_exponent_le c'
            (mul_le_mul_of_nonneg_left ((neg_le_abs _).trans na) dk0)
        _ ≤ _ := Real.rpow_le_rpow (by positivity) (le_max_right _ _) (by have := (abs_nonneg _).trans na; positivity)
  refine ⟨h.1, B, B0, fun g => ?_⟩
  have := b1 (J⁻¹ * g)
  rw [mul_inv_cancel_left] at this
  exact this.trans (mul_le_mul_of_nonneg_left (b2 _) B0)
section op
variable {φ : Fn n} {T : Gc n} {β σ A B : ℝ} {M : ℕ} {lam : ℂ → ℂ} {f Ψ : SquareArraySpace ℂ n → ℂ}
theorem pt2 (hl : IsMultiplierOfExponent n σ lam) (A0 : 0 ≤ A) (B0 : 0 ≤ B) (hA : ∀ g, ‖φ g‖ ≤ A * gg β 0 (T * g)) (hf : ∀ x, ‖f x‖ ≤ B * ph0 M x)
    (g x : Gc n) : ‖f (EuclideanFourierIntegrals.mv x) * φ (g * x) * lam (dt x)‖ ≤ B * A * mj M β σ (T * g) x := by
  have := ArchimedeanWhittakerTheory.SchwartzFiniteDifferences₂.pt_bd (W := fun g => φ (T⁻¹ * g)) hl A0 B0 (fun g => by
    have := hA (T⁻¹ * g)
    rwa [mul_inv_cancel_left] at this) hf (T * g) x
  have e : T⁻¹ * (T * g * x) = g * x := by group
  simp only [e] at this
  exact this
theorem wi (hI : GaugeIntegrability₂) (h : HasShiftedGauge T β φ) (h0 : 0 ≤ β) (hβ : β < σ) (hl : IsMultiplierOfExponent n σ lam) (hf : IsContinuousRapidlyDecreasing f) (g : Gc n) :
    Integrable (fun x => f (EuclideanFourierIntegrals.mv x) * φ (g * x) * lam (dt x)) (μG ℂ n) := by
  obtain ⟨c, A, A0, hA⟩ := h
  obtain ⟨M, C, -, hM⟩ := exists_integrable_mj_integral_le (𝕜 := ℂ) (m := n) hI h0 hβ
  obtain ⟨B, B0, hB⟩ := hf.2 M
  exact ((hM (T * g)).1.const_mul (B * A)).mono' (ArchimedeanWhittakerTheory.SchwartzFiniteDifferences₂.measurable_twistedConvolution_integrand c hl.1 hf.1 g).aestronglyMeasurable (.of_forall (pt2 hl A0 B0 hA hB g))
theorem wb (hI : GaugeIntegrability₂) (h : HasShiftedGauge T β φ) (h0 : 0 ≤ β) (hβ : β < σ) (hf : IsContinuousRapidlyDecreasing f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ lam', IsMultiplierOfExponent n σ lam' → ∀ g : Gc n,
    ∫ x, ‖f (EuclideanFourierIntegrals.mv x) * φ (g * x) * lam' (dt x)‖ ∂μG ℂ n ≤ C * gg β 0 (T * g) := by
  obtain ⟨c, A, A0, hA⟩ := h
  obtain ⟨M, C, C0, hM⟩ := exists_integrable_mj_integral_le (𝕜 := ℂ) (m := n) hI h0 hβ
  obtain ⟨B, B0, hB⟩ := hf.2 M
  refine ⟨B * A * C, by positivity, fun lam' hl g => ?_⟩
  calc _ ≤ ∫ x, B * A * mj M β σ (T * g) x ∂μG ℂ n :=
        integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) ((hM (T * g)).1.const_mul _) (.of_forall (pt2 hl A0 B0 hA hB g))
    _ = B * A * ∫ x, mj M β σ (T * g) x ∂μG ℂ n := integral_const_mul _ _
    _ ≤ B * A * (C * gg β 0 (T * g)) := by gcongr; exact (hM _).2
    _ = _ := by ring
theorem Wp_sh (hm : ∀ a b : ℂ, lam (a * b) = lam a * lam b) (Ψ : SquareArraySpace ℂ n → ℂ) (φ : Fn n) (g y : Gc n) :
    TwistedMatrixConvolution Ψ φ lam (g * y) = lam (dt y⁻¹) * TwistedMatrixConvolution (fun x => Ψ (act y⁻¹ x)) φ lam g := by
  have : (μG ℂ n).IsMulLeftInvariant := by unfold μG; infer_instance
  unfold TwistedMatrixConvolution
  rw [← integral_mul_left_eq_self _ y⁻¹, ← integral_const_mul]
  congr 1; funext x
  rw [← act_mv, EuclideanFourierIntegrals.determinant_map_mul, hm, show g * y * (y⁻¹ * x) = g * x by group]; ring
theorem wc (hI : GaugeIntegrability₂) (h : HasShiftedGauge T β φ) (h0 : 0 ≤ β) (hβ : β < σ) (hl : IsMultiplierOfExponent n σ lam) (hf : IsContinuousRapidlyDecreasing Ψ)
    (hm : ∀ a b : ℂ, lam (a * b) = lam a * lam b) (hlc : Continuous fun y : Gc n => lam (dt y)) : Continuous (TwistedMatrixConvolution Ψ φ lam) := by
  obtain ⟨c, A, A0, hA⟩ := id h
  obtain ⟨M, C, C0, hJ⟩ := exists_integrable_mj_integral_le (𝕜 := ℂ) (m := n) hI h0 hβ
  obtain ⟨B, B0, hB⟩ := hf.2 M
  have Qc : Continuous fun y : Gc n => TwistedMatrixConvolution (fun x => Ψ (act y⁻¹ x)) φ lam 1 := by
    refine continuous_iff_continuousAt.2 fun y₁ => ?_
    have hH := hM_pos y₁
    refine continuousAt_of_dominated (bound := fun x => B * (hM y₁ + 1) ^ M * A * mj M β σ (T * 1) x) ?_ ?_ ?_ ?_
    · refine .of_forall fun y => (ArchimedeanWhittakerTheory.SchwartzFiniteDifferences₂.measurable_twistedConvolution_integrand c hl.1 (hf.1.comp ?_) 1).aestronglyMeasurable
      have : Continuous fun x : SquareArraySpace ℂ n => ((y⁻¹).val * of x : Matrix (Fin n) (Fin n) ℂ) :=
        continuous_const.matrix_mul continuous_id
      exact this
    · filter_upwards [continuous_matrixHeight₂.continuousAt.eventually_lt (continuousAt_const (y := hM y₁ + 1) (x := y₁)) (by linarith)] with y hy
      refine .of_forall fun x => ?_
      refine pt2 (f := fun x => Ψ (act y⁻¹ x)) hl A0 (by positivity) hA (fun x => ?_) 1 x
      have := ph0_act_le M y⁻¹ x
      rw [inv_inv] at this
      have p := decayWeight_pos M x
      calc ‖Ψ (act y⁻¹ x)‖ ≤ B * ph0 M (act y⁻¹ x) := hB _
        _ ≤ B * (hM y ^ M * ph0 M x) := by gcongr
        _ ≤ B * ((hM y₁ + 1) ^ M * ph0 M x) := by
            have := hM_pos y
            gcongr
        _ = _ := by ring
    · exact (hJ _).1.const_mul _
    · refine .of_forall fun x => ?_
      have : Continuous fun y : Gc n => ((y⁻¹).val * of (EuclideanFourierIntegrals.mv x) : Matrix (Fin n) (Fin n) ℂ) :=
        (Units.continuous_val.comp continuous_inv).matrix_mul continuous_const
      exact (((hf.1.comp this).mul continuous_const).mul continuous_const).continuousAt
  have e : TwistedMatrixConvolution Ψ φ lam = fun y => lam (dt y⁻¹) * TwistedMatrixConvolution (fun x => Ψ (act y⁻¹ x)) φ lam 1 := funext fun y => by
    have := Wp_sh hm Ψ φ 1 y
    rwa [one_mul] at this
  rw [e]
  exact (hlc.comp continuous_inv).mul Qc
end op
end CyclicBaseChange.I.GodementJacquetPairing
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal Matrix.Norms.Operator
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.I.GodementJacquetPairing
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.GodementSections
open ArchimedeanWhittakerTheory.SchwartzFiniteDifferences₂ (TwistedMatrixConvolution IsMultiplierOfExponent IsContinuousRapidlyDecreasing mj ph0 decayWeight_pos continuous_decayWeight exists_integrable_mj_integral_le isContinuousRapidlyDecreasing_schwartz SquareArraySpace whittaker_norm_le_gauge)
open SymplecticTransfer (rt)
open OnePlacePolynomialBounds (hM_ge hM_pos continuous_matrixHeight₂)
open AutomorphicRepresentationsGL.Loc (expG_add expG_zero continuous_expG expG_val)
variable {n : ℕ}
def RightMulLinearMap (x : SquareArraySpace ℂ n) : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] SquareArraySpace ℂ n where
  toFun A := (A * of x : Matrix (Fin n) (Fin n) ℂ)
  map_add' A B := Matrix.add_mul _ _ _
  map_smul' r A := Matrix.smul_mul _ _ _
theorem cur (Y : Matrix (Fin n) (Fin n) ℂ) (x : SquareArraySpace ℂ n) (t : ℝ) :
    HasDerivAt (fun t : ℝ => act (matrixExpGL Y t) x) ((Y * of (act (matrixExpGL Y t) x) : Matrix (Fin n) (Fin n) ℂ) : SquareArraySpace ℂ n) t := by
  have E : HasDerivAt (fun u : ℝ => NormedSpace.exp (u • Y)) (Y * NormedSpace.exp (t • Y)) t := hasDerivAt_exp_smul_const' Y t
  have ev : ∀ u : ℝ, (matrixExpGL Y u).val = NormedSpace.exp (u • Y) := fun u => by
    rw [expG_val]; congr 1
  let L : Matrix (Fin n) (Fin n) ℂ →L[ℝ] SquareArraySpace ℂ n := LinearMap.toContinuousLinearMap (RightMulLinearMap x)
  have := L.hasFDerivAt.comp_hasDerivAt t E
  have e1 : (⇑L ∘ fun u : ℝ => NormedSpace.exp (u • Y)) = fun t : ℝ => act (matrixExpGL Y t) x := funext fun u => by
    show (NormedSpace.exp (u • Y) * of x : Matrix (Fin n) (Fin n) ℂ) = (matrixExpGL Y u).val * of x
    rw [ev]
  rw [e1] at this
  have e3 : ((Y * of (act (matrixExpGL Y t) x) : Matrix (Fin n) (Fin n) ℂ) : SquareArraySpace ℂ n) = L (Y * NormedSpace.exp (t • Y)) := by
    show (Y * ((matrixExpGL Y t).val * of x) : Matrix (Fin n) (Fin n) ℂ) = Y * NormedSpace.exp (t • Y) * of x
    rw [ev, Matrix.mul_assoc]
  rw [e3]; exact this
section op
variable {φ : Fn n} {T : Gc n} {β σ : ℝ} {lam : ℂ → ℂ} {Ψ Ψ' : SquareArraySpace ℂ n → ℂ}
theorem wd (hI : GaugeIntegrability₂) (h : HasShiftedGauge T β φ) (h0 : 0 ≤ β) (hβ : β < σ) (hl : IsMultiplierOfExponent n σ lam) (hd : Differentiable ℝ Ψ) (hf : IsContinuousRapidlyDecreasing Ψ) (hf' : IsContinuousRapidlyDecreasing Ψ')
    (Y : Matrix (Fin n) (Fin n) ℂ) (hY : ∀ x : SquareArraySpace ℂ n, fderiv ℝ Ψ x ((Y * of x : Matrix (Fin n) (Fin n) ℂ) : SquareArraySpace ℂ n) = Ψ' x) (g : Gc n) :
    HasDerivAt (fun t : ℝ => TwistedMatrixConvolution (fun x => Ψ (act (matrixExpGL Y t) x)) φ lam g) (TwistedMatrixConvolution Ψ' φ lam g) 0 := by
  obtain ⟨c, A, A0, hA⟩ := id h
  obtain ⟨M, C, C0, hJ⟩ := exists_integrable_mj_integral_le (𝕜 := ℂ) (m := n) hI h0 hβ
  obtain ⟨B, B0, hB⟩ := hf'.2 M
  have cH : Continuous fun t : ℝ => hM (matrixExpGL Y t)⁻¹ := continuous_matrixHeight₂.comp (continuous_inv.comp (continuous_expG Y))
  obtain ⟨H, hH⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn cH.continuousOn
  have H0 : 0 ≤ H := (norm_nonneg _).trans (hH 0 (by simp))
  have actc : ∀ t : ℝ, Continuous fun x : SquareArraySpace ℂ n => act (matrixExpGL Y t) x := fun t => by
    have : Continuous fun x : SquareArraySpace ℂ n => ((matrixExpGL Y t).val * of x : Matrix (Fin n) (Fin n) ℂ) := continuous_const.matrix_mul continuous_id
    exact this
  have := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μG ℂ n) (x₀ := (0 : ℝ)) (s := Metric.ball 0 1)
    (F := fun t x => Ψ (act (matrixExpGL Y t) (EuclideanFourierIntegrals.mv x)) * φ (g * x) * lam (dt x))
    (F' := fun t x => Ψ' (act (matrixExpGL Y t) (EuclideanFourierIntegrals.mv x)) * φ (g * x) * lam (dt x))
    (bound := fun x => B * H ^ M * A * mj M β σ (T * g) x) (Metric.ball_mem_nhds _ one_pos)
    (.of_forall fun t => (ArchimedeanWhittakerTheory.SchwartzFiniteDifferences₂.measurable_twistedConvolution_integrand c hl.1 (hf.1.comp (actc t)) g).aestronglyMeasurable) ?_
    ((ArchimedeanWhittakerTheory.SchwartzFiniteDifferences₂.measurable_twistedConvolution_integrand c hl.1 (hf'.1.comp (actc 0)) g).aestronglyMeasurable) (.of_forall fun x t ht => ?_) ((hJ _).1.const_mul _) (.of_forall fun x t ht => ?_)
  · have e : (fun x => Ψ' (act (matrixExpGL Y 0) (EuclideanFourierIntegrals.mv x)) * φ (g * x) * lam (dt x)) = fun x => Ψ' (EuclideanFourierIntegrals.mv x) * φ (g * x) * lam (dt x) :=
      funext fun x => by rw [expG_zero, act_one]
    have e2 : (fun t : ℝ => ∫ x, Ψ (act (matrixExpGL Y t) (EuclideanFourierIntegrals.mv x)) * φ (g * x) * lam (dt x) ∂μG ℂ n) =
      fun t : ℝ => TwistedMatrixConvolution (fun x => Ψ (act (matrixExpGL Y t) x)) φ lam g := rfl
    rw [e, e2] at this
    exact this.2
  · have e : (fun x => Ψ (act (matrixExpGL Y 0) (EuclideanFourierIntegrals.mv x)) * φ (g * x) * lam (dt x)) = fun x => Ψ (EuclideanFourierIntegrals.mv x) * φ (g * x) * lam (dt x) :=
      funext fun x => by rw [expG_zero, act_one]
    show Integrable (fun x => Ψ (act (matrixExpGL Y 0) (EuclideanFourierIntegrals.mv x)) * φ (g * x) * lam (dt x)) (μG ℂ n)
    rw [e]; exact wi hI h h0 hβ hl hf g
  · have ht' : t ∈ Icc (-1 : ℝ) 1 := by
      have := Metric.mem_ball.1 ht
      rw [Real.dist_eq, sub_zero, abs_lt] at this
      exact ⟨this.1.le, this.2.le⟩
    refine pt2 (f := fun y => Ψ' (act (matrixExpGL Y t) y)) hl A0 (by positivity) hA (fun y => ?_) g x
    have p := decayWeight_pos M y
    have q : hM (matrixExpGL Y t)⁻¹ ≤ H := (le_abs_self _).trans (hH t ht')
    have r := hM_pos (matrixExpGL Y t)⁻¹
    calc ‖Ψ' (act (matrixExpGL Y t) y)‖ ≤ B * ph0 M (act (matrixExpGL Y t) y) := hB _
      _ ≤ B * (hM (matrixExpGL Y t)⁻¹ ^ M * ph0 M y) := by have := ph0_act_le M (matrixExpGL Y t) y; gcongr
      _ ≤ B * (H ^ M * ph0 M y) := by gcongr
      _ = _ := by ring
  · have d1 := ((hd (act (matrixExpGL Y t) (EuclideanFourierIntegrals.mv x))).hasFDerivAt).comp_hasDerivAt t (cur Y (EuclideanFourierIntegrals.mv x) t)
    rw [hY] at d1
    exact (d1.mul_const _).mul_const _
theorem fubini_integral_smoothing_swap (hI : GaugeIntegrability₂) (h : HasShiftedGauge T β φ) (h0 : 0 ≤ β) (hβ : β < σ) (hl : IsMultiplierOfExponent n σ lam) (hf : IsContinuousRapidlyDecreasing Ψ)
    {Y : Type} [MeasurableSpace Y] (m : Measure Y) [SFinite m] {a : Y → Gc n} (ha : Measurable a) {w : Y → ℂ} (hw : Measurable w)
    (hi : Integrable (fun q => gg β 0 (T * a q) * ‖w q‖) m) :
    ∫ q, TwistedMatrixConvolution Ψ φ lam (a q) * w q ∂m = ∫ x, Ψ (EuclideanFourierIntegrals.mv x) * lam (dt x) * ∫ q, φ (a q * x) * w q ∂m ∂μG ℂ n := by
  obtain ⟨C, C0, hC⟩ := wb hI h h0 hβ hf
  have c := h.1
  let F : Y → Gc n → ℂ := fun q x => Ψ (EuclideanFourierIntegrals.mv x) * φ (a q * x) * lam (dt x) * w q
  have mF : Measurable (Function.uncurry F) := by
    refine (((?_ : Measurable fun p : Y × Gc n => Ψ (EuclideanFourierIntegrals.mv p.2)).mul ?_).mul ?_).mul ?_
    · exact (hf.1.comp EuclideanFourierIntegrals.mv_c).measurable.comp measurable_snd
    · exact c.measurable.comp ((ha.comp measurable_fst).mul measurable_snd)
    · exact hl.1.comp (EuclideanFourierIntegrals.continuous_glDet.measurable.comp measurable_snd)
    · exact hw.comp measurable_fst
  have iF : Integrable (Function.uncurry F) (m.prod (μG ℂ n)) := by
    have i1 : ∀ q, Integrable (fun x => Function.uncurry F (q, x)) (μG ℂ n) := fun q =>
      (wi hI h h0 hβ hl hf (a q)).mul_const (w q)
    refine (integrable_prod_iff mF.aestronglyMeasurable).2 ⟨.of_forall i1, ?_⟩
    refine (hi.const_mul C).mono' mF.aestronglyMeasurable.norm.integral_prod_right' (.of_forall fun q => ?_)
    have e : ∫ x, ‖Function.uncurry F (q, x)‖ ∂μG ℂ n = (∫ x, ‖Ψ (EuclideanFourierIntegrals.mv x) * φ (a q * x) * lam (dt x)‖ ∂μG ℂ n) * ‖w q‖ := by
      rw [← integral_mul_const]; congr 1; funext x; simp only [Function.uncurry, F, norm_mul]
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), e, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hC lam hl _) (norm_nonneg _)
  calc ∫ q, TwistedMatrixConvolution Ψ φ lam (a q) * w q ∂m = ∫ q, ∫ x, F q x ∂μG ℂ n ∂m := by
        congr 1; funext q
        show (∫ x, Ψ (EuclideanFourierIntegrals.mv x) * φ (a q * x) * lam (dt x) ∂μG ℂ n) * w q = _
        rw [← integral_mul_const]
    _ = ∫ x, ∫ q, F q x ∂m ∂μG ℂ n := integral_integral_swap iF
    _ = _ := by
        congr 1; funext x; rw [← integral_const_mul]; congr 1; funext q; simp only [F]; ring
end op
theorem complexCharacter_mul₂ (j : ℤ) (s x y : ℂ) : chC j s (x * y) = chC j s x * chC j s y := by
  unfold chC
  rw [norm_mul, Complex.ofReal_mul, mul_div_mul_comm, mul_zpow,
    Complex.mul_cpow_ofReal_nonneg (norm_nonneg _) (norm_nonneg _)]
  ring
theorem lam_mul (j : ℤ) (s : ℂ) (a b : ℂ) : lam n j s (a * b) = lam n j s a * lam n j s b := by
  unfold lam; rw [complexCharacter_mul₂, EuclideanFourierIntegrals.ab_mul]; ring
theorem dk2 : dk ℂ = 2 := Complex.finrank_real_complex
theorem lam_lm (j : ℤ) (s : ℂ) : IsMultiplierOfExponent n s.re (lam n j s) := by
  refine ⟨(Z.measurable_chC₂ _ _).mul (EuclideanFourierIntegrals.measurable_absPow _), fun d hd => ?_⟩
  unfold lam
  have p := norm_pos_iff.2 hd
  rw [norm_mul, Z.chC_norm _ _ hd, EuclideanFourierIntegrals.ab_nrm hd, ← Real.rpow_add p, dk2]
  refine le_of_eq ?_
  congr 1
  simp
  ring
theorem lam_c (j : ℤ) (s : ℂ) : Continuous fun y : Gc n => lam n j s (dt y) := by
  unfold lam chC ab
  have hn : ∀ y : Gc n, (‖dt y‖ : ℂ) ≠ 0 := fun y => by exact_mod_cast norm_ne_zero_iff.2 (EuclideanFourierIntegrals.glDet_ne_zero y)
  have cn : Continuous fun y : Gc n => (‖dt y‖ : ℂ) := Complex.continuous_ofReal.comp EuclideanFourierIntegrals.continuous_glDet.norm
  have sl : ∀ y : Gc n, (‖dt y‖ : ℂ) ∈ Complex.slitPlane := fun y => Or.inl (by simpa using norm_pos_iff.2 (EuclideanFourierIntegrals.glDet_ne_zero y))
  exact ((((EuclideanFourierIntegrals.continuous_glDet.div cn hn).zpow₀ _ fun y => Or.inl (div_ne_zero (EuclideanFourierIntegrals.glDet_ne_zero y) (hn y)))).mul (cn.cpow continuous_const sl)).mul
    (cn.cpow continuous_const sl)
theorem ofReal_exp_cpow₂ (r : ℝ) (c : ℂ) : ((Real.exp r : ℝ) : ℂ) ^ c = Complex.exp (r * c) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos r).ne'), ← Complex.ofReal_log (Real.exp_pos r).le, Real.log_exp]
theorem lam_exp (j : ℤ) (s v : ℂ) : lam n j s (Complex.exp v) =
    Complex.exp (Complex.I * j * v.im + (2 * s + ((n : ℂ) - 1)) * v.re) := by
  unfold lam chC ab
  rw [Complex.norm_exp, ofReal_exp_cpow₂, ofReal_exp_cpow₂, dk2]
  have e : Complex.exp v / ((Real.exp v.re : ℝ) : ℂ) = Complex.exp (Complex.I * v.im) := by
    rw [Complex.ofReal_exp, ← Complex.exp_sub]
    congr 1
    apply Complex.ext <;> simp
  rw [e, ← Complex.exp_int_mul, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring
theorem lam_one (j : ℤ) (s d : ℂ) (h : ‖d‖ = 1) : lam n j s d = d ^ j := by
  unfold lam chC ab
  simp [h]
theorem lam_one' (j : ℤ) (s : ℂ) : lam n j s 1 = 1 := by
  simpa using lam_one (n := n) j s 1 (by simp)
theorem hasDerivAt_character_det_exp_inv (X : Matrix (Fin n) (Fin n) ℂ) : ∃ p q : ℝ, ∀ (j : ℤ) (s : ℂ), HasDerivAt (fun t : ℝ => lam n j s (dt (matrixExpGL X t)⁻¹))
    (-(Complex.I * j * p + (2 * s + ((n : ℂ) - 1)) * q)) 0 := by
  let x1 : SquareArraySpace ℂ n := (1 : Matrix (Fin n) (Fin n) ℂ)
  have hE : ∀ a b, DifferentiableAt ℝ (fun t : ℝ => (matrixExpGL X t).val a b) 0 := fun a b => by
    have c := cur X x1 0
    have c2 := (hasDerivAt_pi.1 ((hasDerivAt_pi.1 c) a)) b
    have e : (fun t : ℝ => act (matrixExpGL X t) x1 a b) = fun t : ℝ => (matrixExpGL X t).val a b := funext fun t => by
      show ((matrixExpGL X t).val * (1 : Matrix (Fin n) (Fin n) ℂ)) a b = _
      rw [Matrix.mul_one]
    rw [e] at c2
    exact c2.differentiableAt
  let D : ℝ → ℂ := fun t => dt (matrixExpGL X t)
  have dD : DifferentiableAt ℝ D 0 := by
    simp only [D, dt, Matrix.det_apply']
    exact DifferentiableAt.fun_sum fun σ _ => (DifferentiableAt.fun_finset_prod fun i _ => hE _ _).const_mul _
  have D0 : D 0 = 1 := by simp [D, dt, expG_zero]
  have hL := dD.hasDerivAt.clog_real (by rw [D0]; exact Complex.one_mem_slitPlane)
  set w := deriv D 0 / D 0
  let Lg : ℝ → ℂ := fun t => Complex.log (D t)
  have hre : HasDerivAt (fun t => ((Lg t).re : ℂ)) (w.re : ℂ) 0 := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hL).ofReal_comp
  have him : HasDerivAt (fun t => ((Lg t).im : ℂ)) (w.im : ℂ) 0 := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hL).ofReal_comp
  refine ⟨w.im, w.re, fun j s => ?_⟩
  have key : ∀ t : ℝ, dt (matrixExpGL X t)⁻¹ = Complex.exp (-Lg t) := fun t => by
    rw [Complex.exp_neg, Complex.exp_log (EuclideanFourierIntegrals.glDet_ne_zero _), EuclideanFourierIntegrals.glDet_inv]
  have e : (fun t : ℝ => lam n j s (dt (matrixExpGL X t)⁻¹)) = fun t : ℝ =>
      Complex.exp (Complex.I * j * (-((Lg t).im : ℂ)) + (2 * s + ((n : ℂ) - 1)) * (-((Lg t).re : ℂ))) := funext fun t => by
    rw [key, lam_exp]; simp
  rw [e]
  have := (((him.neg).const_mul (Complex.I * j)).add ((hre.neg).const_mul (2 * s + ((n : ℂ) - 1)))).cexp
  have z0 : Lg 0 = 0 := by simp [Lg, D0]
  refine this.congr_deriv ?_
  simp only [Pi.add_apply, Pi.neg_apply, z0, Complex.zero_re, Complex.zero_im, Complex.ofReal_zero, neg_zero, mul_zero, add_zero, Complex.exp_zero, one_mul]
  ring
end CyclicBaseChange.I.GodementJacquetPairing
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.I.GodementJacquetPairing
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.GodementSections
open ArchimedeanWhittakerTheory.SchwartzFiniteDifferences₂ (TwistedMatrixConvolution IsMultiplierOfExponent IsContinuousRapidlyDecreasing mj ph0 decayWeight_pos continuous_decayWeight exists_integrable_mj_integral_le isContinuousRapidlyDecreasing_schwartz SquareArraySpace whittaker_norm_le_gauge)
open SymplecticTransfer (rt)
open OnePlacePolynomialBounds (hM_ge hM_pos continuous_matrixHeight₂)
variable {n : ℕ}
theorem polyGaussian_dc (hP : PGF) {Ψ : SquareArraySpace ℂ n → ℂ} (h : PG Ψ) : IsContinuousRapidlyDecreasing Ψ ∧ Differentiable ℝ Ψ := by
  obtain ⟨T, rfl⟩ := ((hP.2 n n).1 Ψ h).1
  exact ⟨isContinuousRapidlyDecreasing_schwartz T, T.differentiable⟩
section pair
variable {φ f f' W W' : Fn n} {β σ α : ℝ} {lam : ℂ → ℂ} {Ψ : SquareArraySpace ℂ n → ℂ} {b' : Bool}
theorem auxiliary_relation (hw : IwasawaMeasureFormula) (hG : GT2) (hW : HasShiftedGauge 1 β W) (hW' : WhittakerWithSharpGauge b' α W') (αβ : α < β) (h2 : β < 1 / 2) (h0 : 0 ≤ β) (hβ : β < σ)
    (hl : IsMultiplierOfExponent n σ lam) (hf : IsContinuousRapidlyDecreasing Ψ) (x y : Gc n) :
    ∫ z, Ψ (EuclideanFourierIntegrals.mv z) * lam (dt z) * bt (rt (y * z) W) (rt x W') ∂μG ℂ n = bt (rt y (TwistedMatrixConvolution Ψ W lam)) (rt x W') := by
  cases n with
  | zero =>
    show ∫ z, Ψ (EuclideanFourierIntegrals.mv z) * lam (dt z) * (W (1 * (y * z)) * W' (1 * x)) ∂μG ℂ 0 = (∫ z, Ψ (EuclideanFourierIntegrals.mv z) * W (1 * y * z) * lam (dt z) ∂μG ℂ 0) * W' (1 * x)
    rw [← integral_mul_const]
    congr 1; funext z
    simp only [one_mul]; ring
  | succ n =>
    have := (hw ℂ n).1
    have cm : Continuous (em : Gc n → Gc (n + 1)) := ArchimedeanWhittakerTheory.ArchimedeanLocalIntegrands.em_cont
    obtain ⟨N, -, i2⟩ := hG.2 n (n + 1) (Nat.lt_succ_self n) β β 1 h0 h0 (by linarith)
    have e0 : (2 * ((1 : ℝ) - (((n + 1 : ℕ) : ℝ) - n))) = 0 := by push_cast; ring
    simp only [e0, Real.rpow_zero, mul_one] at i2
    have i3 : Integrable (fun t : Gc n => gg β N (em t) * gg β 0 (em t)) (νS ℂ n) := i2
    obtain ⟨A, A0, hA⟩ := whittaker_norm_le_gauge hW' αβ N
    obtain ⟨C0, r0, hC0⟩ := hG.1 (n + 1) β 0 h0
    obtain ⟨C1, r1, hC1⟩ := hG.1 (n + 1) β N h0
    have hi : Integrable (fun h : Gc n => gg β 0 (1 * (em h * y)) * ‖W' (em h * x)‖) (νS ℂ n) := by
      refine (i3.const_mul ((C0 * hM y ^ r0) * (A * (C1 * hM x ^ r1)))).mono' ?_ (.of_forall fun h => ?_)
      · exact (((ArchimedeanWhittakerTheory.SchwartzFiniteDifferences.continuous_gauge_gl₂ β 0).comp (continuous_const.mul (cm.mul continuous_const))).mul
          (hW'.cont.comp (cm.mul continuous_const)).norm).aestronglyMeasurable
      · rw [one_mul, Real.norm_of_nonneg (mul_nonneg (EuclideanFourierIntegrals.gauge_nonneg_gl _ _ _) (norm_nonneg _))]
        have a1 := hC0 (em h) y
        have a2 : ‖W' (em h * x)‖ ≤ A * (C1 * hM x ^ r1 * gg β N (em h)) := (hA _).trans (by gcongr; exact hC1 _ _)
        calc _ ≤ (C0 * hM y ^ r0 * gg β 0 (em h)) * (A * (C1 * hM x ^ r1 * gg β N (em h))) :=
              mul_le_mul a1 a2 (norm_nonneg _) ((EuclideanFourierIntegrals.gauge_nonneg_gl _ _ _).trans a1)
          _ = _ := by ring
    have := fubini_integral_smoothing_swap (w := fun h : Gc n => W' (em h * x)) (a := fun h : Gc n => em h * y) (Ψ := Ψ) (ArchimedeanWhittakerTheory.GodementSections.gauge_integrable_of_iwasawaMeasureFormula hw) hW h0 hβ hl hf (νS ℂ n)
      (cm.mul continuous_const).measurable (hW'.cont.comp (cm.mul continuous_const)).measurable hi
    show _ = ∫ h, TwistedMatrixConvolution Ψ W lam (em h * y) * W' (em h * x) ∂νS ℂ n
    rw [this]
    congr 1; funext z
    congr 1
    refine integral_congr_ae (.of_forall fun h => ?_)
    show W (em h * (y * z)) * W' (em h * x) = W (em h * y * z) * W' (em h * x)
    rw [mul_assoc]
theorem compactPairing_convolution_eq_whittakerPairing (hw : IwasawaMeasureFormula) (hG : GT2) (hf₁ : HasShiftedGauge (SymplecticTransfer.Jn n ℂ)⁻¹ β f) (hf₂ : Continuous f') (hW : HasShiftedGauge 1 β W) (hW' : WhittakerWithSharpGauge b' α W') (αβ : α < β)
    (h2 : β < 1 / 2) (h0 : 0 ≤ β) (hβ : β < σ) (hl : IsMultiplierOfExponent n σ lam) (hf : IsContinuousRapidlyDecreasing Ψ) {c : ℂ}
    (hc : ∀ x y, pr (rt y f) (rt x f') = c * bt (rt y W) (rt x W')) (x y : Gc n) :
    pr (rt y (TwistedMatrixConvolution Ψ f lam)) (rt x f') = c * bt (rt y (TwistedMatrixConvolution Ψ W lam)) (rt x W') := by
  have cK : Continuous fun k : MaximalCompactGL ℂ n => k.1 := continuous_subtype_val
  have hi : Integrable (fun k : MaximalCompactGL ℂ n => gg β 0 ((SymplecticTransfer.Jn n ℂ)⁻¹ * (k.1 * y)) * ‖f' (k.1 * x)‖) (hm _) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    exact ((ArchimedeanWhittakerTheory.SchwartzFiniteDifferences.continuous_gauge_gl₂ β 0).comp (continuous_const.mul (cK.mul continuous_const))).mul
      (hf₂.comp (cK.mul continuous_const)).norm
  have := fubini_integral_smoothing_swap (w := fun k : MaximalCompactGL ℂ n => f' (k.1 * x)) (a := fun k : MaximalCompactGL ℂ n => k.1 * y) (Ψ := Ψ) (ArchimedeanWhittakerTheory.GodementSections.gauge_integrable_of_iwasawaMeasureFormula hw) hf₁ h0 hβ hl hf (hm _)
    (cK.mul continuous_const).measurable (hf₂.comp (cK.mul continuous_const)).measurable hi
  show ∫ k : MaximalCompactGL ℂ n, TwistedMatrixConvolution Ψ f lam (k.1 * y) * f' (k.1 * x) ∂hm _ = _
  rw [this, ← auxiliary_relation hw hG hW hW' αβ h2 h0 hβ hl hf x y, ← integral_const_mul]
  congr 1; funext z
  have e : ∫ q : MaximalCompactGL ℂ n, f (q.1 * y * z) * f' (q.1 * x) ∂hm _ = pr (rt (y * z) f) (rt x f') := by
    refine integral_congr_ae (.of_forall fun q => ?_)
    show f (q.1 * y * z) * f' (q.1 * x) = f (q.1 * (y * z)) * f' (q.1 * x)
    rw [mul_assoc]
  rw [e, hc]; ring
end pair
theorem small_exponents_neg_parameter {α : ℝ} {μ : ℕ → ℂ} (h : Sm α μ n) : Sm α (-μ) n :=
  ⟨h.1, h.2.1, fun a ha => by simpa using h.2.2 a ha⟩
theorem convolution_mem_pairSpace (hw : IwasawaMeasureFormula) (hP : PGF) (hG : GT2) (hPI : PI) (hS : SB) (hR : Irr) {b l μ α} {j : ℤ} (hm : Sm α μ n)
    {u : Fn n × Fn n} (hu : u ∈ S b l μ n) {Ψ} (hΨ : PG Ψ) {s : ℂ} (hs : α < s.re) (hE : E l μ (TwistedMatrixConvolution Ψ u.1 (lam n j s))) :
    (TwistedMatrixConvolution Ψ u.1 (lam n j s), TwistedMatrixConvolution Ψ u.2 (lam n j s)) ∈ S b l μ n := by
  obtain ⟨c, c0, hc⟩ := hPI n
  obtain ⟨hEu, hWu, -⟩ := hS b l μ α n hm u hu
  obtain ⟨h0, h1, h2⟩ := id hm
  obtain ⟨β, αβ, βs, β2⟩ : ∃ β, α < β ∧ β < s.re ∧ β < 1 / 2 :=
    ⟨min ((α + s.re) / 2) ((α + 1 / 2) / 2), lt_min (by linarith) (by linarith),
      (min_le_left _ _).trans_lt (by linarith), (min_le_right _ _).trans_lt (by linarith)⟩
  have β0 : 0 ≤ β := by linarith
  have dΨ := (polyGaussian_dc hP hΨ).1
  have hl : IsMultiplierOfExponent n s.re (lam n j s) := lam_lm j s
  have gW : HasShiftedGauge 1 β u.2 := ga_one_of_wh hWu αβ
  have gf : HasShiftedGauge (SymplecticTransfer.Jn n ℂ)⁻¹ β u.1 := (ga_of_lsec h2 hEu.1).mono αβ.le
  refine (hR b l μ α n hm).2.2.1 _ _ c hE ⟨?_, ?_, fun ε ε0 => ?_⟩ (hc b l μ α hm) c0 fun u' hu' x y => ?_
  · exact wc (ArchimedeanWhittakerTheory.GodementSections.gauge_integrable_of_iwasawaMeasureFormula hw) gW β0 βs hl dΨ (lam_mul j s) (lam_c j s)
  · intro v hv g
    unfold TwistedMatrixConvolution
    rw [← integral_const_mul]
    congr 1; funext x
    rw [mul_assoc v g x, hWu.ne v hv]; ring
  · obtain ⟨β', a1, a2, a3⟩ : ∃ β', α < β' ∧ β' < s.re ∧ β' ≤ α + ε :=
      ⟨min ((α + s.re) / 2) (α + ε), lt_min (by linarith) (by linarith), (min_le_left _ _).trans_lt (by linarith), min_le_right _ _⟩
    obtain ⟨C, C0, hC⟩ := wb (ArchimedeanWhittakerTheory.GodementSections.gauge_integrable_of_iwasawaMeasureFormula hw) (ga_one_of_wh hWu a1) (by linarith) a2 dΨ
    refine ⟨C, fun g => (norm_integral_le_integral_norm _).trans ((hC _ hl g).trans ?_)⟩
    rw [one_mul]
    exact mul_le_mul_of_nonneg_left (whittakerGauge_mono a3 0 g) C0
  · obtain ⟨-, hW', -⟩ := hS (!b) (-l) (-μ) α n (small_exponents_neg_parameter hm) u' hu'
    have hE' := (hS (!b) (-l) (-μ) α n (small_exponents_neg_parameter hm) u' hu').1
    exact compactPairing_convolution_eq_whittakerPairing hw hG gf hE'.1.1 gW hW' αβ β2 β0 βs hl dΨ (fun x y => hc b l μ α hm u hu u' hu' x y) x y
end CyclicBaseChange.I.GodementJacquetPairing
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.I.GodementJacquetPairing
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.GodementSections
open ArchimedeanWhittakerTheory.SchwartzFiniteDifferences₂ (TwistedMatrixConvolution IsMultiplierOfExponent IsContinuousRapidlyDecreasing mj ph0 decayWeight_pos continuous_decayWeight exists_integrable_mj_integral_le isContinuousRapidlyDecreasing_schwartz SquareArraySpace whittaker_norm_le_gauge)
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL.Loc (expG_add expG_zero continuous_expG expG_val)
variable {n : ℕ}
theorem gJ1 (hw : IwasawaMeasureFormula) (hP : PGF) (hK : KP) (hS : SB) (hG : GT2) (hPI : PI) (hSp : Span) (hR : Irr) (hT : Tate) : GJ1 := by
  intro b l μ α j n hm u hu Ψ hΨ
  obtain ⟨hEu, hWu, -⟩ := hS b l μ α n hm u hu
  obtain ⟨t1, t2, t3⟩ := hT n l μ α j hm
  obtain ⟨d, hd⟩ := t1 Ψ u.1 hΨ hEu.1
  obtain ⟨-, -, -, -, k5, -⟩ := (hK n).2.2.2 l μ
  obtain ⟨r, e, h, he, hx⟩ := k5 d
  choose z hz using fun i => t2 Ψ u.1 (h i) hΨ hEu (he i).2.2.1
  choose W hW using fun i => hSp b l μ α n hm (e i) (he i).1
  refine ⟨fun s => ∑ i, z i s • (e i, W i), r, fun i => (e i, W i), z, fun i => ⟨hW i, (hz i).1⟩, fun s => rfl, fun s hs => ?_⟩
  have hEs : E l μ (TwistedMatrixConvolution Ψ u.1 (lam n j s)) := ⟨(hd s hs).1, d, (hd s hs).2⟩
  have hM := convolution_mem_pairSpace hw hP hG hPI hS hR hm hu hΨ hs hEs
  set Pv : Fn n × Fn n := (TwistedMatrixConvolution Ψ u.1 (lam n j s), TwistedMatrixConvolution Ψ u.2 (lam n j s)) with hPv
  have hD : (∑ i, z i s • (e i, W i)) - iZ l μ n j s • Pv ∈ S b l μ n :=
    sub_mem (sum_mem fun i _ => Submodule.smul_mem _ _ (hW i)) (Submodule.smul_mem _ _ hM)
  have d1 : ((∑ i, z i s • (e i, W i)) - iZ l μ n j s • Pv).1 = 0 := by
    have ex := hx _ (hd s hs).1 (hd s hs).2
    have : (∑ i, z i s • e i) = iZ l μ n j s • TwistedMatrixConvolution Ψ u.1 (lam n j s) := by
      conv_rhs => rw [ex]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [(hz i).2 s hs, smul_smul]
    simp only [Prod.fst_sub, Prod.fst_sum, Prod.smul_fst, hPv]
    rw [this, sub_self]
  have d2 := ((hR b l μ α n hm).1 _ hD).1 d1
  exact sub_eq_zero.1 (Prod.ext d1 d2)
theorem idt {F : ℂ → ℂ} (hF : Differentiable ℂ F) {α : ℝ} (h : ∀ s : ℂ, α < s.re → F s = 0) (s₀ : ℂ) : F s₀ = 0 := by
  have a : AnalyticOnNhd ℂ F univ := fun z _ => hF.analyticAt z
  have ev : F =ᶠ[𝓝 ((α + 1 : ℝ) : ℂ)] 0 := by
    have o : IsOpen {s : ℂ | α < s.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [o.mem_nhds (by simp)] with s hs using h s hs
  exact a.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ _) ev (mem_univ s₀)
theorem ent {r : ℕ} {v : Fin r → Fn n × Fn n} {c : Fin r → ℂ → ℂ} {V : ℂ → Fn n × Fn n} (hc : ∀ i, Differentiable ℂ (c i))
    (hV : ∀ s, V s = ∑ i, c i s • v i) (Λ : Fn n → ℂ) (hΛ : ∀ a : Fin r → ℂ, Λ (∑ i, a i • (v i).1) = ∑ i, a i * Λ (v i).1) :
    Differentiable ℂ fun s => Λ (V s).1 := by
  have e : ∀ s, (V s).1 = ∑ i, c i s • (v i).1 := fun s => by rw [hV]; simp [Prod.fst_sum]
  simp only [e, hΛ]
  exact Differentiable.fun_sum fun i _ => (hc i).mul_const _
theorem ev_sum {r : ℕ} (f : Fin r → Fn n) (g : Gc n) (a : Fin r → ℂ) : (∑ i, a i • f i) g = ∑ i, a i * f i g := by
  simp [Finset.sum_apply]
theorem prI {f h : Fn n} (hf : Continuous f) (hh : Continuous h) : Integrable (fun k : MaximalCompactGL ℂ n => f k * h k) (hm _) :=
  Continuous.integrable_of_hasCompactSupport ((hf.comp continuous_subtype_val).mul (hh.comp continuous_subtype_val))
    (HasCompactSupport.of_compactSpace _)
theorem compactPairing_sum_left {r : ℕ} (f : Fin r → Fn n) (hf : ∀ i, Continuous (f i)) {h : Fn n} (hh : Continuous h) (a : Fin r → ℂ) :
    pr (∑ i, a i • f i) h = ∑ i, a i * pr (f i) h := by
  unfold pr
  calc ∫ k : MaximalCompactGL ℂ n, (∑ i, a i • f i) k * h k ∂hm _ = ∫ k : MaximalCompactGL ℂ n, ∑ i, a i * (f i k * h k) ∂hm _ := by
        congr 1; funext k; rw [ev_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ i, ∫ k : MaximalCompactGL ℂ n, a i * (f i k * h k) ∂hm _ := integral_finset_sum _ fun i _ => (prI (hf i) hh).const_mul _
    _ = _ := by simp only [integral_const_mul]
theorem compactPairing_smul_left (a : ℂ) (f h : Fn n) : pr (a • f) h = a * pr f h := by
  unfold pr
  rw [← integral_const_mul]
  congr 1; funext k
  simp only [Pi.smul_apply, smul_eq_mul]; ring
theorem zeta_family_fst_eq {b l μ α j} {u : Fn n × Fn n} {Ψ V} (h : ZV b l μ α j u Ψ V) {s : ℂ} (hs : α < s.re) :
    (V s).1 = iZ l μ n j s • TwistedMatrixConvolution Ψ u.1 (lam n j s) := by
  obtain ⟨r, v, c, -, -, h3⟩ := h
  rw [h3 s hs]; rfl
theorem zetaVector_mem {b l μ α j} {u : Fn n × Fn n} {Ψ V} (h : ZV b l μ α j u Ψ V) (s : ℂ) : V s ∈ S b l μ n := by
  obtain ⟨r, v, c, h1, h2, -⟩ := h
  rw [h2]
  exact sum_mem fun i _ => Submodule.smul_mem _ _ (h1 i).1
theorem zk {b l μ α j} {u : Fn n × Fn n} {Ψ V V'} {k : Gc n} (hk : k ∈ MaximalCompactGL ℂ n) (h : ZV b l μ α j u Ψ V)
    (h' : ZV b l μ α j u (fun x => Ψ (act k⁻¹ x)) V') (s₀ : ℂ) : rt k (V s₀).1 = ((dt k⁻¹ ^ j : ℂ)) • (V' s₀).1 := by
  funext g
  have nk : ‖dt k⁻¹‖ = 1 := ArchimedeanWhittakerTheory.Jac.K_det (inv_mem hk)
  have main : (fun s => (V s).1 (g * k) - (dt k⁻¹ ^ j : ℂ) * (V' s).1 g) s₀ = 0 := by
    refine idt (F := fun s => (V s).1 (g * k) - (dt k⁻¹ ^ j : ℂ) * (V' s).1 g) (α := α) ?_ (fun s hs => ?_) s₀
    · obtain ⟨r, v, c, h1, h2, -⟩ := id h
      obtain ⟨r', v', c', h1', h2', -⟩ := id h'
      exact (ent (fun i => (h1 i).2) h2 (fun f => f (g * k)) (ev_sum _ _)).sub
        ((ent (fun i => (h1' i).2) h2' (fun f => f g) (ev_sum _ _)).const_mul _)
    · show (V s).1 (g * k) - (dt k⁻¹ ^ j : ℂ) * (V' s).1 g = 0
      rw [zeta_family_fst_eq h hs, zeta_family_fst_eq h' hs]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [Wp_sh (lam_mul j s), lam_one _ _ _ nk]; ring
  exact sub_eq_zero.1 main
theorem oneParameterSubgroup_inv (X : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) : (matrixExpGL X t)⁻¹ = matrixExpGL (-X) t := by
  have e : matrixExpGL (-X) t = matrixExpGL X (-t) := Units.ext (by rw [expG_val, expG_val]; congr 1; simp)
  rw [e]
  refine inv_eq_of_mul_eq_one_right ?_
  rw [← expG_add, add_neg_cancel, expG_zero]
theorem hasDerivAt_Wp_mul_expG {φ : Fn n} {T : Gc n} {β σ : ℝ} {lam : ℂ → ℂ} {Ψ Ψ' : SquareArraySpace ℂ n → ℂ} (hI : GaugeIntegrability₂) (h : HasShiftedGauge T β φ) (h0 : 0 ≤ β) (hβ : β < σ)
    (hl : IsMultiplierOfExponent n σ lam) (hd : Differentiable ℝ Ψ) (hf : IsContinuousRapidlyDecreasing Ψ) (hf' : IsContinuousRapidlyDecreasing Ψ') (hm : ∀ a b : ℂ, lam (a * b) = lam a * lam b) (h1 : lam 1 = 1)
    (X : Matrix (Fin n) (Fin n) ℂ) (hY : ∀ x : SquareArraySpace ℂ n, fderiv ℝ Ψ x ((-X * of x : Matrix (Fin n) (Fin n) ℂ) : SquareArraySpace ℂ n) = Ψ' x)
    {a : ℂ} (ha : HasDerivAt (fun t : ℝ => lam (dt (matrixExpGL X t)⁻¹)) a 0) (g : Gc n) :
    HasDerivAt (fun t : ℝ => TwistedMatrixConvolution Ψ φ lam (g * matrixExpGL X t)) (TwistedMatrixConvolution Ψ' φ lam g + a * TwistedMatrixConvolution Ψ φ lam g) 0 := by
  have e : (fun t : ℝ => TwistedMatrixConvolution Ψ φ lam (g * matrixExpGL X t)) = fun t : ℝ => lam (dt (matrixExpGL X t)⁻¹) * TwistedMatrixConvolution (fun x => Ψ (act (matrixExpGL (-X) t) x)) φ lam g :=
    funext fun t => by rw [Wp_sh hm, oneParameterSubgroup_inv]
  rw [e]
  have := ha.mul (wd hI h h0 hβ hl hd hf hf' (-X) hY g)
  refine this.congr_deriv ?_
  have e0 : (fun x => Ψ (act (matrixExpGL (-X) 0) x)) = Ψ := funext fun x => by rw [expG_zero, act_one]
  have e1 : dt (matrixExpGL X 0)⁻¹ = 1 := by simp [expG_zero, dt]
  simp only [e0, e1, h1]
  ring
theorem lieDerivative_add {f h : Fn n} {X : Matrix (Fin n) (Fin n) ℂ} {g : Gc n} (a : DifferentiableAt ℝ (fun t : ℝ => f (g * matrixExpGL X t)) 0)
    (b : DifferentiableAt ℝ (fun t : ℝ => h (g * matrixExpGL X t)) 0) :
    lieDerivativeAlong (MonoidHom.id _) X (f + h) g = lieDerivativeAlong (MonoidHom.id _) X f g + lieDerivativeAlong (MonoidHom.id _) X h g :=
  (a.hasDerivAt.add b.hasDerivAt).deriv
theorem lieDerivative_smul₂ {f : Fn n} {X : Matrix (Fin n) (Fin n) ℂ} {g : Gc n} (c : ℂ) (a : DifferentiableAt ℝ (fun t : ℝ => f (g * matrixExpGL X t)) 0) :
    lieDerivativeAlong (MonoidHom.id _) X (c • f) g = c * lieDerivativeAlong (MonoidHom.id _) X f g :=
  (a.hasDerivAt.const_mul c).deriv
theorem lieDerivative_sum_smul {r : ℕ} (f : Fin r → Fn n) {X : Matrix (Fin n) (Fin n) ℂ} {g : Gc n}
    (hd : ∀ i, DifferentiableAt ℝ (fun t : ℝ => f i (g * matrixExpGL X t)) 0) (a : Fin r → ℂ) :
    lieDerivativeAlong (MonoidHom.id _) X (∑ i, a i • f i) g = ∑ i, a i * lieDerivativeAlong (MonoidHom.id _) X (f i) g := by
  have := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (hd i).hasDerivAt.const_mul (a i)
  have e : (fun t : ℝ => (∑ i, a i • f i) (g * (MonoidHom.id _) (matrixExpGL X t))) = fun t : ℝ => ∑ i, a i * f i (g * matrixExpGL X t) :=
    funext fun t => ev_sum _ _ _
  show deriv (fun t : ℝ => (∑ i, a i • f i) (g * (MonoidHom.id _) (matrixExpGL X t))) 0 = _
  rw [e]
  exact this.deriv
end CyclicBaseChange.I.GodementJacquetPairing
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.I.GodementJacquetPairing
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.GodementSections
open ArchimedeanWhittakerTheory.SchwartzFiniteDifferences₂ (TwistedMatrixConvolution IsMultiplierOfExponent IsContinuousRapidlyDecreasing mj ph0 decayWeight_pos continuous_decayWeight exists_integrable_mj_integral_le isContinuousRapidlyDecreasing_schwartz SquareArraySpace whittaker_norm_le_gauge)
open SymplecticTransfer (rt)
variable {n : ℕ}
theorem zl (hw : IwasawaMeasureFormula) (hP : PGF) (hS : SB) (hA : Ana) {b l μ α j} (hm : Sm α μ n) {u : Fn n × Fn n} (hu : u ∈ S b l μ n)
    {Ψ Ψ' V V'} (hΨ : PG Ψ) (hΨ' : PG Ψ') (X : Matrix (Fin n) (Fin n) ℂ)
    (hY : ∀ x : SquareArraySpace ℂ n, fderiv ℝ Ψ x ((-X * of x : Matrix (Fin n) (Fin n) ℂ) : SquareArraySpace ℂ n) = Ψ' x)
    (h : ZV b l μ α j u Ψ V) (h' : ZV b l μ α j u Ψ' V') (s₀ : ℂ) :
    ∃ a : ℂ, lieDerivativeAlong (MonoidHom.id _) X (V s₀).1 = (V' s₀).1 + a • (V s₀).1 := by
  obtain ⟨p, q, hpq⟩ := hasDerivAt_character_det_exp_inv X
  let A : ℂ → ℂ := fun s => -(Complex.I * j * p + (2 * s + ((n : ℂ) - 1)) * q)
  refine ⟨A s₀, ?_⟩
  funext g
  obtain ⟨hEu, hWu, -⟩ := hS b l μ α n hm u hu
  have main : (fun s => lieDerivativeAlong (MonoidHom.id _) X (V s).1 g - (V' s).1 g - A s * (V s).1 g) s₀ = 0 := by
    refine idt (F := fun s => lieDerivativeAlong (MonoidHom.id _) X (V s).1 g - (V' s).1 g - A s * (V s).1 g) (α := α) ?_ (fun s hs => ?_) s₀
    · obtain ⟨r, v, c, h1, h2, -⟩ := id h
      obtain ⟨r', v', c', h1', h2', -⟩ := id h'
      have dA : Differentiable ℂ A := by fun_prop
      have hd : ∀ i, DifferentiableAt ℝ (fun t : ℝ => (v i).1 (g * matrixExpGL X t)) 0 := fun i =>
        (hA n l μ).1 _ (hS b l μ α n hm _ (h1 i).1).1 X g
      exact ((ent (fun i => (h1 i).2) h2 (fun f => lieDerivativeAlong (MonoidHom.id _) X f g) (lieDerivative_sum_smul _ hd)).sub
        (ent (fun i => (h1' i).2) h2' (fun f => f g) (ev_sum _ _))).sub
        (dA.mul (ent (fun i => (h1 i).2) h2 (fun f => f g) (ev_sum _ _)))
    · show lieDerivativeAlong (MonoidHom.id _) X (V s).1 g - (V' s).1 g - A s * (V s).1 g = 0
      obtain ⟨β, a1, a2⟩ : ∃ β, α ≤ β ∧ β < s.re := ⟨α, le_rfl, hs⟩
      have hd := hasDerivAt_Wp_mul_expG (φ := u.1) (gauge_integrable_of_iwasawaMeasureFormula hw) ((ga_of_lsec hm.2.2 hEu.1).mono a1) (hm.1.trans a1) a2 (lam_lm j s) (polyGaussian_dc hP hΨ).2 (polyGaussian_dc hP hΨ).1
        (polyGaussian_dc hP hΨ').1 (lam_mul j s) (lam_one' j s) X hY (hpq j s) g
      rw [zeta_family_fst_eq h hs, zeta_family_fst_eq h' hs]
      have : lieDerivativeAlong (MonoidHom.id _) X (iZ l μ n j s • TwistedMatrixConvolution Ψ u.1 (lam n j s)) g = iZ l μ n j s * _ := (hd.const_mul _).deriv
      rw [this]
      simp only [Pi.smul_apply, smul_eq_mul, A]
      ring
  have := sub_eq_zero.1 main
  have := sub_eq_iff_eq_add.1 this
  rw [this]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring
theorem gJ2 (hw : IwasawaMeasureFormula) (hP : PGF) (hK : KP) (hS : SB) (hG : GT2) (hPI : PI) (hSp : Span) (hR : Irr) (hT : Tate) (h1 : GJ1) (hA : Ana) : GJ2 := by
  intro b l μ α j n s₀ hm
  let 𝓥 := Submodule.span ℂ {v | ∃ u ∈ S b l μ n, ∃ Ψ V, PG Ψ ∧ ZV b l μ α j u Ψ V ∧ v = V s₀}
  let U : Submodule ℂ (Fn n) := 𝓥.map (LinearMap.fst ℂ (Fn n) (Fn n))
  have hVS : 𝓥 ≤ S b l μ n := Submodule.span_le.2 (by
    rintro _ ⟨u, hu, Ψ, V, hΨ, hZ, rfl⟩
    exact zetaVector_mem hZ s₀)
  have hE : ∀ v ∈ 𝓥, E l μ v.1 := fun v hv => (hS b l μ α n hm v (hVS hv)).1
  have memU : ∀ v ∈ 𝓥, v.1 ∈ U := fun v hv => Submodule.mem_map.2 ⟨v, hv, rfl⟩
  have gen : ∀ {u Ψ V}, u ∈ S b l μ n → PG Ψ → ZV b l μ α j u Ψ V → (V s₀).1 ∈ U := fun hu hΨ hZ =>
    memU _ (Submodule.subset_span ⟨_, hu, _, _, hΨ, hZ, rfl⟩)
  have hKs : ∀ k ∈ MaximalCompactGL ℂ n, ∀ v ∈ 𝓥, rt k v.1 ∈ U := by
    intro k hk v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨u, hu, Ψ, V, hΨ, hZ, rfl⟩ := hv
      have hΨk : PG fun x => Ψ (act k⁻¹ x) := by
        have := ((hP.2 n n).1 Ψ hΨ).2.1 k⁻¹ (inv_mem hk) 1 (one_mem _)
        have e : (fun x : SquareArraySpace ℂ n => Ψ (act k⁻¹ x)) = fun x : SquareArraySpace ℂ n => Ψ ((k⁻¹).val * of x * (1 : Gc n).val : Matrix _ _ ℂ) :=
          funext fun x => by rw [Units.val_one, Matrix.mul_one]; rfl
        rw [e]; exact this
      obtain ⟨V', hV'⟩ := h1 b l μ α j n hm u hu _ hΨk
      rw [zk hk hZ hV']
      exact U.smul_mem _ (gen hu hΨk hV')
    | zero => exact U.zero_mem
    | add x y _ _ hx hy => exact U.add_mem hx hy
    | smul a x _ hx => exact U.smul_mem a hx
  have hL : ∀ X, ∀ v ∈ 𝓥, lieDerivativeAlong (MonoidHom.id _) X v.1 ∈ U := by
    intro X v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨u, hu, Ψ, V, hΨ, hZ, rfl⟩ := hv
      obtain ⟨Ψ', hΨ', hY⟩ := ((hP.2 n n).1 Ψ hΨ).2.2 (-X)
      obtain ⟨V', hV'⟩ := h1 b l μ α j n hm u hu _ hΨ'
      obtain ⟨a, ha⟩ := zl hw hP hS hA hm hu hΨ hΨ' X hY hZ hV' s₀
      rw [ha]
      exact U.add_mem (gen hu hΨ' hV') (U.smul_mem _ (gen hu hΨ hZ))
    | zero =>
      have : lieDerivativeAlong (MonoidHom.id _) X ((0 : Fn n × Fn n).1) = 0 := funext fun g => by simp [lieDerivativeAlong]
      rw [this]; exact U.zero_mem
    | add x y hx' hy' hx hy =>
      have : lieDerivativeAlong (MonoidHom.id _) X (x + y).1 = lieDerivativeAlong (MonoidHom.id _) X x.1 + lieDerivativeAlong (MonoidHom.id _) X y.1 := funext fun g =>
        lieDerivative_add ((hA n l μ).1 _ (hE x hx') X g) ((hA n l μ).1 _ (hE y hy') X g)
      rw [this]; exact U.add_mem hx hy
    | smul a x hx' hx =>
      have : lieDerivativeAlong (MonoidHom.id _) X (a • x).1 = a • lieDerivativeAlong (MonoidHom.id _) X x.1 := funext fun g =>
        lieDerivative_smul₂ a ((hA n l μ).1 _ (hE x hx') X g)
      rw [this]; exact U.smul_mem a hx
  have hU : ∀ f ∈ U, E l μ f ∧ (∀ k ∈ MaximalCompactGL ℂ n, rt k f ∈ U) ∧ ∀ X, lieDerivativeAlong (MonoidHom.id _) X f ∈ U := fun f hf => by
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.1 hf
    exact ⟨hE v hv, fun k hk => hKs k hk v hv, fun X => hL X v hv⟩
  obtain ⟨f₀, hf₀, n₀⟩ : ∃ f₀ ∈ U, f₀ ≠ 0 := by
    obtain ⟨-, t2, t3⟩ := hT n l μ α j hm
    obtain ⟨Ψ, f, h, z, hΨ, hf, hh, hz, z0⟩ := t3 s₀
    obtain ⟨W, hW⟩ := hSp b l μ α n hm f hf
    obtain ⟨V, hV⟩ := h1 b l μ α j n hm _ hW Ψ hΨ
    refine ⟨_, gen hW hΨ hV, fun e => z0 ?_⟩
    have main : (fun s => pr (V s).1 h - z s) s₀ = 0 := by
      refine idt (F := fun s => pr (V s).1 h - z s) (α := α) ?_ (fun s hs => ?_) s₀
      · obtain ⟨r, v, c, h1', h2, -⟩ := id hV
        exact (ent (fun i => (h1' i).2) h2 (fun g => pr g h)
          (compactPairing_sum_left _ (fun i => (hS b l μ α n hm _ (h1' i).1).1.1.1) hh.1.1)).sub hz.1
      · show pr (V s).1 h - z s = 0
        rw [zeta_family_fst_eq hV hs, compactPairing_smul_left, hz.2 s hs, sub_self]
    have m2 : pr (V s₀).1 h = z s₀ := sub_eq_zero.1 main
    rw [← m2, e]
    simp [pr]
  have hO : ∀ h, E (-l) (-μ) h → (∀ f ∈ U, pr f h = 0) → h = 0 := fun h hh hp => by
    have o := (hA n l μ).2 U hU h hh hp f₀ hf₀
    have li : LinearIndependent ℂ (fun _ : Fin 1 => f₀) := by
      rw [linearIndependent_unique_iff]; exact n₀
    have := (hR b l μ α n hm).2.2.2.2.1 1 (fun _ => f₀) (fun _ => h) li (fun _ => ⟨(hU _ hf₀).1, hh⟩)
      (fun x => by simpa using o x) 0
    exact this
  have hAll := ((hK n).2.2.2 l μ).2.2.2.2.2 U (fun f hf => ⟨(hU f hf).1, (hU f hf).2.1⟩) hO
  intro u hu
  obtain ⟨v, hv, hvf⟩ := Submodule.mem_map.1 (hAll u.1 (hS b l μ α n hm u hu).1)
  have hvf' : v.1 = u.1 := hvf
  have hD : u - v ∈ S b l μ n := sub_mem hu (hVS hv)
  have d1 : (u - v).1 = 0 := by simp [hvf']
  have d2 := ((hR b l μ α n hm).1 _ hD).1 d1
  have : u = v := sub_eq_zero.1 (Prod.ext d1 d2)
  rw [this]; exact hv
end CyclicBaseChange.I.GodementJacquetPairing
end
end
section
noncomputable section
namespace CyclicBaseChange.I
theorem gJ1 (hI : ArchimedeanWhittakerTheory.GodementSections.IwasawaMeasureFormula) (hP : PGF) (hK : KP) (hS : SB) (hG : GT2) (hPI : PI) (hSp : Span) (hR : Irr) (hT : Tate) : GJ1 :=
  GodementJacquetPairing.gJ1 hI hP hK hS hG hPI hSp hR hT
theorem gJ2 (hI : ArchimedeanWhittakerTheory.GodementSections.IwasawaMeasureFormula) (hP : PGF) (hK : KP) (hS : SB) (hG : GT2) (hPI : PI) (hSp : Span) (hR : Irr) (hT : Tate) (h1 : GJ1) (hA : Ana) : GJ2 :=
  GodementJacquetPairing.gJ2 hI hP hK hS hG hPI hSp hR hT h1 hA
end CyclicBaseChange.I
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal Matrix.Norms.Operator
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace CyclicBaseChange.I.OnePlacePolynomialBounds
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory
open LocalHarmonicAnalysis.Lr (MaximalCompactGL isProbabilityMeasure_hm)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular)
open SymplecticTransfer (rt)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def compactAverageAtPlace (v : CP K) (p : Fn n) (F : ArchimedeanGL₃ K n → ℂ) (g : ArchimedeanGL₃ K n) : ℂ := ∫ k : MaximalCompactGL ℂ n, p k * F (g * at1 v k) ∂LocalHarmonicAnalysis.Lr.hm _
theorem continuous_embedAtPlace (v : CP K) : Continuous (at1 v : Gc n → ArchimedeanGL₃ K n) :=
  continuous_const.prodMk (continuous_pi fun w => by
    by_cases h : w = v
    · subst h; exact continuous_id.congr fun x => by simp
    · simpa [Pi.mulSingle_eq_of_ne h] using continuous_const)
theorem embedAtPlace_one (v : CP K) : at1 v (1 : Gc n) = 1 := Prod.ext rfl (Pi.mulSingle_one v)
theorem continuous_compactAverageAtPlace (v : CP K) {p : Fn n} {F : ArchimedeanGL₃ K n → ℂ} (hp : Continuous p) (hF : Continuous F) : Continuous (compactAverageAtPlace v p F) := by
  have := isProbabilityMeasure_hm (MaximalCompactGL ℂ n)
  have h := continuous_parametric_integral_of_continuous (μ := LocalHarmonicAnalysis.Lr.hm (MaximalCompactGL ℂ n)) (X := ArchimedeanGL₃ K n) (Y := MaximalCompactGL ℂ n)
    (f := fun g k => p k * F (g * at1 v k)) (by
      refine (hp.comp (continuous_subtype_val.comp continuous_snd)).mul (hF.comp (continuous_fst.mul ?_))
      exact (continuous_embedAtPlace v).comp (continuous_subtype_val.comp continuous_snd)) (s := univ) isCompact_univ
  have h' : Continuous fun g : ArchimedeanGL₃ K n => ∫ k : MaximalCompactGL ℂ n, p k * F (g * at1 v k) ∂LocalHarmonicAnalysis.Lr.hm _ := by simpa using h
  exact h'
theorem exists_bound_norm_and_ht_on_KK (v : CP K) {p : Fn n} (hp : Continuous p) : ∃ B H : ℝ, 0 ≤ B ∧ 0 ≤ H ∧ ∀ k : MaximalCompactGL ℂ n, ‖p k‖ ≤ B ∧ ht (at1 v k.1 : ArchimedeanGL₃ K n) ≤ H := by
  have c1 : Continuous fun k : MaximalCompactGL ℂ n => p k.1 := hp.comp continuous_subtype_val
  have c2 : Continuous fun k : MaximalCompactGL ℂ n => ht (at1 v k.1 : ArchimedeanGL₃ K n) := ht_cont.comp ((continuous_embedAtPlace v).comp continuous_subtype_val)
  obtain ⟨B, hB⟩ := (isCompact_univ (X := MaximalCompactGL ℂ n)).exists_bound_of_continuousOn c1.continuousOn
  obtain ⟨H, hH⟩ := (isCompact_univ (X := MaximalCompactGL ℂ n)).exists_bound_of_continuousOn c2.continuousOn
  refine ⟨B, H, (norm_nonneg _).trans (hB 1 (mem_univ _)), (norm_nonneg _).trans (hH 1 (mem_univ _)), fun k => ⟨hB k (mem_univ _), ?_⟩⟩
  exact (le_abs_self _).trans (hH k (mem_univ _))
theorem pb_compactAverageAtPlace (v : CP K) {p : Fn n} {F : ArchimedeanGL₃ K n → ℂ} (hp : Continuous p) (hF : ArchimedeanWhittakerTheory.IsPolynomiallyBounded F) : ArchimedeanWhittakerTheory.IsPolynomiallyBounded (compactAverageAtPlace v p F) := by
  have hpr := isProbabilityMeasure_hm (MaximalCompactGL ℂ n)
  obtain ⟨B, H, b0, h0, hb⟩ := exists_bound_norm_and_ht_on_KK v hp
  obtain ⟨C, r, h⟩ := hF
  have c0 : 0 ≤ C := ArchimedeanHeightBounds.C_nonneg (f := F) h
  refine ⟨B * (C * H ^ r), r, fun g => ?_⟩
  have hk : ∀ k : MaximalCompactGL ℂ n, ‖p k * F (g * at1 v k)‖ ≤ B * (C * H ^ r) * ht g ^ r := fun k => by
    rw [norm_mul]
    have e1 := (hb k).1
    have e3 : ht (g * at1 v k.1) ≤ ht g * H := (ArchimedeanWhittakerTheory.ht_mul _ _).trans (mul_le_mul_of_nonneg_left (hb k).2 (ArchimedeanWhittakerTheory.ht_pos _).le)
    have e2 : ht (g * at1 v k.1) ^ r ≤ (ht g * H) ^ r := pow_le_pow_left₀ (ArchimedeanWhittakerTheory.ht_pos _).le e3 r
    have e4 : ‖F (g * at1 v k.1)‖ ≤ C * (ht g * H) ^ r := (h _).trans (mul_le_mul_of_nonneg_left e2 c0)
    have e5 : ‖p k‖ * ‖F (g * at1 v k.1)‖ ≤ B * (C * (ht g * H) ^ r) := mul_le_mul e1 e4 (norm_nonneg _) b0
    refine e5.trans_eq ?_
    rw [mul_pow]; ring
  have e := norm_integral_le_of_norm_le_const (μ := LocalHarmonicAnalysis.Lr.hm (MaximalCompactGL ℂ n)) (.of_forall hk)
  simpa [compactAverageAtPlace] using e
theorem unipotentEquivariant_compactAverageAtPlace (v : CP K) {p : Fn n} {F : ArchimedeanGL₃ K n → ℂ} {b} (hF : ArchimedeanWhittakerTheory.IsArchimedeanUnipotentEquivariant b F) : ArchimedeanWhittakerTheory.IsArchimedeanUnipotentEquivariant b (compactAverageAtPlace v p F) := fun u hu g => by
  simp only [compactAverageAtPlace, mul_assoc, hF u hu, ← integral_const_mul]
  congr 1; funext k; ring
theorem sect_compactAverageAtPlace (v : CP K) {p : Fn n} {F : ArchimedeanGL₃ K n → ℂ} {e l μ} (hp : Continuous p) (hF : Sect e l μ F) : Sect e l μ (compactAverageAtPlace v p F) :=
  ⟨continuous_compactAverageAtPlace v hp hF.1, fun b g hb => by
    simp only [compactAverageAtPlace, mul_assoc, hF.2 b _ hb, ← integral_const_mul]
    congr 1; funext k; ring⟩
theorem sum_le_op (x : Matrix (Fin n) (Fin n) ℂ) : ∑ i, ∑ j, ‖x i j‖ ≤ n * ‖x‖ := by
  have h : ∀ i, ∑ j, ‖x i j‖ ≤ ‖x‖ := fun i => by
    rw [Matrix.linfty_opNorm_def]
    have : ∑ j, ‖x i j‖₊ ≤ Finset.univ.sup fun i => ∑ j, ‖x i j‖₊ :=
      Finset.le_sup (f := fun i => ∑ j, ‖x i j‖₊) (Finset.mem_univ i)
    simpa only [NNReal.coe_sum, coe_nnnorm] using NNReal.coe_le_coe.2 this
  calc _ ≤ ∑ i : Fin n, ‖x‖ := Finset.sum_le_sum fun i _ => h i
    _ = _ := by simp
theorem norm_component_le_norm (x : ArchimedeanGL₃ K n) (v : CP K) : ‖(x.2 v).val‖ ≤ ‖rI x‖ :=
  (norm_le_pi_norm (rI x).2 v).trans (le_max_right _ _)
theorem hM_le_mul_ht (x : ArchimedeanGL₃ K n) (v : CP K) : hM (x.2 v) ≤ (1 + n) * ht x := by
  have a := sum_le_op (x.2 v).val
  have b := sum_le_op (x.2 v)⁻¹.val
  have c := norm_component_le_norm x v
  have d : ‖(x.2 v)⁻¹.val‖ ≤ ‖rI x⁻¹‖ := norm_component_le_norm x⁻¹ v
  have e : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have f := norm_nonneg (rI x)
  have g := norm_nonneg (rI x⁻¹)
  unfold hM ht
  nlinarith [mul_le_mul_of_nonneg_left c e, mul_le_mul_of_nonneg_left d e]
end CyclicBaseChange.I.OnePlacePolynomialBounds
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal Matrix.Norms.Operator
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace CyclicBaseChange.I.OnePlacePolynomialBounds
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory
open LocalHarmonicAnalysis.Lr (MaximalCompactGL isProbabilityMeasure_hm)
open SymplecticTransfer (rt)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem haar_rightI (ν : Measure (ArchimedeanGL₃ K n)) [ν.IsHaarMeasure] : ν.IsMulRightInvariant := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : Subsingleton (ArchimedeanGL₃ K 0) := by
      refine ⟨fun a b => Prod.ext (funext fun w => ?_) (funext fun w => ?_)⟩ <;>
        exact Units.ext (Subsingleton.elim _ _)
    exact ⟨fun g => by rw [show (fun x : ArchimedeanGL₃ K 0 => x * g) = id from funext fun _ => Subsingleton.elim _ _, Measure.map_id]⟩
  · haveI : NeZero n := ⟨hn.ne'⟩
    let μ1 : Measure (LocalHarmonicAnalysis.StrongMultiplicityOne₂.GG K n) := Measure.haar
    haveI := L2.g1_right μ1
    exact LocalHarmonicAnalysis.StrongMultiplicityOne₂.rightG μ1 ν (LocalHarmonicAnalysis.StrongMultiplicityOne₂.eK K n)
def Rel (ν : Measure (ArchimedeanGL₃ K n)) (f w : ArchimedeanGL₃ K n → ℂ) : Prop := ∀ κ : ArchimedeanGL₃ K n → ℂ, Measurable κ →
  (∀ r : ℕ, Integrable (fun x => ‖κ x‖ * ht x ^ r) ν) → RightConvolution₃ ν κ f = 0 → RightConvolution₃ ν κ w = 0
def compactAverageAtPlace₂ (v : CP K) (p : Fn n) (κ : ArchimedeanGL₃ K n → ℂ) (x : ArchimedeanGL₃ K n) : ℂ := ∫ k : MaximalCompactGL ℂ n, p k * κ (x * (at1 v k)⁻¹) ∂LocalHarmonicAnalysis.Lr.hm _
variable {ν : Measure (ArchimedeanGL₃ K n)} [ν.IsHaarMeasure] {v : CP K} {p : Fn n} {κ : ArchimedeanGL₃ K n → ℂ}
theorem skew (v : CP K) : MeasurePreserving (fun q : MaximalCompactGL ℂ n × ArchimedeanGL₃ K n => (q.1, q.2 * (at1 v q.1.1 : ArchimedeanGL₃ K n)⁻¹))
    ((LocalHarmonicAnalysis.Lr.hm (MaximalCompactGL ℂ n)).prod ν) ((LocalHarmonicAnalysis.Lr.hm (MaximalCompactGL ℂ n)).prod ν) := by
  have := isProbabilityMeasure_hm (MaximalCompactGL ℂ n)
  have := haar_rightI ν
  refine MeasurePreserving.skew_product (g := fun (k : MaximalCompactGL ℂ n) (x : ArchimedeanGL₃ K n) => x * (at1 v k.1 : ArchimedeanGL₃ K n)⁻¹) (MeasurePreserving.id _) ?_ (.of_forall fun k => ?_)
  · exact (show Continuous fun q : MaximalCompactGL ℂ n × ArchimedeanGL₃ K n => q.2 * (at1 v q.1.1 : ArchimedeanGL₃ K n)⁻¹ from
      continuous_snd.mul ((continuous_embedAtPlace v).comp (continuous_subtype_val.comp continuous_fst)).inv).measurable
  · exact (measurePreserving_mul_right ν _).map_eq
theorem measurable_averagedKernel (hp : Continuous p) (hκm : Measurable κ) : Measurable (compactAverageAtPlace₂ v p κ) := by
  have := isProbabilityMeasure_hm (MaximalCompactGL ℂ n)
  have m : Measurable (Function.uncurry fun (k : MaximalCompactGL ℂ n) (x : ArchimedeanGL₃ K n) => p k * κ (x * (at1 v k.1 : ArchimedeanGL₃ K n)⁻¹)) := by
    refine (hp.measurable.comp (measurable_subtype_coe.comp measurable_fst)).mul (hκm.comp ?_)
    exact (show Continuous fun q : MaximalCompactGL ℂ n × ArchimedeanGL₃ K n => q.2 * (at1 v q.1.1 : ArchimedeanGL₃ K n)⁻¹ from
      continuous_snd.mul ((continuous_embedAtPlace v).comp (continuous_subtype_val.comp continuous_fst)).inv).measurable
  exact (StronglyMeasurable.integral_prod_left (μ := LocalHarmonicAnalysis.Lr.hm (MaximalCompactGL ℂ n)) m.stronglyMeasurable).measurable
theorem integrable_averagedKernel_mul_height_pow (hp : Continuous p) (hκm : Measurable κ) (hκ : ∀ r : ℕ, Integrable (fun x => ‖κ x‖ * ht x ^ r) ν) (r : ℕ) :
    Integrable (fun x => ‖compactAverageAtPlace₂ v p κ x‖ * ht x ^ r) ν := by
  have := isProbabilityMeasure_hm (MaximalCompactGL ℂ n)
  obtain ⟨B, H, b0, h0, hb⟩ := exists_bound_norm_and_ht_on_KK v hp
  let Θ : MaximalCompactGL ℂ n × ArchimedeanGL₃ K n → ℝ := fun q => ‖p q.1‖ * ‖κ q.2‖ * ht (q.2 * at1 v q.1.1) ^ r
  have mΘ : Measurable Θ := by
    refine ((hp.measurable.comp (measurable_subtype_coe.comp measurable_fst)).norm.mul (hκm.comp measurable_snd).norm).mul ?_
    exact (show Continuous fun q : MaximalCompactGL ℂ n × ArchimedeanGL₃ K n => ht (q.2 * at1 v q.1.1) ^ r from
      (ArchimedeanWhittakerTheory.ht_cont.comp (continuous_snd.mul ((continuous_embedAtPlace v).comp (continuous_subtype_val.comp continuous_fst)))).pow r).measurable
  have iΘ : Integrable Θ ((LocalHarmonicAnalysis.Lr.hm (MaximalCompactGL ℂ n)).prod ν) := by
    refine (((hκ r).const_mul (B * H ^ r)).comp_snd (LocalHarmonicAnalysis.Lr.hm (MaximalCompactGL ℂ n))).mono' mΘ.aestronglyMeasurable (.of_forall fun q => ?_)
    have e1 := (hb q.1).1
    have e2 := (hb q.1).2
    have e3 : ht (q.2 * at1 v q.1.1) ≤ ht q.2 * H := (ArchimedeanWhittakerTheory.ht_mul _ _).trans (mul_le_mul_of_nonneg_left e2 (ArchimedeanWhittakerTheory.ht_pos _).le)
    have e4 : ht (q.2 * at1 v q.1.1) ^ r ≤ (ht q.2 * H) ^ r := pow_le_pow_left₀ (ArchimedeanWhittakerTheory.ht_pos _).le e3 r
    have e5 : 0 ≤ ht (q.2 * at1 v q.1.1) ^ r := (pow_pos (ArchimedeanWhittakerTheory.ht_pos _) r).le
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) e5)]
    calc ‖p q.1‖ * ‖κ q.2‖ * ht (q.2 * at1 v q.1.1) ^ r ≤ B * ‖κ q.2‖ * (ht q.2 * H) ^ r := by gcongr
      _ = _ := by rw [mul_pow]; ring
  have i2 : Integrable (Θ ∘ fun q : MaximalCompactGL ℂ n × ArchimedeanGL₃ K n => (q.1, q.2 * (at1 v q.1.1 : ArchimedeanGL₃ K n)⁻¹)) ((LocalHarmonicAnalysis.Lr.hm (MaximalCompactGL ℂ n)).prod ν) :=
    ((skew v).integrable_comp mΘ.aestronglyMeasurable).2 iΘ
  refine i2.integral_prod_right.mono' ((measurable_averagedKernel hp hκm).norm.mul ((ArchimedeanWhittakerTheory.ht_cont.pow r).measurable)).aestronglyMeasurable (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (pow_pos (ArchimedeanWhittakerTheory.ht_pos _) r).le)]
  have e : ∀ k : MaximalCompactGL ℂ n, (Θ ∘ fun q : MaximalCompactGL ℂ n × ArchimedeanGL₃ K n => (q.1, q.2 * (at1 v q.1.1 : ArchimedeanGL₃ K n)⁻¹)) (k, x) = ‖p k * κ (x * (at1 v k.1)⁻¹)‖ * ht x ^ r :=
    fun k => by simp only [Θ, Function.comp, inv_mul_cancel_right, norm_mul]
  simp only [e, integral_mul_const]
  exact mul_le_mul_of_nonneg_right (norm_integral_le_integral_norm _) (pow_pos (ArchimedeanWhittakerTheory.ht_pos _) r).le
theorem kernelOperator_compactAverageAtPlace (hp : Continuous p) (hκm : Measurable κ) (hκ : ∀ r : ℕ, Integrable (fun x => ‖κ x‖ * ht x ^ r) ν) {F : ArchimedeanGL₃ K n → ℂ}
    (hc : Continuous F) (hb : ArchimedeanWhittakerTheory.IsPolynomiallyBounded F) (g : ArchimedeanGL₃ K n) : RightConvolution₃ ν κ (compactAverageAtPlace v p F) g = RightConvolution₃ ν (compactAverageAtPlace₂ v p κ) F g := by
  have := isProbabilityMeasure_hm (MaximalCompactGL ℂ n)
  obtain ⟨B, H, b0, h0, hB⟩ := exists_bound_norm_and_ht_on_KK v hp
  obtain ⟨C, r, hC⟩ := hb
  have c0 : 0 ≤ C := ArchimedeanHeightBounds.C_nonneg (f := F) hC
  let Θ : MaximalCompactGL ℂ n × ArchimedeanGL₃ K n → ℂ := fun q => p q.1 * κ q.2 * F (g * q.2 * at1 v q.1.1)
  have mΘ : Measurable Θ := by
    refine ((hp.measurable.comp (measurable_subtype_coe.comp measurable_fst)).mul (hκm.comp measurable_snd)).mul ?_
    exact (show Continuous fun q : MaximalCompactGL ℂ n × ArchimedeanGL₃ K n => F (g * q.2 * at1 v q.1.1) from
      hc.comp ((continuous_const.mul continuous_snd).mul ((continuous_embedAtPlace v).comp (continuous_subtype_val.comp continuous_fst)))).measurable
  have iΘ : Integrable Θ ((LocalHarmonicAnalysis.Lr.hm (MaximalCompactGL ℂ n)).prod ν) := by
    refine (((hκ r).const_mul (B * C * (ht g * H) ^ r)).comp_snd (LocalHarmonicAnalysis.Lr.hm (MaximalCompactGL ℂ n))).mono' mΘ.aestronglyMeasurable (.of_forall fun q => ?_)
    have e1 := (hB q.1).1
    have e2 := (hB q.1).2
    have e3 : ht (g * q.2 * at1 v q.1.1) ≤ ht g * ht q.2 * H := (ArchimedeanWhittakerTheory.ht_mul _ _).trans (mul_le_mul
      (ArchimedeanWhittakerTheory.ht_mul _ _) e2 (ArchimedeanWhittakerTheory.ht_pos _).le (mul_pos (ArchimedeanWhittakerTheory.ht_pos _) (ArchimedeanWhittakerTheory.ht_pos _)).le)
    have e4 : ht (g * q.2 * at1 v q.1.1) ^ r ≤ (ht g * ht q.2 * H) ^ r := pow_le_pow_left₀ (ArchimedeanWhittakerTheory.ht_pos _).le e3 r
    have e5 := (hC (g * q.2 * at1 v q.1.1)).trans (mul_le_mul_of_nonneg_left e4 c0)
    simp only [Θ, norm_mul]
    calc ‖p q.1‖ * ‖κ q.2‖ * ‖F (g * q.2 * at1 v q.1.1)‖ ≤ B * ‖κ q.2‖ * (C * (ht g * ht q.2 * H) ^ r) := by gcongr
      _ = _ := by simp only [mul_pow]; ring
  let T := fun q : MaximalCompactGL ℂ n × ArchimedeanGL₃ K n => (q.1, q.2 * (at1 v q.1.1 : ArchimedeanGL₃ K n)⁻¹)
  have i2 : Integrable (Θ ∘ T) ((LocalHarmonicAnalysis.Lr.hm (MaximalCompactGL ℂ n)).prod ν) :=
    ((skew v).integrable_comp mΘ.aestronglyMeasurable).2 iΘ
  have e1 : RightConvolution₃ ν κ (compactAverageAtPlace v p F) g = ∫ x, ∫ k, Θ (k, x) ∂LocalHarmonicAnalysis.Lr.hm _ ∂ν := by
    simp only [RightConvolution₃, compactAverageAtPlace, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => integral_congr_ae (.of_forall fun k => ?_))
    simp only [Θ, mul_assoc]; ring
  have e2 : RightConvolution₃ ν (compactAverageAtPlace₂ v p κ) F g = ∫ x, ∫ k, (Θ ∘ T) (k, x) ∂LocalHarmonicAnalysis.Lr.hm _ ∂ν := by
    simp only [RightConvolution₃, compactAverageAtPlace₂, ← integral_mul_const]
    refine integral_congr_ae (.of_forall fun x => integral_congr_ae (.of_forall fun k => ?_))
    simp only [Θ, T, Function.comp, mul_assoc, inv_mul_cancel, mul_one]
  rw [e1, e2, ← integral_prod_symm _ iΘ, ← integral_prod_symm _ i2]
  have m : Measure.map T ((LocalHarmonicAnalysis.Lr.hm (MaximalCompactGL ℂ n)).prod ν) = (LocalHarmonicAnalysis.Lr.hm (MaximalCompactGL ℂ n)).prod ν := (skew (ν := ν) v).map_eq
  have m2 : ∫ q, Θ q ∂(Measure.map T ((LocalHarmonicAnalysis.Lr.hm (MaximalCompactGL ℂ n)).prod ν)) = ∫ q, (Θ ∘ T) q ∂(LocalHarmonicAnalysis.Lr.hm (MaximalCompactGL ℂ n)).prod ν :=
    integral_map (skew (ν := ν) v).measurable.aemeasurable (by rw [m]; exact mΘ.aestronglyMeasurable)
  rw [← m2, m]
theorem rel_compactAverageAtPlace (hp : Continuous p) {f w : ArchimedeanGL₃ K n → ℂ} (hR : Rel ν f w) (fc : Continuous f) (fb : ArchimedeanWhittakerTheory.IsPolynomiallyBounded f) (wc : Continuous w)
    (wb : ArchimedeanWhittakerTheory.IsPolynomiallyBounded w) : Rel ν (compactAverageAtPlace v p f) (compactAverageAtPlace v p w) := fun κ hm hr h0 => funext fun g => by
  rw [kernelOperator_compactAverageAtPlace hp hm hr wc wb]
  refine congrFun (hR _ (measurable_averagedKernel hp hm) (integrable_averagedKernel_mul_height_pow hp hm hr) (funext fun g' => ?_)) g
  rw [← kernelOperator_compactAverageAtPlace hp hm hr fc fb, h0]
end CyclicBaseChange.I.OnePlacePolynomialBounds
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal Matrix.Norms.Operator
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace CyclicBaseChange.I.OnePlacePolynomialBounds
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory
open LocalHarmonicAnalysis.Lr (MaximalCompactGL isProbabilityMeasure_hm)
open SymplecticTransfer (rt)
variable {K : Type} [Field K] [NumberField K] {m : ℕ}
def MixedComponents (T : Finset (CP K)) (W : CP K → Fn m × Fn m) (u : CP K) : Fn m := if u ∈ T then (W u).1 else (W u).2
theorem snd_cont (u : CP K) : Continuous fun x : ArchimedeanGL₃ K m => x.2 u := (continuous_apply u).comp continuous_snd
theorem prod_bd (B : CP K → Fn m) (hB : ∀ v, HasLocalPolynomialGrowth (B v)) (y : CP K → Gc m) (T : Finset (CP K)) :
    ∃ (C : ℝ) (r : ℕ), 0 ≤ C ∧ ∀ x : ArchimedeanGL₃ K m, ∏ u ∈ T, ‖B u (y u * x.2 u)‖ ≤ C * ht x ^ r := by
  induction T using Finset.induction_on with
  | empty => exact ⟨1, 0, zero_le_one, fun x => by simp⟩
  | insert v T hv ih =>
    obtain ⟨C, r, c0, h⟩ := ih
    obtain ⟨C1, r1, c1, h1⟩ := (hB v).mul_r
    refine ⟨C1 * hM (y v) ^ r1 * (1 + m) ^ r1 * C, r1 + r, by have := hM_pos (y v); positivity, fun x => ?_⟩
    rw [Finset.prod_insert hv]
    have e1 : hM (x.2 v) ^ r1 ≤ ((1 + m) * ht x) ^ r1 := pow_le_pow_left₀ (hM_pos _).le (hM_le_mul_ht x v) r1
    have e2 := (h1 (y v) (x.2 v)).trans (mul_le_mul_of_nonneg_left e1 (mul_nonneg c1 (pow_pos (hM_pos _) r1).le))
    have e3 := ArchimedeanWhittakerTheory.ht_pos x
    calc _ ≤ C1 * hM (y v) ^ r1 * ((1 + m) * ht x) ^ r1 * (C * ht x ^ r) :=
          mul_le_mul e2 (h x) (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by have := hM_pos (y v); positivity)
      _ = _ := by rw [mul_pow, pow_add]; ring
theorem rapidDecay₂ {ν : Measure (ArchimedeanGL₃ K m)} {κ : ArchimedeanGL₃ K m → ℂ} (hκm : Measurable κ) (hκ : ∀ r : ℕ, Integrable (fun x => ‖κ x‖ * ht x ^ r) ν)
    (B : CP K → Fn m) (hc : ∀ v, Continuous (B v)) (hB : ∀ v, HasLocalPolynomialGrowth (B v)) (y : CP K → Gc m) (T : Finset (CP K)) (v : CP K) (r : ℕ) :
    Integrable (fun x => ‖κ x * ∏ u ∈ T, B u (y u * x.2 u)‖ * hM (x.2 v) ^ r) ν := by
  obtain ⟨C, r0, c0, h⟩ := prod_bd B hB y T
  have cP : Continuous fun x : ArchimedeanGL₃ K m => ∏ u ∈ T, B u (y u * x.2 u) :=
    continuous_finsetProd _ fun u _ => (hc u).comp (continuous_const.mul (snd_cont u))
  have cH : Continuous fun x : ArchimedeanGL₃ K m => hM (x.2 v) ^ r := (continuous_matrixHeight₂.comp (snd_cont v)).pow r
  refine ((hκ (r0 + r)).const_mul (C * (1 + m) ^ r)).mono' ?_ (.of_forall fun x => ?_)
  · exact (hκm.mul cP.measurable).norm.mul cH.measurable |>.aestronglyMeasurable
  · rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (pow_pos (hM_pos _) r).le), norm_mul, norm_prod]
    have e1 : hM (x.2 v) ^ r ≤ ((1 + m) * ht x) ^ r := pow_le_pow_left₀ (hM_pos _).le (hM_le_mul_ht x v) r
    have e3 := ArchimedeanWhittakerTheory.ht_pos x
    calc (‖κ x‖ * ∏ u ∈ T, ‖B u (y u * x.2 u)‖) * hM (x.2 v) ^ r ≤ (‖κ x‖ * (C * ht x ^ r0)) * ((1 + m) * ht x) ^ r :=
          mul_le_mul (mul_le_mul_of_nonneg_left (h x) (norm_nonneg _)) e1 (pow_pos (hM_pos _) r).le
            (mul_nonneg (norm_nonneg _) (mul_nonneg c0 (pow_pos e3 r0).le))
      _ = C * (1 + m) ^ r * (‖κ x‖ * ht x ^ (r0 + r)) := by rw [mul_pow, pow_add]; ring
variable [IsTotallyComplex K]
theorem hyb (hI : ArchimedeanWhittakerTheory.GodementSections.IwasawaMeasureFormula) (hG : GT2) (hPI : PI) (hSp : Span) (hKP : KP) (hSB : SB) {b : Bool} (lv : CP K → ℕ → ℤ) (μv : CP K → ℕ → ℂ)
    {α : ℝ} (hS : ∀ w, Sm α (μv w) (m + 1)) {I : Type} [Fintype I] (W : I → CP K → Fn (m + 1) × Fn (m + 1))
    (hW : ∀ i v, W i v ∈ S b (lv v) (μv v) (m + 1)) {ν : Measure (ArchimedeanGL₃ K (m + 1))} [SFinite ν] {κ : ArchimedeanGL₃ K (m + 1) → ℂ} (hκm : Measurable κ)
    (hκ : ∀ r : ℕ, Integrable (fun x => ‖κ x‖ * ht x ^ r) ν)
    (h0 : ∀ y : CP K → Gc (m + 1), (∀ v, ∃ t : Gc m, y v = ArchimedeanWhittakerTheory.GodementSections.em t) → ∑ i, ∫ x, κ x * ∏ u, (W i u).2 (y u * x.2 u) ∂ν = 0)
    (T : Finset (CP K)) : ∀ y : CP K → Gc (m + 1), (∀ v ∉ T, ∃ t : Gc m, y v = ArchimedeanWhittakerTheory.GodementSections.em t) →
      ∑ i, ∫ x, κ x * ∏ u, MixedComponents T (W i) u (y u * x.2 u) ∂ν = 0 := by
  have info : ∀ (T : Finset (CP K)) i u, Continuous (MixedComponents T (W i) u) ∧ HasLocalPolynomialGrowth (MixedComponents T (W i) u) := fun T i u => by
    have e := hSB b (lv u) (μv u) α (m + 1) (hS u) _ (hW i u)
    unfold MixedComponents
    split_ifs
    · exact ⟨e.1.1.1, bnd_of_lsec e.1.1⟩
    · exact ⟨e.2.1.cont, bnd_of_wh hG (hS u).1 e.2.1⟩
  induction T using Finset.induction_on with
  | empty =>
    intro y hy
    simpa [MixedComponents] using h0 y fun v => hy v (by simp)
  | insert v T hv ih =>
    intro y hy
    have sp : ∀ (f : CP K → ℂ), ∏ u, f u = f v * ∏ u ∈ Finset.univ.erase v, f u := fun f =>
      (Finset.mul_prod_erase _ f (Finset.mem_univ v)).symm
    have key := step (ν := ν) hI hG hPI hSp hKP hSB (hS v) (ξ := fun x : ArchimedeanGL₃ K (m + 1) => x.2 v) (snd_cont v).measurable
      (κ := fun i x => κ x * ∏ u ∈ Finset.univ.erase v, MixedComponents T (W i) u (y u * x.2 u))
      (fun i => (hκm.mul (continuous_finsetProd _ fun u _ => (info T i u).1.comp
        (continuous_const.mul (snd_cont u))).measurable).aestronglyMeasurable)
      (fun i r => by
        have := rapidDecay₂ hκm hκ (MixedComponents T (W i)) (fun u => (info T i u).1) (fun u => (info T i u).2) y (Finset.univ.erase v) v r
        exact this) (u := fun i => W i v) (fun i => hW i v) (fun t => ?_) (y v)
    · refine Eq.trans (Finset.sum_congr rfl fun i _ => integral_congr_ae (.of_forall fun x => ?_)) key
      show κ x * ∏ u, MixedComponents (insert v T) (W i) u (y u * x.2 u) = _
      rw [sp]
      have a : MixedComponents (insert v T) (W i) v = (W i v).1 := by simp [MixedComponents]
      have b' : ∏ u ∈ Finset.univ.erase v, MixedComponents (insert v T) (W i) u (y u * x.2 u) =
          ∏ u ∈ Finset.univ.erase v, MixedComponents T (W i) u (y u * x.2 u) := Finset.prod_congr rfl fun u hu => by
        have c : u ≠ v := Finset.ne_of_mem_erase hu
        simp [MixedComponents, c]
      rw [a, b']; ring
    · have := ih (Function.update y v (ArchimedeanWhittakerTheory.GodementSections.em t)) fun u hu => by
        by_cases c : u = v
        · exact ⟨t, by subst c; simp⟩
        · rw [Function.update_of_ne c]; exact hy u (by simp [c, hu])
      refine Eq.trans (Finset.sum_congr rfl fun i _ => integral_congr_ae (.of_forall fun x => ?_)) this
      show _ = κ x * ∏ u, MixedComponents T (W i) u (Function.update y v (ArchimedeanWhittakerTheory.GodementSections.em t) u * x.2 u)
      rw [sp]
      have a : MixedComponents T (W i) v = (W i v).2 := by simp [MixedComponents, hv]
      have b' : ∏ u ∈ Finset.univ.erase v, MixedComponents T (W i) u (Function.update y v (ArchimedeanWhittakerTheory.GodementSections.em t) u * x.2 u) =
          ∏ u ∈ Finset.univ.erase v, MixedComponents T (W i) u (y u * x.2 u) := Finset.prod_congr rfl fun u hu => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hu)]
      rw [a, b', Function.update_self]; ring
end CyclicBaseChange.I.OnePlacePolynomialBounds
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal Matrix.Norms.Operator
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace CyclicBaseChange.I.OnePlacePolynomialBounds
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory
open LocalHarmonicAnalysis.Lr (MaximalCompactGL isProbabilityMeasure_hm)
open SymplecticTransfer (rt)
variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] {n : ℕ}
theorem empty_case (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] : IsEmpty (RP K) :=
  ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1) w.2⟩
def pk (y : CP K → Gc n) : ArchimedeanGL₃ K n := (1, y)
theorem pk_snd_eq_self (g : ArchimedeanGL₃ K n) : pk g.2 = g := by
  have := empty_case K
  exact Prod.ext (funext fun w => (IsEmpty.false w).elim) rfl
theorem pk_mul_at1_eq_update (y : CP K → Gc n) (v : CP K) (k : Gc n) : pk y * at1 v k = pk (Function.update y v (y v * k)) := by
  refine Prod.ext (one_mul _) (funext fun u => ?_)
  by_cases c : u = v
  · subst c; simp [pk, at1]
  · simp [pk, at1, c]
def CoordinateFunction₂ (F : ArchimedeanGL₃ K n → ℂ) (y : CP K → Gc n) : ℂ := F (ArchimedeanAntidiagonal K n * pk y)
theorem fs_at (F : ArchimedeanGL₃ K n → ℂ) (y : CP K → Gc n) (v : CP K) (k : Gc n) :
    F (ArchimedeanAntidiagonal K n * pk y * at1 v k) = CoordinateFunction₂ F (Function.update y v (y v * k)) := by
  rw [mul_assoc, pk_mul_at1_eq_update]; rfl
theorem coordinateFunction_compactAverageAtPlace (v : CP K) (p : Fn n) (F : ArchimedeanGL₃ K n → ℂ) (y : CP K → Gc n) :
    CoordinateFunction₂ (compactAverageAtPlace v p F) y = ∫ k : MaximalCompactGL ℂ n, p k * CoordinateFunction₂ F (Function.update y v (y v * k)) ∂LocalHarmonicAnalysis.Lr.hm _ := by
  simp only [CoordinateFunction₂, compactAverageAtPlace]
  exact integral_congr_ae (.of_forall fun k => by
    show p k * F (ArchimedeanAntidiagonal K n * pk y * at1 v k) = _
    rw [fs_at F y v k.1]
    rfl)
theorem continuous_complexPlaces_to_archimedeanGL : Continuous (pk : (CP K → Gc n) → ArchimedeanGL₃ K n) := continuous_const.prodMk continuous_id
theorem fs_cont {F : ArchimedeanGL₃ K n → ℂ} (h : Continuous F) : Continuous (CoordinateFunction₂ F) := h.comp (continuous_const.mul continuous_complexPlaces_to_archimedeanGL)
omit [IsTotallyComplex K] in
theorem continuous_update_at_place {Y : Type} [TopologicalSpace Y] {f : Y → CP K → Gc n} (hf : Continuous f) (v : CP K) {g : Y → Gc n} (hg : Continuous g) :
    Continuous fun a => Function.update (f a) v (g a) := continuous_pi fun u => by
  by_cases c : u = v
  · subst c; simpa using hg
  · have t : Continuous fun a => f a u := (continuous_apply u).comp hf
    simpa [Function.update_of_ne c] using t
def In (v : CP K) (U : Submodule ℂ (Fn n)) (F : ArchimedeanGL₃ K n → ℂ) : Prop := ∀ y, (fun t => CoordinateFunction₂ F (Function.update y v t)) ∈ U
theorem slices_mem_compactAverageAtPlace {v w : CP K} (c : w ≠ v) {U : Submodule ℂ (Fn n)} [FiniteDimensional ℂ U] {F : ArchimedeanGL₃ K n → ℂ} {p : Fn n} (hp : Continuous p)
    (hF : Continuous F) (h : In v U F) : In v U (compactAverageAtPlace w p F) := fun y => by
  have := isProbabilityMeasure_hm (MaximalCompactGL ℂ n)
  obtain ⟨s, x, e, he, hu⟩ := interp U
  have ck : ∀ j, Continuous fun k : MaximalCompactGL ℂ n => p k * CoordinateFunction₂ F (Function.update (Function.update y w (y w * k.1)) v (x j)) := fun j =>
    (hp.comp continuous_subtype_val).mul ((fs_cont hF).comp (continuous_update_at_place (continuous_update_at_place continuous_const w
      (continuous_const.mul continuous_subtype_val)) v continuous_const))
  have ik : ∀ j, Integrable (fun k : MaximalCompactGL ℂ n => p k * CoordinateFunction₂ F (Function.update (Function.update y w (y w * k.1)) v (x j))) (LocalHarmonicAnalysis.Lr.hm _) := fun j =>
    Continuous.integrable_of_hasCompactSupport (ck j) (HasCompactSupport.of_compactSpace _)
  have ee : (fun t => CoordinateFunction₂ (compactAverageAtPlace w p F) (Function.update y v t)) =
      ∑ j, (∫ k : MaximalCompactGL ℂ n, p k * CoordinateFunction₂ F (Function.update (Function.update y w (y w * k.1)) v (x j)) ∂LocalHarmonicAnalysis.Lr.hm _) • e j := funext fun t => by
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [coordinateFunction_compactAverageAtPlace]
    have e1 : ∀ k : MaximalCompactGL ℂ n, p k * CoordinateFunction₂ F (Function.update (Function.update y v t) w ((Function.update y v t) w * k.1)) =
        ∑ j, p k * CoordinateFunction₂ F (Function.update (Function.update y w (y w * k.1)) v (x j)) * e j t := fun k => by
      rw [Function.update_of_ne c, Function.update_comm c.symm]
      have := congrFun (hu _ (h (Function.update y w (y w * k.1)))) t
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
      rw [this, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp only [e1]
    rw [integral_finsetSum _ fun j _ => (ik j).mul_const _]
    simp only [integral_mul_const]
  show _ ∈ U
  rw [ee]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (he j)
omit [IsTotallyComplex K] in
theorem poly_cont {d : ℕ} {p : Fn n} (h : PK d p) : ∃ p' : Fn n, PK d p' ∧ Continuous p' ∧ ∀ k ∈ MaximalCompactGL ℂ n, p' k = p k := by
  obtain ⟨P, hd, hP⟩ := h
  refine ⟨fun g => ev P fun a => g.val a.1 a.2, ⟨P, hd, fun k _ => rfl⟩, ?_, fun k hk => (hP k hk).symm⟩
  have e0 : Continuous fun x : (Fin n × Fin n) → ℂ => (fun a : (Fin n × Fin n) × Bool => if a.2 then conj (x a.1) else x a.1) :=
    continuous_pi fun a => by
      by_cases c : a.2 = true
      · have t : Continuous fun x : (Fin n × Fin n) → ℂ => conj (x a.1) := Complex.continuous_conj.comp (continuous_apply a.1)
        simpa [c] using t
      · simpa [c] using continuous_apply a.1
  have e1 := (MvPolynomial.continuous_eval P).comp e0
  have t : Continuous fun g : Gc n => (fun a : Fin n × Fin n => g.val a.1 a.2) :=
    continuous_pi fun a => (continuous_id.matrix_elem a.1 a.2).comp Units.continuous_val
  have u := e1.comp t
  exact u
theorem lsec_Fs_update_of_sect {e l u z} {f : ArchimedeanGL₃ K n → ℂ} (hf : Sect e l (u, z) f) (y : CP K → Gc n) (v : CP K) :
    ArchimedeanWhittakerTheory.GodementSections.IsLowerBorelSection (chs (rl (l v)) (rl (z v)) n) fun t => CoordinateFunction₂ f (Function.update y v t) := by
  have rp := empty_case K
  set g0 : ArchimedeanGL₃ K n := ArchimedeanAntidiagonal K n * pk y with hg0
  let χ : Fin n → ℂ → ℂ := fun i => chC (l v i) (z v i)
  let f' : Gc n → ℂ := fun s => f (g0.1, Function.update g0.2 v s)
  have c' : Continuous f' := hf.1.comp (continuous_const.prodMk (continuous_update_at_place continuous_const v continuous_id))
  have o2 : ∀ w, BadulescuRenardClassification.cB (fun i => chC (l w i) (z w i)) 1 = 1 := fun w => by simp [BadulescuRenardClassification.cB, chC]
  have h1 : ∀ b s : Gc n, b.val.BlockTriangular id → f' (b * s) = BadulescuRenardClassification.cB χ b * f' s := fun b s hb => by
    have q := hf.2 (1, Pi.mulSingle v b) (g0.1, Function.update g0.2 v s) ⟨fun w => (IsEmpty.false w).elim, fun w => by
      by_cases h : w = v
      · subst h; simpa using hb
      · simpa [h] using blockTriangular_one⟩
    simp only [cBI, Finset.univ_eq_empty, Finset.prod_empty, one_mul] at q
    rw [Fintype.prod_eq_single v (fun w h => by simpa [h] using o2 w)] at q
    simp only [Pi.mulSingle_eq_same] at q
    refine Eq.trans ?_ q
    show f _ = f _
    congr 1
    refine Prod.ext (one_mul _).symm (funext fun w => ?_)
    by_cases h : w = v
    · subst h; simp
    · simp [h]
  have h2 := ArchimedeanWhittakerTheory.ArchimedeanLocalIntegrands.lSec_rev_comp_Jn_mul (χ := χ) c' h1
  have e1 : chs (rl (l v)) (rl (z v)) n = fun a => χ a.rev := funext fun a => by simp [chs, rl, χ, a.isLt]
  have e2 : (fun t => CoordinateFunction₂ f (Function.update y v t)) = fun t => f' (SymplecticTransfer.Jn n ℂ * t) := funext fun t => by
    show f _ = f _
    congr 1
    refine Prod.ext rfl (funext fun w => ?_)
    by_cases h : w = v
    · subst h; simp [pk, JacquetIntegralInjectivity.JI_snd_eq_Jn_complex]
    · simp [pk, JacquetIntegralInjectivity.JI_snd_eq_Jn_complex, hg0, h]
  rw [e1, e2]
  exact h2
theorem polynomialBound_of_section {e l μ} {f : ArchimedeanGL₃ K n → ℂ} (hf : Sect e l μ f) : ArchimedeanWhittakerTheory.IsPolynomiallyBounded f := by
  obtain ⟨F, h0, -, -, -, hb⟩ := ArchimedeanWhittakerTheory.flat K n e l μ f hf
  obtain ⟨C, r, h⟩ := hb ‖μ‖
  refine ⟨C, r, fun g => ?_⟩
  have := h μ le_rfl g
  rwa [h0] at this
variable {π : Cusp K (Fin n)}
theorem sel (hKP : KP) (hSp : Span) (hFO : FacOp) (hu : π.Unitary) {e l u z} {b : Bool} {α : ℝ} (hS : ∀ w, Sm α (rl (z w)) n)
    {ν : Measure (ArchimedeanGL₃ K n)} [ν.IsHaarMeasure] {f w : ArchimedeanGL₃ K n → ℂ} (hf : Sect e l (u, z) f) (wc : Continuous w) (wb : ArchimedeanWhittakerTheory.IsPolynomiallyBounded w)
    (wn : ArchimedeanWhittakerTheory.IsArchimedeanUnipotentEquivariant b w) (w0 : w ≠ 0) (wF : Fac b π w) (hR : Rel ν f w) (T : Finset (CP K)) :
    ∃ (f' w' : ArchimedeanGL₃ K n → ℂ) (U : CP K → Submodule ℂ (Fn n)), Sect e l (u, z) f' ∧ Continuous w' ∧ ArchimedeanWhittakerTheory.IsPolynomiallyBounded w' ∧ ArchimedeanWhittakerTheory.IsArchimedeanUnipotentEquivariant b w' ∧ w' ≠ 0 ∧
      Fac b π w' ∧ Rel ν f' w' ∧ (∀ v, FiniteDimensional ℂ (U v)) ∧
      (∀ v, ∀ a ∈ U v, ∃ W, (a, W) ∈ S b (rl (l v)) (rl (z v)) n) ∧ ∀ v ∈ T, In v (U v) f' := by
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨f, w, fun _ => ⊥, hf, wc, wb, wn, w0, wF, hR, fun v => inferInstance, fun v a ha => ⟨0, ?_⟩, by simp⟩
    rw [(Submodule.mem_bot ℂ).1 ha]
    exact Submodule.zero_mem _
  | insert v T hv ih =>
    obtain ⟨f', w', U, hf', wc', wb', wn', w0', wF', hR', fd, hU, hIn⟩ := ih
    have := isProbabilityMeasure_hm (MaximalCompactGL ℂ n)
    obtain ⟨g0, hg0⟩ := Function.ne_iff.1 w0'
    let Fk : Fn n := fun t => w' (g0 * at1 v t)
    have cFk : Continuous Fk := wc'.comp (continuous_const.mul (continuous_embedAtPlace v))
    obtain ⟨p, d, hpk, hpr⟩ : ∃ p d, PK d p ∧ pr p Fk ≠ 0 := by
      by_contra! c
      have t := (hKP n).1 Fk cFk (fun p d h => c p d h) 1 (one_mem _)
      apply hg0
      simpa [Fk, embedAtPlace_one] using t
    obtain ⟨p', hp'k, p'c, hpe⟩ := poly_cont hpk
    have av0 : compactAverageAtPlace v p' w' g0 ≠ 0 := by
      have : compactAverageAtPlace v p' w' g0 = pr p Fk := integral_congr_ae (.of_forall fun k => by
        show p' k * Fk k = p k * Fk k
        rw [hpe k k.2])
      rw [this]; exact hpr
    obtain ⟨r, eb, hh, hb, hsp⟩ := ((hKP n).2.2.2 (rl (l v)) (rl (z v))).2.2.2.2.1 d
    have fdn : FiniteDimensional ℂ (Submodule.span ℂ (range eb)) := FiniteDimensional.span_of_finite ℂ (finite_range _)
    have sF : Sect e l (u, z) (compactAverageAtPlace v p' f') := sect_compactAverageAtPlace v p'c hf'
    refine ⟨compactAverageAtPlace v p' f', compactAverageAtPlace v p' w', Function.update U v (Submodule.span ℂ (range eb)), sF, continuous_compactAverageAtPlace v p'c wc', pb_compactAverageAtPlace v p'c wb',
      unipotentEquivariant_compactAverageAtPlace v wn', fun c => av0 (by rw [c]; rfl), (hFO K n π b hu).2.2.2 w' v p' p'c wc' wF',
      rel_compactAverageAtPlace p'c hR' hf'.1 (polynomialBound_of_section hf') wc' wb', fun x => ?_, fun x => ?_, fun x hx => ?_⟩
    · by_cases c : x = v
      · subst c; rw [Function.update_self]; exact fdn
      · rw [Function.update_of_ne c]; exact fd x
    · by_cases c : x = v
      · subst c
        rw [Function.update_self]
        refine fst_mem _ _ ?_
        rintro _ ⟨i, rfl⟩
        exact hSp b _ _ α n (hS x) _ (hb i).1
      · rw [Function.update_of_ne c]; exact hU x
    · by_cases c : x = v
      · subst c
        rw [Function.update_self]
        intro y
        have e1 : (fun t => CoordinateFunction₂ (compactAverageAtPlace x p' f') (Function.update y x t)) = av p' fun t => CoordinateFunction₂ f' (Function.update y x t) := funext fun t => by
          rw [coordinateFunction_compactAverageAtPlace]
          refine integral_congr_ae (.of_forall fun k => ?_)
          simp only [Function.update_self, Function.update_idem]
        have l1 := lsec_Fs_update_of_sect sF y x
        have p1 : PK d (fun t => CoordinateFunction₂ (compactAverageAtPlace x p' f') (Function.update y x t)) := by
          rw [e1]
          exact (hKP n).2.2.1 d p' _ hp'k ((fs_cont hf'.1).comp (continuous_update_at_place continuous_const x continuous_id))
        rw [hsp _ l1 p1]
        exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      · rw [Function.update_of_ne c]
        have := fd x
        exact slices_mem_compactAverageAtPlace (Ne.symm c) p'c hf'.1 (hIn x ((Finset.mem_insert.1 hx).resolve_left c))
end CyclicBaseChange.I.OnePlacePolynomialBounds
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal Matrix.Norms.Operator
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace CyclicBaseChange.I.OnePlacePolynomialBounds
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory
open LocalHarmonicAnalysis.Lr (MaximalCompactGL isProbabilityMeasure_hm)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular genericUnipotentCharacter)
open SymplecticTransfer (rt)
variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] {n : ℕ}
theorem ps_conj (x : ℂ) : conj (ArchimedeanWhittakerTheory.GodementSections.ps true x) = ArchimedeanWhittakerTheory.GodementSections.ps false x := by
  simp only [ArchimedeanWhittakerTheory.GodementSections.ps, ← Complex.exp_conj]
  congr 1
  simp [map_ofNat]
theorem cb_eq_prod_ps (b : Bool) (u : ArchimedeanGL₃ K n) : cb b u = ∏ w, ArchimedeanWhittakerTheory.GodementSections.ps b (SymplecticTransfer.supA (u.2 w).val) := by
  have := empty_case K
  have h := ArchimedeanLocalIntegrands.chi_prod u
  simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul] at h
  cases b
  · have := congrArg conj h
    rw [Complex.conj_conj, map_prod] at this
    simpa [ps_conj] using this
  · simpa [cb] using h
theorem prod_over_places_continuous {W : CP K → Fn n} (h : ∀ v, Continuous (W v)) : Continuous (prW W) :=
  continuous_finsetProd _ fun v _ => (h v).comp (snd_cont v)
theorem pb_prW_of_bnd {W : CP K → Fn n} (h : ∀ v, HasLocalPolynomialGrowth (W v)) : ArchimedeanWhittakerTheory.IsPolynomiallyBounded (prW W) := by
  obtain ⟨C, r, c0, hb⟩ := prod_bd W h 1 Finset.univ
  refine ⟨C, r, fun x => ?_⟩
  have := hb x
  simpa [prW, norm_prod] using this
theorem unipotentEquivariant_prod_over_places {b} {W : CP K → Fn n} (h : ∀ v, ArchimedeanWhittakerTheory.GodementSections.IsUnipotentEquivariant b (W v)) : ArchimedeanWhittakerTheory.IsArchimedeanUnipotentEquivariant b (prW W) := fun u hu g => by
  simp only [prW, Prod.snd_mul, Pi.mul_apply, cb_eq_prod_ps]
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun v _ => h v _ (hu.2 v) _
theorem polynomialBound_sum {I : Type} (s : Finset I) {g : I → ArchimedeanGL₃ K n → ℂ} (h : ∀ i ∈ s, ArchimedeanWhittakerTheory.IsPolynomiallyBounded (g i)) : ArchimedeanWhittakerTheory.IsPolynomiallyBounded (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 0, fun x => by simp⟩
  | insert a s ha ih =>
    obtain ⟨C, r, h1⟩ := h a (Finset.mem_insert_self _ _)
    obtain ⟨D, q, h2⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have c0 : 0 ≤ C := ArchimedeanHeightBounds.C_nonneg (f := g a) h1
    have d0 : 0 ≤ D := ArchimedeanHeightBounds.C_nonneg (f := ∑ i ∈ s, g i) h2
    refine ⟨C + D, r + q, fun x => ?_⟩
    rw [Finset.sum_insert ha]
    have o := ArchimedeanWhittakerTheory.one_le_ht x
    have e1 : ht x ^ r ≤ ht x ^ (r + q) := pow_le_pow_right₀ o (by omega)
    have e2 : ht x ^ q ≤ ht x ^ (r + q) := pow_le_pow_right₀ o (by omega)
    calc ‖(g a + ∑ i ∈ s, g i) x‖ ≤ ‖g a x‖ + ‖(∑ i ∈ s, g i) x‖ := norm_add_le _ _
      _ ≤ C * ht x ^ r + D * ht x ^ q := add_le_add (h1 x) (h2 x)
      _ ≤ C * ht x ^ (r + q) + D * ht x ^ (r + q) := by gcongr
      _ = _ := by ring
theorem int_prod {ν : Measure (ArchimedeanGL₃ K n)} {κ : ArchimedeanGL₃ K n → ℂ} (hκm : Measurable κ) (hκ : ∀ r : ℕ, Integrable (fun x => ‖κ x‖ * ht x ^ r) ν)
    (B : CP K → Fn n) (hc : ∀ v, Continuous (B v)) (hB : ∀ v, HasLocalPolynomialGrowth (B v)) (y : CP K → Gc n) (v : CP K) :
    Integrable (fun x => κ x * ∏ u, B u (y u * x.2 u)) ν := by
  have h := rapidDecay₂ hκm hκ B hc hB y Finset.univ v 0
  simp only [pow_zero, mul_one] at h
  refine (integrable_norm_iff ?_).1 h
  exact (hκm.mul (continuous_finsetProd _ fun u _ => (hc u).comp (continuous_const.mul (snd_cont u))).measurable).aestronglyMeasurable
theorem int_rk {ν : Measure (ArchimedeanGL₃ K n)} [SFinite ν] {κ φ : ArchimedeanGL₃ K n → ℂ} (hκm : Measurable κ) (hκ : ∀ r : ℕ, Integrable (fun x => ‖κ x‖ * ht x ^ r) ν)
    (hc : Continuous φ) (hb : ArchimedeanWhittakerTheory.IsPolynomiallyBounded φ) (g : ArchimedeanGL₃ K n) : Integrable (fun x => κ x * φ (g * x)) ν := by
  obtain ⟨C, r, h⟩ := hb
  refine ((hκ r).const_mul (C * ht g ^ r)).mono' ?_ (.of_forall fun x => ArchimedeanHeightBounds.bd_mul h g x)
  exact (hκm.mul (hc.comp (continuous_const.mul continuous_id)).measurable).aestronglyMeasurable
theorem rk_lin {ν : Measure (ArchimedeanGL₃ K n)} [SFinite ν] {κ₁ κ₂ φ : ArchimedeanGL₃ K n → ℂ} (h1 : Measurable κ₁) (r1 : ∀ r : ℕ, Integrable (fun x => ‖κ₁ x‖ * ht x ^ r) ν)
    (h2 : Measurable κ₂) (r2 : ∀ r : ℕ, Integrable (fun x => ‖κ₂ x‖ * ht x ^ r) ν) (hc : Continuous φ) (hb : ArchimedeanWhittakerTheory.IsPolynomiallyBounded φ) (a b : ℂ) (g : ArchimedeanGL₃ K n) :
    RightConvolution₃ ν (fun x => a * κ₁ x - b * κ₂ x) φ g = a * RightConvolution₃ ν κ₁ φ g - b * RightConvolution₃ ν κ₂ φ g := by
  simp only [RightConvolution₃, sub_mul, mul_assoc]
  rw [integral_sub ((int_rk h1 r1 hc hb g).const_mul a) ((int_rk h2 r2 hc hb g).const_mul b), integral_const_mul, integral_const_mul]
theorem integrable_sub_kernel_mul_height_pow {ν : Measure (ArchimedeanGL₃ K n)} {κ₁ κ₂ : ArchimedeanGL₃ K n → ℂ} (h1 : Measurable κ₁) (r1 : ∀ r : ℕ, Integrable (fun x => ‖κ₁ x‖ * ht x ^ r) ν)
    (h2 : Measurable κ₂) (r2 : ∀ r : ℕ, Integrable (fun x => ‖κ₂ x‖ * ht x ^ r) ν) (a b : ℂ) (r : ℕ) :
    Integrable (fun x => ‖a * κ₁ x - b * κ₂ x‖ * ht x ^ r) ν := by
  refine (((r1 r).const_mul ‖a‖).add ((r2 r).const_mul ‖b‖)).mono' ?_ (.of_forall fun x => ?_)
  · exact (((h1.const_mul a).sub (h2.const_mul b)).norm.mul (ArchimedeanWhittakerTheory.ht_cont.pow r).measurable).aestronglyMeasurable
  · have p := pow_pos (ArchimedeanWhittakerTheory.ht_pos x) r
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) p.le)]
    have := norm_sub_le (a * κ₁ x) (b * κ₂ x)
    rw [norm_mul, norm_mul] at this
    calc _ ≤ (‖a‖ * ‖κ₁ x‖ + ‖b‖ * ‖κ₂ x‖) * ht x ^ r := mul_le_mul_of_nonneg_right this p.le
      _ = _ := by simp only [Pi.add_apply]; ring
theorem sep_t (ν : Measure (ArchimedeanGL₃ K n)) [ν.IsHaarMeasure] {φ : ArchimedeanGL₃ K n → ℂ} (hc : Continuous φ)
    (h0 : ∀ a, (LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL (RP K) (CP K) n).Test a → ∀ g, RightConvolution₃ ν (fun x => a (rI x)) φ g = 0) : φ = 0 := funext fun g =>
  norm_le_zero_iff.1 (le_of_forall_pos_le_add fun δ hδ => by
    have := haar_rightI ν
    obtain ⟨a, a1, a2⟩ := LocalHarmonicAnalysis.IntertwinerWhittakerLemmas.approx' (LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL (RP K) (CP K) n) ν (f := fun _ : Unit => fun x => φ (g * x))
      (fun _ => hc.comp (continuous_const.mul continuous_id)) hδ
    have e := a2 ()
    have z : ∫ x, a ((LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL (RP K) (CP K) n).r x) • φ (g * x) ∂ν = 0 := h0 a a1 g
    rw [z] at e
    simpa using e)
theorem kernelOperator_mul_sub_mul (ν : Measure (ArchimedeanGL₃ K n)) [ν.IsHaarMeasure] {a : ArchimedeanMatrixAlgebra₂ K n → ℂ} (ha : (LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL (RP K) (CP K) n).Test a) {φ ψ : ArchimedeanGL₃ K n → ℂ}
    (h1 : Continuous φ) (h2 : Continuous ψ) (c d : ℂ) (g : ArchimedeanGL₃ K n) :
    RightConvolution₃ ν (fun x => a (rI x)) (fun y => c * φ y - d * ψ y) g = c * RightConvolution₃ ν (fun x => a (rI x)) φ g - d * RightConvolution₃ ν (fun x => a (rI x)) ψ g := by
  have i : ∀ χ : ArchimedeanGL₃ K n → ℂ, Continuous χ → Integrable (fun x => a (rI x) * χ (g * x)) ν := fun χ hχ =>
    Continuous.integrable_of_hasCompactSupport (ha.cont.mul (hχ.comp (continuous_const.mul continuous_id))) ha.2.mul_right
  simp only [RightConvolution₃]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_sub ((i φ h1).const_mul c) ((i ψ h2).const_mul d)]
  exact integral_congr_ae (.of_forall fun x => by ring)
end CyclicBaseChange.I.OnePlacePolynomialBounds
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal Matrix.Norms.Operator
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace CyclicBaseChange.I
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory OnePlacePolynomialBounds
open LocalHarmonicAnalysis.Lr (MaximalCompactGL isProbabilityMeasure_hm)
open SymplecticTransfer (rt)
theorem link1 (hI : ArchimedeanWhittakerTheory.GodementSections.IwasawaMeasureFormula) (kt : ArchimedeanWhittakerTheory.KirillovOperatorKernel) (hCo : CoefB) (hFO : FacOp) (hKP : KP) (hSB : SB) (hG : GT2) (hPI : PI) (hSp : Span)
    (hIrr : Irr) : WhittakerSumOfKFiniteProducts := by
  intro K _ _ _ n π e u l z b α hn hπ hInd hS
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let ν : Measure (ArchimedeanGL₃ K (m + 1)) := Measure.haar
  obtain ⟨f, w, hf, wc, wb, wn, w0, wF, hR⟩ := hCo K (m + 1) π e u l z ν b hn hπ hInd inferInstance
  obtain ⟨f', w', U, hf', wc', wb', wn', w0', wF', hR', fd, hU, hIn⟩ :=
    sel hKP hSp hFO hπ hS hf wc wb wn w0 wF hR Finset.univ
  have : ∀ v, FiniteDimensional ℂ (U v) := fd
  have : Nonempty (CP K) := by
    obtain ⟨v⟩ := (inferInstance : Nonempty (InfinitePlace K))
    exact ⟨⟨v, IsTotallyComplex.isComplex v⟩⟩
  have : Nonempty (Gc (m + 1)) := ⟨1⟩
  obtain ⟨r, E, hE, hF⟩ := tens' U (CoordinateFunction₂ f') fun v g => hIn v (Finset.mem_univ v) g
  have hex := fun i v => hU v (E i v) (hE i v)
  choose Wf hWf using hex
  let W : Fin r → CP K → Fn (m + 1) × Fn (m + 1) := fun i v => (E i v, Wf i v)
  have hW : ∀ i v, W i v ∈ S b (rl (l v)) (rl (z v)) (m + 1) := hWf
  have hWh : ∀ i v, ArchimedeanWhittakerTheory.GodementSections.WhittakerWithSharpGauge b α (Wf i v) := fun i v => (hSB b _ _ α (m + 1) (hS v) _ (hW i v)).2.1
  set Ws : ArchimedeanGL₃ K (m + 1) → ℂ := ∑ i, prW fun v => (W i v).2 with hWs
  have hWg : ∀ g, Ws g = ∑ i, prW (Wf i) g := fun g => Finset.sum_apply _ _ _
  have sc : Continuous Ws := by
    rw [show Ws = fun g => ∑ i, prW (Wf i) g from funext hWg]
    exact continuous_finset_sum _ fun i _ => prod_over_places_continuous fun v => (hWh i v).cont
  have sb : ArchimedeanWhittakerTheory.IsPolynomiallyBounded Ws := polynomialBound_sum _ fun i _ => pb_prW_of_bnd fun v => bnd_of_wh hG (hS v).1 (hWh i v)
  have sn : ArchimedeanWhittakerTheory.IsArchimedeanUnipotentEquivariant b Ws := fun x hx g => by
    simp only [hWg, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => unipotentEquivariant_prod_over_places (fun v => (hWh i v).ne) x hx g
  have v0 : CP K := Classical.arbitrary _
  have hfa : ∀ κ : ArchimedeanGL₃ K (m + 1) → ℂ, Measurable κ → (∀ r : ℕ, Integrable (fun x => ‖κ x‖ * ht x ^ r) ν) →
      (∀ h, RightConvolution₃ ν κ Ws (archimedeanEmbedding (Nat.le_succ m) h) = 0) → RightConvolution₃ ν κ f' = 0 := by
    intro κ km kr h0
    have H := hyb hI hG hPI hSp hKP hSB (fun v => rl (l v)) (fun v => rl (z v)) hS W hW km kr ?_ Finset.univ
    · funext g
      let y := ((ArchimedeanAntidiagonal K (m + 1))⁻¹ * g).2
      have gy : g = ArchimedeanAntidiagonal K (m + 1) * pk y := by rw [pk_snd_eq_self, mul_inv_cancel_left]
      have H1 := H y (by simp)
      have iE : ∀ i, Integrable (fun x => κ x * ∏ u, E i u (y u * x.2 u)) ν := fun i =>
        int_prod km kr (E i) (fun u => (hSB b _ _ α (m + 1) (hS u) _ (hW i u)).1.1.1)
          (fun u => bnd_of_lsec (hSB b _ _ α (m + 1) (hS u) _ (hW i u)).1.1) y v0
      have e1 : ∀ x, κ x * f' (ArchimedeanAntidiagonal K (m + 1) * pk y * x) = ∑ i, κ x * ∏ u, E i u (y u * x.2 u) := fun x => by
        have p : pk y * x = pk (y * x.2) := (pk_snd_eq_self (pk y * x)).symm
        rw [mul_assoc, p]
        have q := hF (y * x.2)
        rw [← Finset.mul_sum]
        exact congrArg (κ x * ·) q
      have e2 : ∀ i x, κ x * ∏ u, MixedComponents Finset.univ (W i) u (y u * x.2 u) = κ x * ∏ u, E i u (y u * x.2 u) := fun i x => by
        simp [MixedComponents, W]
      simp only [e2] at H1
      rw [gy]
      show ∫ x, κ x * f' (ArchimedeanAntidiagonal K (m + 1) * pk y * x) ∂ν = 0
      simp only [e1]
      rw [integral_finsetSum _ fun i _ => iE i]
      exact H1
    · intro y hy
      choose t ht using hy
      have z0 := h0 (pk t)
      have iW : ∀ i, Integrable (fun x => κ x * ∏ u, (W i u).2 (y u * x.2 u)) ν := fun i =>
        int_prod km kr (fun u => (W i u).2) (fun u => (hWh i u).cont) (fun u => bnd_of_wh hG (hS u).1 (hWh i u)) y v0
      have e1 : ∀ x, κ x * Ws (archimedeanEmbedding (Nat.le_succ m) (pk t) * x) = ∑ i, κ x * ∏ u, (W i u).2 (y u * x.2 u) := fun x => by
        rw [hWg, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        refine Finset.prod_congr rfl fun u _ => ?_
        show Wf i u ((archimedeanEmbedding (Nat.le_succ m) (pk t) * x).2 u) = _
        rw [Prod.snd_mul, Pi.mul_apply, LocalIntegrandEulerProduct.archimedeanEmbedding_snd, ht u]
        rfl
      rw [← integral_finsetSum _ fun i _ => iW i]
      refine Eq.trans (integral_congr_ae (.of_forall fun x => (e1 x).symm)) z0
  obtain ⟨F0, F1, hk⟩ := kt K m b ν inferInstance
  have key : ∀ a a', (LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL (RP K) (CP K) (m + 1)).Test a → (LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL (RP K) (CP K) (m + 1)).Test a' → ∀ g g0,
      RightConvolution₃ ν (fun x => a' (rI x)) Ws g0 * RightConvolution₃ ν (fun x => a (rI x)) w' g =
        RightConvolution₃ ν (fun x => a (rI x)) Ws g * RightConvolution₃ ν (fun x => a' (rI x)) w' g0 := by
    intro a a' ta ta' g g0
    obtain ⟨k, km, kd, kW⟩ := hk a ta
    obtain ⟨k', km', kd', kW'⟩ := hk a' ta'
    set c1 := RightConvolution₃ ν (fun x => a' (rI x)) Ws g0 with hc1
    set c2 := RightConvolution₃ ν (fun x => a (rI x)) Ws g with hc2
    have m1 : Measurable (k g) := km.comp (measurable_const.prodMk measurable_id)
    have m2 : Measurable (k' g0) := km'.comp (measurable_const.prodMk measurable_id)
    have r1 : ∀ r : ℕ, Integrable (fun x => ‖k g x‖ * ht x ^ r) ν := fun r => by
      obtain ⟨C, N, h⟩ := kd r; exact (h g).1
    have r2 : ∀ r : ℕ, Integrable (fun x => ‖k' g0 x‖ * ht x ^ r) ν := fun r => by
      obtain ⟨C, N, h⟩ := kd' r; exact (h g0).1
    have mm := (m1.const_mul c1).sub (m2.const_mul c2)
    have rr := integrable_sub_kernel_mul_height_pow m1 r1 m2 r2 c1 c2
    have hz := hR' (fun x => c1 * k g x - c2 * k' g0 x) mm rr (hfa _ mm rr fun h => by
      rw [rk_lin m1 r1 m2 r2 sc sb, kW Ws sc sb sn, kW' Ws sc sb sn]; ring)
    have t := congrFun hz (archimedeanEmbedding (Nat.le_succ m) 1)
    rw [rk_lin m1 r1 m2 r2 wc' wb', kW w' wc' wb' wn', kW' w' wc' wb' wn', F1] at t
    simp only [Pi.zero_apply] at t
    linear_combination t
  have obj609 : Ws ≠ 0 := by
    intro c
    refine w0' (sep_t ν wc' fun a ta g => ?_)
    obtain ⟨k, km, kd, kW⟩ := hk a ta
    have m1 : Measurable (k g) := km.comp (measurable_const.prodMk measurable_id)
    have r1 : ∀ r : ℕ, Integrable (fun x => ‖k g x‖ * ht x ^ r) ν := fun r => by
      obtain ⟨C, N, h⟩ := kd r; exact (h g).1
    have hz := hR' (k g) m1 r1 (hfa _ m1 r1 fun h => by simp [c, RightConvolution₃])
    have t := congrFun hz (archimedeanEmbedding (Nat.le_succ m) 1)
    rw [kW w' wc' wb' wn', F1, one_mul] at t
    exact t
  obtain ⟨a', ta', g0, hg0⟩ : ∃ a', (LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL (RP K) (CP K) (m + 1)).Test a' ∧ ∃ g0, RightConvolution₃ ν (fun x => a' (rI x)) w' g0 ≠ 0 := by
    by_contra! c
    exact w0' (sep_t ν wc' fun a ta g => c a ta g)
  set c1 := RightConvolution₃ ν (fun x => a' (rI x)) Ws g0 with hc1
  set c2 := RightConvolution₃ ν (fun x => a' (rI x)) w' g0 with hc2
  have e0 : (fun y => c1 * w' y - c2 * Ws y) = 0 := sep_t ν ((continuous_const.mul wc').sub (continuous_const.mul sc)) fun a ta g => by
    rw [kernelOperator_mul_sub_mul ν ta wc' sc]
    have t := key a a' ta ta' g g0
    linear_combination t
  have e1 : Ws = (c1 / c2) • w' + 0 := funext fun y => by
    have t := congrFun e0 y
    simp only [Pi.zero_apply] at t
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, add_zero]
    field_simp
    linear_combination -t
  refine ⟨r, W, hW, obj609, ?_⟩
  show Fac b π Ws
  rw [e1]
  exact (hFO K (m + 1) π b hπ).1 w' 0 _ wF' (hFO K (m + 1) π b hπ).2.1
end CyclicBaseChange.I
end
end
