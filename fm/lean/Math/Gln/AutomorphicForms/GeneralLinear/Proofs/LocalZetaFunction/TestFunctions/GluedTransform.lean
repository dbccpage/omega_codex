import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.TestFunctions.SupportAndSize
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.ModuliAndShifts

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalTestFunctionFourierTransform
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.LocalZetaFunction
open GeneralLinearForms.Proofs₂.MatrixZetaSizeBound GeneralLinearForms.Proofs₂.MatrixZetaFourierTransform

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

def kp (n : ℕ) (v : Pl k) (L : (Ad k)ˣ) (m : ℝ) : ℂ := ((Real.exp (n * n * ln L) / (‖pv v L.val‖ * m) ^ (n * n) : ℝ) : ℂ)

theorem piece [AdeleTopologyProperties k] (hb : St_bas) (hp : St_psi) (lcF : GodementJacquet.AdicCompletionProperMeasure) (hmodv : LocalZetaFunction.ModulusWithGivenComponent) (hl : IdeleLogNormProperties k) (hh : (muP k (Fin (n * n))).IsAddHaarMeasure)
    (v : Pl k) (T : Finset (Pl k)) (D M N a : (Ad k)ˣ) (b : (Fin (n * n) → EE k) → ℝ) (b' : (Fin (n * n) → EE k) → ℂ)
    (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (hD : IsDif D) (hvT : v ∉ T) (ha : ∀ u ∉ T, ‖pv u a.val‖ ≤ 1)
    (hM : IsIntegralAdele₂ M.val) (hMi : pinf M.val = 1) (hMv : ‖pv v M.val‖ < 1) (hN : IsIntegralAdele₂ N.val) (hNi : pinf N.val = 1) (haN : ∀ u, ‖pv u (a * N ^ 2).val‖ = 1)
    (hbn : ∀ u, 0 ≤ b u) (hdec : ∀ P : ℕ, ∃ C, ∀ u, ‖b' u‖ * (1 + ‖u‖) ^ P ≤ C ∧ b u * (1 + ‖u‖) ^ P ≤ C)
    (hP : ∀ D N a : (Ad k)ˣ, IsDif D → IsModulus₂ Set.univ N →
      Continuous (MatrixZetaIntegrals.AdelicMatrixTestFunction N a b) ∧ HasCompactSupport (MatrixZetaIntegrals.AdelicMatrixTestFunction N a b) ∧ ∀ y, ft (MatrixZetaIntegrals.AdelicMatrixTestFunction N a b) y = if ∀ i, IsIntegralAdele₂ ((N * D⁻¹).val * (y i + a.val * MatrixZetaIntegrals.vec 1 i))
        then Real.exp (n * n * ln N) * conj (psi (fn (y ⬝ᵥ MatrixZetaIntegrals.vec 1))) * b' (pinf ∘ y) else 0)
    (Ψ : Mx n (v.adicCompletion k) → ℂ) (hΨ : Ψ ∈ TsF (v.adicCompletion k) n) (Θ' : (Fin (n * n) → Ad k) → ℂ)
    (hΘ : Θ' = Th' v (kp n v (M * N) (μ {x | ‖x‖ ≤ 1}).toReal) (M * N) D a b') :
    Continuous (gluing₂ v Ψ (ThV v T (M * N) a b)) ∧ HasCompactSupport (gluing₂ v Ψ (ThV v T (M * N) a b)) ∧
    ft (gluing₂ v Ψ (ThV v T (M * N) a b)) = gluing₂ v (LocalMatrixFourierTransform₂ v μ Ψ) Θ' ∧ ∀ P : ℕ, ∃ (C : ℝ) (c : (Ad k)ˣ), ∀ x, ‖gluing₂ v Ψ (ThV v T (M * N) a b) x‖ ≤ C * ∏ i, gz P c (x i) ∧
      ‖gluing₂ v (LocalMatrixFourierTransform₂ v μ Ψ) Θ' x‖ ≤ C * ∏ i, gz P c (x i) := by
  have B := hb k
  have pr : ProperSpace (v.adicCompletion k) := (lcF k v).1
  set L := M * N with hLdef
  set m := (μ {x : v.adicCompletion k | ‖x‖ ≤ 1}).toReal with hmdef
  have hL : IsIntegralAdele₂ L.val := by rw [hLdef, Units.val_mul]; exact integralAdele_mul₂ hM hN
  have hDi : IsIntegralAdele₂ (D⁻¹).val := hD.2.1
  have hm : 0 < m := (integrable_bl_and_Fv_bl_eq_Fl (n := n) hb hp lcF v μ hD one_ne_zero 0).1
  have pL := (norm_component_idele_pos_and_inv v L).1
  obtain ⟨δ, hδ, hdc⟩ := decomp (um B v) hΨ
  have hϖ : pv v M.val ≠ 0 := norm_pos_iff.1 (norm_component_idele_pos_and_inv v M).1
  obtain ⟨s, hs0, hs1, hs2⟩ := small hϖ hMv (div_pos hδ pL)
  obtain ⟨Ms, hMs, hMsv⟩ := hmodv k v s hs0 hs1
  set t := pv v (L * Ms).val with htdef
  have htn : ‖t‖ = ‖pv v L.val‖ * ‖s‖ := by rw [htdef, Units.val_mul, map_mul, norm_mul, hMsv]
  have ht0 : t ≠ 0 := norm_pos_iff.1 (norm_component_idele_pos_and_inv v (L * Ms)).1
  have htδ : ‖t‖ < δ := by rw [htn, mul_comm]; exact (lt_div_iff₀ pL).1 hs2
  obtain ⟨X, c, hX⟩ := hdc ‖t‖ (norm_pos_iff.2 ht0) htδ
  have hNt : IsIntegralAdele₂ (L * Ms).val := by rw [Units.val_mul]; exact integralAdele_mul₂ hL hMs.2.1
  have MdU : IsModulus₂ Set.univ (L * Ms) := ⟨by rw [Units.val_mul, hLdef, Units.val_mul, map_mul, map_mul, hMi, hNi, hMs.1, one_mul, one_mul], hNt,
    fun u hu => absurd (Set.mem_univ u) hu⟩
  obtain ⟨hc1, hc2, hft⟩ := hP D (L * Ms) a hD MdU
  set F : Mx n (v.adicCompletion k) → (Fin (n * n) → Ad k) → ℂ := fun x₀ x => MatrixZetaIntegrals.AdelicMatrixTestFunction (L * Ms) a b (x - LocalMatrixAdeleVector v (m1 x₀)) with hFdef
  have hglu : gluing₂ v Ψ (ThV v T L a b) = fun x => ∑ x₀ ∈ X, c x₀ * F x₀ x := by
    funext x
    show Ψ (mv v x) * ThV v T L a b x = _
    rw [hX, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x₀ _ => ?_
    rw [mul_assoc]; congr 1
    exact glu_bl_ThV_eq_Ph_sub B hp v T L Ms a b hMs hvT ha hNt x₀ x
  have hF : ∀ x₀, Continuous (F x₀) ∧ HasCompactSupport (F x₀) := fun x₀ =>
    ⟨hc1.comp (continuous_id.sub continuous_const), hc2.comp_homeomorph (Homeomorph.subRight (LocalMatrixAdeleVector v (m1 x₀)))⟩
  obtain ⟨s1, s2, s3⟩ := adelicFourier_sum₂ hh (hp k).2.2.1 X c F hF
  have hFv : LocalMatrixFourierTransform₂ v μ Ψ = fun y => ∑ x₀ ∈ X, c x₀ * BallIndicatorTransform₂ v D x₀ t m y := by
    funext y
    have : Ψ = fun x => ∑ x₀ ∈ X, c x₀ * bl x₀ ‖t‖ x := funext hX
    rw [this, localFourier_sum₂ B hp v μ X c _ (fun x₀ => (integrable_bl_and_Fv_bl_eq_Fl hb hp lcF v μ hD ht0 x₀).2.1)]
    refine Finset.sum_congr rfl fun x₀ _ => ?_
    rw [(integrable_bl_and_Fv_bl_eq_Fl hb hp lcF v μ hD ht0 x₀).2.2]
  refine ⟨hglu ▸ s1, hglu ▸ s2, ?_, fun P => ?_⟩
  · funext y
    rw [hglu, s3 y]
    show _ = LocalMatrixFourierTransform₂ v μ Ψ (mv v y) * Θ' y
    rw [hFv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x₀ _ => ?_
    rw [hFdef, ft_Ph_sub_eq_glu_Fl B hp hh v L Ms D a b b' hMs hNt hDi (ha v hvT) m (kp n v L m) (kap hl v L Ms hMs hm) hft x₀ y, hΘ]
    unfold gluing₂; ring
  · obtain ⟨C2, hC2⟩ := hdec (P * (n * n))
    obtain ⟨C1, R, hR, hC1, hsup⟩ := exists_bound_and_support_bound_of_mem_TsF hΨ
    obtain ⟨r1, hr0, hr1, hr2⟩ := small hϖ hMv (inv_pos.2 hR)
    have hd0 : pv v (D⁻¹).val ≠ 0 := norm_pos_iff.1 (norm_component_idele_pos_and_inv v D⁻¹).1
    have htd : ‖t * pv v (D⁻¹).val‖ ≤ 1 := by rw [norm_mul]; exact mul_le_one₀ (hNt v) (norm_nonneg _) (hDi v)
    obtain ⟨cr, hcr, hcrv⟩ := hmodv k v (r1 * (t * pv v (D⁻¹).val)) (mul_ne_zero hr0 (mul_ne_zero ht0 hd0))
      (by rw [norm_mul]; exact mul_le_one₀ hr1 (norm_nonneg _) htd)
    have hN2 : IsIntegralAdele₂ (N ^ 2).val := by rw [Units.val_pow_eq_pow_val, sq]; exact integralAdele_mul₂ hN hN
    have hLD : IsIntegralAdele₂ (L * D⁻¹).val := by rw [Units.val_mul]; exact integralAdele_mul₂ hL hDi
    have hE : IsIntegralAdele₂ (L * D⁻¹ * N ^ 2).val := by rw [Units.val_mul]; exact integralAdele_mul₂ hLD hN2
    have a1 := fun x => norm_testFunction_le_majorant B hp v T L a cr b hL hcr Ψ C1 C2 P hC1 (fun w hw a' b'' => by
      rw [hcrv, mul_assoc, norm_mul, norm_mul]
      have h1 : ‖r1‖ * ‖w a' b''‖ ≤ 1 := by
        calc ‖r1‖ * ‖w a' b''‖ ≤ R⁻¹ * R := mul_le_mul hr2.le (hsup w hw a' b'') (norm_nonneg _) (inv_pos.2 hR).le
          _ = 1 := inv_mul_cancel₀ hR.ne'
      calc ‖r1‖ * (‖t * pv v (D⁻¹).val‖ * ‖w a' b''‖) = ‖t * pv v (D⁻¹).val‖ * (‖r1‖ * ‖w a' b''‖) := by ring
        _ ≤ 1 := mul_le_one₀ htd (by positivity) h1) hbn (fun u => (hC2 u).2) x
    set C1' := ∑ x₀ ∈ X, ‖c x₀‖ * (‖t‖ * m) ^ (n * n) with hC1'
    have a2 := fun x => norm_transform_le_majorant B hp v (kp n v L m) L D a N cr b' hLD hN2 haN hcr (LocalMatrixFourierTransform₂ v μ Ψ) C1' C2 P (fun w => by
      rw [hFv]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x₀ _ => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_Fl_le_pow hp v D x₀ t hm.le w) (norm_nonneg _)) (fun w hw a' b'' => by
      have : ∀ a b, ‖t * pv v (D⁻¹).val * w a b‖ ≤ 1 := by
        by_contra hcon
        apply hw
        rw [hFv]
        exact Finset.sum_eq_zero fun x₀ _ => by rw [ballIndicatorTransform_eq_zero v D x₀ t m w hcon, mul_zero]
      rw [hcrv, mul_assoc, norm_mul]
      exact mul_le_one₀ hr1 (norm_nonneg _) (this a' b'')) (fun u => (hC2 u).1) x
    refine ⟨max (C1 * C2) (C1' * (‖kp n v L m‖ * C2)), L * D⁻¹ * N ^ 2 * cr, fun x => ?_⟩
    have hg : 0 ≤ ∏ i, gz P (L * D⁻¹ * N ^ 2 * cr) (x i) := Finset.prod_nonneg fun i _ => zero_le_decayFunction _ _ _
    have hC0 : 0 ≤ C1 * C2 := mul_nonneg ((norm_nonneg _).trans (hC1 0)) (le_trans (by positivity) (hC2 0).1)
    constructor
    · refine (a1 x).trans ?_
      refine mul_le_mul (le_max_left _ _) ?_ (Finset.prod_nonneg fun i _ => zero_le_decayFunction _ _ _) (hC0.trans (le_max_left _ _))
      exact Finset.prod_le_prod₀ (fun i _ => zero_le_decayFunction _ _ _) fun i _ => decayFunction_le_mul_of_integral P _ cr hE _
    · rw [hΘ]
      exact (a2 x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hg)

end GeneralLinearForms.Proofs₂.LocalTestFunctionFourierTransform
