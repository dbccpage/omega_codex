import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.ModuliAndShifts
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.ZetaIntegral.HaarMeasureMatrices
import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.LocalGroups.CongruenceSubgroup

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalZetaInvariantMeasure
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.LocalZetaFunction GeneralLinearForms.Proofs₂.L_j35 GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS

section
variable {K : Type} [NormedField K] {n : ℕ}
theorem unitOfMatrix_val₃ {x : Mx n K} (h : IsUnit (of x)) : (uf x).val = of x := by
  unfold uf; rw [dif_pos h]; exact h.unit_spec
theorem continuousOn_uf_isUnit : ContinuousOn (uf : Mx n K → _) {y : Mx n K | IsUnit (of y)} := fun x hx => (continuousAt_toUnit x hx).continuousWithinAt
theorem measurable_unitOfMatrix [ProperSpace K] [MeasurableSpace K] [BorelSpace K] : Measurable (uf : Mx n K → GL (Fin n) K) := by
  have e : (uf : Mx n K → GL (Fin n) K) = {y : Mx n K | IsUnit (of y)}.piecewise uf (fun _ => 1) := by
    funext x
    by_cases h : IsUnit (of x)
    · simp [Set.piecewise, h]
    · simp [Set.piecewise, h, uf]
  rw [e]
  exact ContinuousOn.measurable_piecewise continuousOn_uf_isUnit continuousOn_const unit_open.measurableSet
theorem uf_Rw_eq_uf_mul {x : Mx n K} (h : IsUnit (of x)) (w : GL (Fin n) K) : uf (RightMulByUnit w x) = uf x * w := by
  have h' : IsUnit (of (RightMulByUnit w x)) := h.mul w.isUnit
  apply Units.ext
  rw [unitOfMatrix_val₃ h', Units.val_mul, unitOfMatrix_val₃ h]
  rfl
end

variable {k : Type} [Field k] [NumberField k] {n : ℕ} {v : Pl k}

theorem cj (A : AdeleComponentProperties k) : Continuous (finitePlaceEmbedding v : _ → G k n) := Continuous.units_map _ (by
  show Continuous fun g : Matrix (Fin n) (Fin n) (v.adicCompletion k) => (1 + (g - 1).map (ev v) : Matrix (Fin n) (Fin n) (Ad k))
  exact continuous_const.fun_add ((continuous_id.fun_sub continuous_const).matrix_map (A.cont.2.2 v).2))

theorem norm_det_of_mem_maximalCompact₉ {x : GL (Fin n) (v.adicCompletion k)} (hx : x ∈ KO v n) : ‖x.val.det‖ = 1 := by
  obtain ⟨x', rfl⟩ := hx
  have e0 : (GeneralLinearGroup.map (v.adicCompletionIntegers k).subtype x').val.det = (v.adicCompletionIntegers k).subtype (GeneralLinearGroup.det x').val :=
    ((v.adicCompletionIntegers k).subtype.map_det x'.val).symm
  rw [e0]
  have h1 : ∀ u : (v.adicCompletionIntegers k)ˣ, ‖(v.adicCompletionIntegers k).subtype u.val‖ ≤ 1 := fun u => by
    have := u.val.2
    rw [HeightOneSpectrum.mem_adicCompletionIntegers] at this
    exact (Valued.toNormedField.norm_le_one_iff).2 this
  set u := GeneralLinearGroup.det x'
  have h2 : ‖(v.adicCompletionIntegers k).subtype u.val‖ * ‖(v.adicCompletionIntegers k).subtype (u⁻¹).val‖ = 1 := by
    rw [← norm_mul, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one, norm_one]
  nlinarith [h1 u, h1 u⁻¹, norm_nonneg ((v.adicCompletionIntegers k).subtype u.val), norm_nonneg ((v.adicCompletionIntegers k).subtype (u⁻¹).val)]

theorem main : AdelicAnalysis.St_bas → ReductionTheory.ReductionTheoryDef5 → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → AdelicAnalysis.St_cmp → NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.ZetaIntegrandIntegrable → St_mod → ModulusWithGivenComponent → LevelIffLocalLevel → AdelicAnalysis.AllIdeleLogNormProperties → HaarSplitsAtOnePlace := by
  intro hb hu hl2 hlin hc _ hlc _ _ _ _ _ k _ _ _ v n μ _ t ht ht1
  have : ProperSpace (v.adicCompletion k) := (hlc k v).1
  obtain ⟨-, hL⟩ := hlin _ μ _ _ (hl2 k v μ inferInstance)
  obtain ⟨hun, -, -, hR⟩ := hL n n
  have := (hu k n).1
  have Bs := hb k
  have C := hc k n
  have : SigmaFinite (muM μ n n) := by unfold muM; infer_instance
  have i1 : (Measure.pi fun _ : Fin n => μ).IsOpenPosMeasure := inferInstance
  have : (muM μ n n).IsOpenPosMeasure := by unfold muM; infer_instance
  have : IsFiniteMeasureOnCompacts (muM μ n n) := by unfold muM; infer_instance
  have : SFinite (nu μ n) := by unfold nu; infer_instance
  have hun' : ∀ᵐ x ∂nu μ n, IsUnit (of x) := (withDensity_absolutelyContinuous _ _).ae_le hun
  have hJ : Measurable fun x : Mx n (v.adicCompletion k) => (finitePlaceEmbedding v (uf x) : G k n) := (cj Bs).measurable.comp measurable_unitOfMatrix
  have hKo := isOpen_congruenceSubgroup₄ Bs C v ht
  have hA : MeasurableSet (CongruenceSetAt v n t) := (hKo.preimage (C.cont.2.2 v)).measurableSet
  set S0 : Set (Mx n (v.adicCompletion k)) := {x | uf x ∈ PrincipalCongruenceSubgroup₉ v n t} with hS0
  have hS0m : MeasurableSet S0 := measurable_unitOfMatrix hKo.measurableSet
  have hV : ∀ y : G k n, nu μ n {x | y * (finitePlaceEmbedding v (uf x))⁻¹ ∈ CongruenceSetAt v n t} = nu μ n S0 := by
    intro y
    rw [← nu_map μ (gv v y)⁻¹ (hR _), Measure.map_apply (Rw_meas _) hS0m, nu_map μ (gv v y)⁻¹ (hR _)]
    apply measure_congr
    filter_upwards [hun'] with x hx
    apply propext
    show gv v (y * (finitePlaceEmbedding v (uf x))⁻¹) ∈ PrincipalCongruenceSubgroup₉ v n t ↔ uf (RightMulByUnit (gv v y)⁻¹ x) ∈ PrincipalCongruenceSubgroup₉ v n t
    rw [uf_Rw_eq_uf_mul hx, map_mul, map_inv, (C.jF v _).2.1, ← mem_congruenceSubgroup_iff₂ Bs C, ← mem_congruenceSubgroup_iff₂ Bs C, ← Subgroup.inv_mem_iff, _root_.mul_inv_rev, inv_inv]
  have hm2 : MeasurableSet ({y : Mx n (v.adicCompletion k) | IsUnit (of y)} ∩ uf ⁻¹' (PrincipalCongruenceSubgroup₉ v n t)) := unit_open.measurableSet.inter hS0m
  have hV1 : nu μ n S0 = muM μ n n ({y | IsUnit (of y)} ∩ uf ⁻¹' (PrincipalCongruenceSubgroup₉ v n t)) := by
    have e1 : nu μ n S0 = nu μ n ({y | IsUnit (of y)} ∩ uf ⁻¹' (PrincipalCongruenceSubgroup₉ v n t)) := by
      apply measure_congr
      filter_upwards [hun'] with x hx
      apply propext
      exact ⟨fun h => ⟨hx, h⟩, fun h => h.2⟩
    rw [e1, nu, withDensity_apply _ hm2, ← setLIntegral_one]
    apply setLIntegral_congr_fun hm2
    intro x hx
    have := norm_det_of_mem_maximalCompact₉ hx.2.1
    rw [unitOfMatrix_val₃ hx.1] at this
    simp [dn, this]
  have hpos : nu μ n S0 ≠ 0 := by
    rw [hV1]
    refine ((continuousOn_uf_isUnit.isOpen_inter_preimage unit_open hKo).measure_pos _ ⟨of.symm 1, ?_, ?_⟩).ne'
    · exact isUnit_one
    · have : uf (of.symm (1 : Matrix (Fin n) (Fin n) (v.adicCompletion k))) = 1 := Units.ext (unitOfMatrix_val₃ (x := of.symm 1) isUnit_one)
      show uf _ ∈ PrincipalCongruenceSubgroup₉ v n t
      rw [this]
      exact (KlS Bs C v t).one_mem
  have hfin : nu μ n S0 ≠ ∞ := by
    rw [hV1]
    refine ((measure_mono ?_).trans_lt (isCompact_closedBall (0 : Mx n (v.adicCompletion k)) 1).measure_lt_top).ne
    intro x hx
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro a
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro b
    have := ((C.ko v _).1 hx.2.1 a b).1
    rwa [unitOfMatrix_val₃ hx.1] at this
  have hT : 0 < (nu μ n S0).toReal := ENNReal.toReal_pos hpos hfin
  refine ⟨(nu μ n S0).toReal⁻¹, inv_pos.2 hT, fun H hH => ?_⟩
  have hk := key_int (Measure.haar : Measure (G k n)) (nu μ n) _ hJ _ hA _ hV hfin H hH
  have hin : ∀ y : G k n, ∫ x, ex0 (fun z => H (y * finitePlaceEmbedding v z)) x * ((‖(of x).det‖ ^ n)⁻¹ : ℝ) ∂muM μ n n = ∫ x, H (y * finitePlaceEmbedding v (uf x)) ∂nu μ n := by
    intro y
    rw [nu, integral_withDensity_eq_integral_toReal_smul dn_meas (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards [hun] with x hx
    simp only [ex0, uf, dif_pos hx, dn]
    rw [ENNReal.toReal_ofReal (by positivity), Complex.real_smul, mul_comm]
  simp_rw [hin]
  rw [hk, ← mul_assoc]
  push_cast
  rw [inv_mul_cancel₀ (by exact_mod_cast hT.ne'), one_mul]

end GeneralLinearForms.Proofs₂.LocalZetaInvariantMeasure
