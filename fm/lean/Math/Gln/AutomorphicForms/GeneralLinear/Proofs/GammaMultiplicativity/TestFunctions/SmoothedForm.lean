import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.Evaluation.TwistInvariance
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.Recurrence.LevelSpan
import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.WhittakerCoefficient

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.SmoothedTranslates
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.AdelicAnalysis GeneralLinearForms.LocalZetaFunction
open GeneralLinearForms.Proofs₂.LocalRayVector (act_def cont_act inv_act moderateGrowth_act₂)
open GeneralLinearForms.Proofs₂.GammaGlobalIntegralEvaluation

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

theorem inverseTranspose_one_eq_one {R : Type} [CommRing R] : transposeInverse₃ (1 : GL (Fin n) R) = 1 := Units.ext (by simp [transposeInverse₃])

theorem archComponent_inverseTranspose (y : G k n) : glInfiniteComponent (transposeInverse₃ y) = transposeInverse₃ (glInfiniteComponent y) := GeneralLinearForms.Proofs₂.GoodIntegrandPeriodBound.map_tinv' _ y
theorem localComponent_inverseTranspose (w : Pl k) (y : G k n) : gv w (transposeInverse₃ y) = transposeInverse₃ (gv w y) := GeneralLinearForms.Proofs₂.GoodIntegrandPeriodBound.map_tinv' _ y

theorem g1 {M : (Ad k)ˣ} {S : Set (Pl k)} {y : G k n} (h : Near S 0 M y) : glInfiniteComponent y = 1 := Units.ext (sub_eq_zero.1 (norm_le_zero_iff.1 h.1))

theorem near_inverseTranspose (hb : St_bas) (hc : St_cmp) {M : (Ad k)ˣ} {y : G k n} (h : Near Set.univ 0 M y) : Near Set.univ 0 M (transposeInverse₃ y) := by
  refine ⟨by rw [archComponent_inverseTranspose, g1 h, inverseTranspose_one_eq_one]; simp, fun v hv => absurd (Set.mem_univ v) hv, fun v => ?_⟩
  rw [localComponent_inverseTranspose]
  have hk : gv v y ∈ PrincipalCongruenceSubgroup₉ v n (pv v M.val) := h.2.2 v
  have hi := GeneralLinearForms.Proofs₂.GammaRecurrenceRelation.Kl_inv hb hc v hk
  refine ⟨((hc k n).ko v _).2 fun a b => ⟨(((hc k n).ko v _).1 hk.1 b a).2, (((hc k n).ko v _).1 hk.1 b a).1⟩, fun a b => ?_⟩
  have := hi.2 b a
  have e : ((transposeInverse₃ (gv v y)).val - 1) a b = ((gv v y)⁻¹.val - 1) b a := by
    rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.one_apply]
    congr 1
    exact if_congr eq_comm rfl rfl
  rw [e]; exact this

theorem lev_comp_inverseTranspose (hb : St_bas) (hc : St_cmp) {M : (Ad k)ˣ} {F : G k n → ℂ} (h : Lev Set.univ M F) : Lev Set.univ M (F ∘ transposeInverse₃) := fun y g hy => by
  show F (transposeInverse₃ (g * y)) = F (transposeInverse₃ g)
  rw [GeneralLinearForms.Proofs₂.QuotientMeasureRightInvariance.invTranspose_mul₁₂]
  exact h _ _ (near_inverseTranspose hb hc hy)

theorem lev_act [AdeleTopologyProperties k] (C : AdelicGLComponentProperties k n) (μ : G k n →₀ ℂ) {M : (Ad k)ˣ} {F : G k n → ℂ} (hL : Lev Set.univ M F) : ∃ M₀, IsModulus₂ Set.univ M₀ ∧ Lev Set.univ M₀ (act μ F) := by
  have hW := C.opn 1 M one_pos
  have hU : (⋂ y ∈ μ.support, {z : G k n | y⁻¹ * z * y ∈ {y : G k n | Near Set.univ 1 M y}}) ∈ 𝓝 (1 : G k n) := by
    refine (Filter.biInter_finset_mem _).2 fun y _ => ?_
    have hcont : Continuous fun z : G k n => y⁻¹ * z * y := (continuous_const.mul continuous_id).mul continuous_const
    exact hcont.continuousAt.preimage_mem_nhds (by simpa using hW)
  obtain ⟨ε, M₀, hε, hM₀, hN⟩ := C.nhd' _ hU
  refine ⟨M₀, hM₀, fun z g hz => ?_⟩
  have hz' : Near Set.univ ε M₀ z := ⟨hz.1.trans hε.le, hz.2⟩
  rw [act_def, act_def]
  refine Finset.sum_congr rfl fun y hy => ?_
  have h1 : Near Set.univ 1 M (y⁻¹ * z * y) := Set.mem_iInter₂.1 (hN z hz') y hy
  have h2 : Near Set.univ 0 M (y⁻¹ * z * y) := ⟨by rw [map_mul, map_mul, g1 hz, map_inv]; simp, h1.2⟩
  have e : g * z * y = g * y * (y⁻¹ * z * y) := by group
  rw [e, hL _ _ h2]

theorem main : EisensteinSums.FourierCoefficientSlowlyIncreasing → ReductionTheory.ReductionTheoryDef3 → SymmetricFunctions.St_cos → AdelicAnalysis.St_cmp → RecurrencesAndSeparation.CoefficientTranslationLinearity → AdelicAnalysis.St_bas → ReductionTheory.St_mat → ReductionTheory.ReductionTheoryDef5 → GodementJacquet.St_ht → EisensteinSums.MirabolicCoefficientProperties → EisensteinSums.ArchimedeanKernelConvolution → GaugeLinearCombination → SmoothedWhittakerTranslatesGauge → SmoothingKernelTransposeInverse → DualSatakeParametersInverse → SmoothedTranslateProperties := by
  intro _ _ hcos hc hcoL hb hm hu hht _ hcvE hggS hgau hkdT _ k _ _ _ m r c S a ν _ κ Φ μ hc0 hAA hMG hK hμ
  obtain ⟨K₀, K₁, hcv⟩ := hcvE k (m + 1) r ν κ (Nat.succ_pos m) hK
  obtain ⟨C, hC⟩ := hMG.2
  obtain ⟨cΨ, bΨ, -, iΨ, lΨ, sΨ, -, -⟩ := hcv Φ C hMG.1 hC
  obtain ⟨M, -, hLev⟩ := hAA.lev
  obtain ⟨hK', hT⟩ := hkdT k (m + 1) r ν κ hK
  have hMG' := moderateGrowth_comp_transposeInv hu hht hMG
  obtain ⟨K₀', K₁', hcv'⟩ := hcvE k (m + 1) r ν (κ ∘ transposeInverse₃) (Nat.succ_pos m) hK'
  obtain ⟨C', hC'⟩ := hMG'.2
  obtain ⟨cΨ', -⟩ := hcv' (Φ ∘ transposeInverse₃) C' hMG'.1 hC'
  refine ⟨moderateGrowth_act₂ (hht k (m + 1)) μ ⟨cΨ, K₀ * C, bΨ⟩, inv_act μ (iΨ _ hAA.inv), lev_act (hc k (m + 1)) μ (lΨ M hLev),
    fun u hu' => ⟨sat_act hc hcos μ (fun y hy => (hμ y hy).2 u (by simpa using hu')) (sΨ u _ (hAA.sat u hu').1), (hAA.sat u hu').2⟩, fun y hy => ⟨?_, ?_⟩⟩
  · exact gaugeBound_whittakerCoeff_act hcoL hggS c _ cΨ (fun y hy => hgau k m r c ν κ Φ M hc0 hK hMG hAA.inv hLev y hy) μ (fun y hy => (hμ y hy).1) y hy
  · rw [act_comp_transposeInv, hT Φ]
    exact gaugeBound_whittakerCoeff_act hcoL hggS c _ cΨ' (fun y hy => hgau k m r c ν (κ ∘ transposeInverse₃) (Φ ∘ transposeInverse₃) M hc0 hK' hMG' (invariant_comp_transposeInv₂ hm hAA.inv) (lev_comp_inverseTranspose hb hc hLev) y hy)
      (μ.mapDomain transposeInverse₃) (supp_map transposeInverse₃ μ (fun y => glInfiniteComponent y = 1) fun y hy => by rw [archComponent_inverseTranspose, (hμ y hy).1, inverseTranspose_one_eq_one]) y hy

end GeneralLinearForms.Proofs₂.SmoothedTranslates
