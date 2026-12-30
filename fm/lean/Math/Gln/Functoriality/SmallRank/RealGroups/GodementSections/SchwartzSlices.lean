import Gln.Functoriality.SmallRank.RealGroups.GodementSections.GaugeCalculus
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.Part04
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.GodementSections.EuclideanFourierIntegrals
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
open BaseChangeAndInduction.Pc
section gen
variable {U F : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup F] [NormedSpace ℝ F]
def schwartzProdSlice (x : U) : SchwartzMap (U × F) ℂ →L[ℂ] SchwartzMap F ℂ :=
  SchwartzMap.compCLM ℂ (g := fun z : F => (x, z))
    (by
      have := ((ContinuousLinearMap.inr ℝ U F).hasTemperateGrowth).add (Function.HasTemperateGrowth.const ((x, 0) : U × F))
      convert this using 1
      ext z <;> simp)
    ⟨1, 1, fun z => by
      have : ‖z‖ ≤ ‖((x, z) : U × F)‖ := le_max_right _ _
      simp only [pow_one, one_mul]; linarith⟩
theorem schwartzProdSlice_apply (x : U) (z : F) (Ψ : SchwartzMap (U × F) ℂ) : schwartzProdSlice x Ψ z = Ψ (x, z) := rfl
theorem norm_iteratedFDeriv_schwartzProdSlice_le (x : U) (z : F) (Ψ : SchwartzMap (U × F) ℂ) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (schwartzProdSlice x Ψ) z‖ ≤ ‖iteratedFDeriv ℝ k Ψ (x, z)‖ := by
  have e : (schwartzProdSlice x Ψ : F → ℂ) = (fun p : U × F => Ψ (p + (x, 0))) ∘ (ContinuousLinearMap.inr ℝ U F) := by
    ext z; simp [schwartzProdSlice_apply]
  have hG : ContDiff ℝ (⊤ : ℕ∞) fun p : U × F => Ψ (p + (x, 0)) := (Ψ.smooth ⊤).comp (by fun_prop)
  rw [e]
  refine (nrm_comp _ hG k z).trans ?_
  have i1 : ‖ContinuousLinearMap.inr ℝ U F‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by simp [Prod.norm_def]
  rw [iteratedFDeriv_comp_add_right]
  have : (ContinuousLinearMap.inr ℝ U F z + (x, 0) : U × F) = (x, z) := by ext <;> simp
  rw [this]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) i1)
theorem schwartzProdSlice_seminorm_bound {m M : ℕ} {B : ℝ} {Ψ : SchwartzMap (U × F) ℂ} (h : Sn (m + M) B Ψ) (x : U) :
    Sn m (2 ^ (m + M) * B / (1 + ‖x‖) ^ M) (schwartzProdSlice x Ψ) := by
  have B0 := h.nonneg
  intro k hk j hj
  refine SchwartzMap.seminorm_le_bound ℝ k j _ (by positivity) fun z => ?_
  rw [le_div_iff₀ (by positivity)]
  have a := h.ap (k := k + M) (n := j) (by omega) (by omega) (x, z)
  have n1 : ‖z‖ ≤ 1 + ‖((x, z) : U × F)‖ := by
    have : ‖z‖ ≤ ‖((x, z) : U × F)‖ := le_max_right _ _
    linarith
  have n2 : 1 + ‖x‖ ≤ 1 + ‖((x, z) : U × F)‖ := by
    have : ‖x‖ ≤ ‖((x, z) : U × F)‖ := le_max_left _ _
    linarith
  calc _ ≤ (1 + ‖((x, z) : U × F)‖) ^ k * ‖iteratedFDeriv ℝ j Ψ (x, z)‖ * (1 + ‖((x, z) : U × F)‖) ^ M := by
        have := norm_iteratedFDeriv_schwartzProdSlice_le x z Ψ j
        gcongr
    _ = (1 + ‖((x, z) : U × F)‖) ^ (k + M) * ‖iteratedFDeriv ℝ j Ψ (x, z)‖ := by ring
    _ ≤ _ := a
theorem map_schwartzProdSlice_decay (T : SchwartzMap F ℂ →L[ℂ] SchwartzMap F ℂ) (Ψ : SchwartzMap (U × F) ℂ) (N M : ℕ) :
    ∃ C : ℝ, ∀ x y, ‖T (schwartzProdSlice x Ψ) y‖ ≤ C * ((1 + ‖x‖) ^ N)⁻¹ * ((1 + ‖y‖) ^ M)⁻¹ := by
  obtain ⟨m, C, C0, h⟩ := schwartzSeminormsBounded_continuousLinearMap T M
  obtain ⟨B, hB⟩ := sn_ex (m + N) Ψ
  refine ⟨2 ^ M * (C * (2 ^ (m + N) * B)), fun x y => ?_⟩
  have a := (h _ _ (schwartzProdSlice_seminorm_bound hB x)).ap (k := M) (n := 0) le_rfl M.zero_le y
  rw [norm_iteratedFDeriv_zero, mul_comm] at a
  rw [← div_eq_mul_inv _ ((1 + ‖y‖) ^ M), le_div_iff₀ (by positivity)]
  exact a.trans_eq (by ring)
end gen
def sE : ((Fin n → Fin n → 𝕜) × (Fin n → 𝕜)) ≃L[ℝ] (Fin n → Fin (n + 1) → 𝕜) := LinearEquiv.toContinuousLinearEquiv
  { toFun := fun p => snc p.1 p.2
    invFun := fun ξ => (fun r c => ξ r c.castSucc, fun r => ξ r (Fin.last n))
    map_add' := fun p q => by
      funext r c; induction c using Fin.lastCases <;> simp [snc]
    map_smul' := fun a p => by
      funext r c; induction c using Fin.lastCases <;> simp [snc]
    left_inv := fun p => by ext <;> simp [snc]
    right_inv := fun ξ => by
      funext r c; induction c using Fin.lastCases <;> simp [snc] }
theorem measurePreserving_sE : MeasurePreserving (sE : _ → Fin n → Fin (n + 1) → 𝕜) ((volume : Measure (Fin n → Fin n → 𝕜)).prod volume) := by
  have h1 := (volume_measurePreserving_arrowProdEquivProdArrow (Fin n → 𝕜) 𝕜 (Fin n)).symm
  have h2 := ((measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => (volume : Measure 𝕜)) (Fin.last n)).symm).comp
    (Measure.measurePreserving_swap (μ := (volume : Measure (Fin n → 𝕜))) (ν := (volume : Measure 𝕜)))
  have h3 := (measurePreserving_pi _ _ fun _ : Fin n => h2).comp h1
  have e : (sE : _ → Fin n → Fin (n + 1) → 𝕜) = _ := funext fun p => funext fun r =>
    show (Fin.snoc (p.1 r) (p.2 r) : Fin (n + 1) → 𝕜) = Fin.insertNth (α := fun _ => 𝕜) (Fin.last n) (p.2 r) (p.1 r) from
      (Fin.insertNth_last' _ _).symm
  rw [e]; exact h3
theorem ps_c (b : Bool) : Continuous (ps b : 𝕜 → ℂ) := by unfold ps; fun_prop
theorem ps_nrm (b : Bool) (x : 𝕜) : ‖ps b x‖ = 1 := by
  rw [SchwartzFourierTransform.ps_eq, mul_right_comm, show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by simp, ← Complex.ofReal_mul,
    Complex.norm_exp_ofReal_mul_I]
theorem ps_sub (x y : 𝕜) : ps true (x + -y) = ps true x * ps false y := by
  unfold ps; rw [← Complex.exp_add]; congr 1; simp; ring
def cS (Φ : SchwartzMatrixSpace 𝕜 n (n + 1)) : SchwartzMap ((Fin n → Fin n → 𝕜) × (Fin n → 𝕜)) ℂ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ sE Φ
theorem cS_ap (Φ : SchwartzMatrixSpace 𝕜 n (n + 1)) (x y) : cS Φ (x, y) = Φ (snc x y) := rfl
theorem d1 : ((dk 𝕜 : ℂ) ^ n) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (SchwartzFourierTransform.realDegree_pos₁₀ (𝕜 := 𝕜)).ne')
theorem integral_mul_ps_eq_inv_mul_ft (b : Bool) (f : (Fin n → 𝕜) → ℂ) (η) : ∫ y, f y * ps b (η ⬝ᵥ y) = ((dk 𝕜 : ℂ) ^ n)⁻¹ * ft b f η := by
  rw [ft, Fintype.card_fin, inv_mul_cancel_left₀ d1]; simp only [dotProduct_comm η]
theorem pY_eq_smul_ftS_slice (b : Bool) (Φ : SchwartzMatrixSpace 𝕜 n (n + 1)) (x) :
    pY b Φ x = ⇑((((dk 𝕜 : ℂ) ^ n)⁻¹ • SchwartzFourierTransform.ftS b) (schwartzProdSlice x (cS Φ))) := funext fun η => by
  rw [pY, integral_mul_ps_eq_inv_mul_ft]; show _ = _ * SchwartzFourierTransform.ftS b (schwartzProdSlice x (cS Φ)) η; rw [SchwartzFourierTransform.coe_schwartzFourierTransform]; rfl
theorem fk : SchwartzFourierProperties := by
  intro 𝕜 _ n Φ
  have : (volume : Measure (Fin n → 𝕜)).IsAddHaarMeasure := inferInstance
  have : (volume : Measure (Fin (n + 1) → 𝕜)).IsAddHaarMeasure := inferInstance
  have : (volume : Measure (Fin n → Fin n → 𝕜)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  have : (volume : Measure (Fin n → Fin (n + 1) → 𝕜)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  have cc := (cS Φ).continuous
  set Φ' : SchwartzMatrixSpace 𝕜 n (n + 1) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ) (SchwartzFourierTransform.matrixFourierSchwartz true Φ)
  have e' : ⇑Φ' = fun ξ => matrixFourierTransform true Φ (-ξ) := by rw [← SchwartzFourierTransform.matrixFourierSchwartz_coe]; rfl
  have k2 := map_schwartzProdSlice_decay (ContinuousLinearMap.id ℂ _) (cS Φ)
  refine ⟨fun b => ⟨?_, fun N M => ?_⟩, ⟨cc.measurable, k2⟩, fun x => ⟨_, (pY_eq_smul_ftS_slice false Φ x).symm, ?_⟩, ⟨Φ', e'⟩, fun η => ?_⟩
  · have : Continuous fun q : ((Fin n → Fin n → 𝕜) × (Fin n → 𝕜)) × (Fin n → 𝕜) =>
        cS Φ (q.1.1, q.2) * ps b (q.1.2 ⬝ᵥ q.2) :=
      (cc.comp (by fun_prop)).mul ((ps_c b).comp (continuous_fst.snd.dotProduct continuous_snd))
    exact this.stronglyMeasurable.integral_prod_right'.measurable
  · simp only [pY_eq_smul_ftS_slice]; exact map_schwartzProdSlice_decay _ _ N M
  · rw [← SchwartzFourierTransform.coe_schwartzFourierTransform, _root_.smul_apply, map_smul]
    funext η
    show _ * SchwartzFourierTransform.ftS true (SchwartzFourierTransform.ftS false (schwartzProdSlice x (cS Φ))) η = _
    rw [SchwartzFourierTransform.coe_schwartzFourierTransform, SchwartzFourierTransform.coe_schwartzFourierTransform]
    erw [fourier_inversion_of_integrable false (schwartzProdSlice x (cS Φ)).continuous (schwartzProdSlice x (cS Φ)).integrable
      (by rw [← SchwartzFourierTransform.coe_schwartzFourierTransform]; exact SchwartzMap.integrable _)]
    rfl
  refine ⟨schwartzProdSlice η (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.prodComm ℝ _ _) (cS Φ)),
    fun x => rfl, fun x => ?_⟩
  set f : (Fin n → 𝕜) → ℂ := fun z => matrixFourierTransform true (fun a => Φ (snc a z)) (-x) with hf
  have me := (sE (𝕜 := 𝕜) (n := n)).toHomeomorph.measurableEmbedding
  have iS : Integrable (cS Φ) (volume.prod volume) := (measurePreserving_sE.integrable_comp_emb me).2 Φ.integrable
  have c1 : Continuous fun a : Fin n → Fin n → 𝕜 => ps true (∑ i, a i ⬝ᵥ (-x) i) :=
    (ps_c _).comp (continuous_finsetSum _ fun i _ => (continuous_apply i).dotProduct continuous_const)
  have i1 : Integrable (fun p : (Fin n → Fin n → 𝕜) × (Fin n → 𝕜) => cS Φ p * ps true (∑ i, p.1 i ⬝ᵥ (-x) i))
      (volume.prod volume) :=
    iS.mul_bdd (c := 1) (c1.comp continuous_fst).aestronglyMeasurable (.of_forall fun p => (ps_nrm _ _).le)
  have key : ∀ y, ft false f y = matrixFourierTransform true Φ (-snc x y) := fun y => by
    have i2 : Integrable (fun p : (Fin n → Fin n → 𝕜) × (Fin n → 𝕜) =>
        cS Φ p * ps true (∑ i, p.1 i ⬝ᵥ (-x) i) * ps false (p.2 ⬝ᵥ y)) (volume.prod volume) :=
      i1.mul_bdd (c := 1) ((ps_c _).comp (continuous_snd.dotProduct continuous_const)).aestronglyMeasurable
        (.of_forall fun p => (ps_nrm _ _).le)
    rw [matrixFourierTransform, ← measurePreserving_sE.integral_comp me, integral_congr_ae (g := _) (.of_forall fun p => ?_), integral_prod_symm _ i2, ft]
    · simp only [hf, matrixFourierTransform, mul_assoc _ (integral _ _), integral_const_mul, integral_mul_const, Fintype.card_fin, cS_ap]
      ring
    · show Φ (snc p.1 p.2) * ps true (∑ i, snc p.1 p.2 i ⬝ᵥ (-snc x y) i) = Φ (snc p.1 p.2) * _ * _
      rw [mul_assoc, ← ps_sub]
      congr 2
      simp [snc, dotProduct, Fin.sum_univ_castSucc, Finset.sum_add_distrib, add_comm]
  have fc : Continuous f := by
    obtain ⟨C, hC⟩ := k2 (Module.finrank ℝ (Fin n → Fin n → 𝕜) + 1) 0
    refine continuous_const.mul (continuous_of_dominated
      (bound := fun a => C * (1 + ‖a‖) ^ (-((Module.finrank ℝ (Fin n → Fin n → 𝕜) + 1 : ℕ) : ℝ)))
      (fun z => ((cc.comp (continuous_id.prodMk continuous_const)).mul c1).aestronglyMeasurable)
      (fun z => .of_forall fun a => ?_) ((integrable_one_add_norm (by simp)).const_mul C)
      (.of_forall fun a => (cc.comp (continuous_const.prodMk continuous_id)).mul continuous_const))
    rw [norm_mul, ps_nrm, mul_one, Real.rpow_neg (by positivity), Real.rpow_natCast]
    simpa [schwartzProdSlice_apply, cS_ap] using hC a z
  have fi : Integrable f := i1.integral_prod_right.const_mul _
  have fi' : Integrable (ft false f) := (schwartzProdSlice x (cS Φ')).integrable.congr (.of_forall fun y => by
    rw [key, schwartzProdSlice_apply, cS_ap, e'])
  rw [pY]
  simp only [← key]
  rw [integral_mul_ps_eq_inv_mul_ft]
  erw [fourier_inversion_of_integrable false fc fi fi']
  rfl
theorem stA (hw : IwasawaMeasureFormula) (hB : WhB) (hI : GaugeIntegrability₂) (hT : GodementTranslationProperty) (hD : Dual) : StA := stA_of fk hw hB hI hT hD
end ArchimedeanWhittakerTheory.GodementSections.EuclideanFourierIntegrals
