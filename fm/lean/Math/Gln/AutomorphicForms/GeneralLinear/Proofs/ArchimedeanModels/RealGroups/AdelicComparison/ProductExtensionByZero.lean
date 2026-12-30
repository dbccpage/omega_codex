import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.AdelicComparison.MeasureExtensionality
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.AdelicComparison.EnumerationOfPlaces

open NumberField Filter Complex Matrix MeasureTheory Set RamanujanSelberg
open scoped Classical ComplexConjugate ENNReal NNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdelicComparisonZetaIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanParameters
open GeneralLinearForms.GodementJacquet.MatrixIwasawaIntegration (e emb me range_e)
open GeneralLinearForms.Proofs₂.GeneralLinearHaarMeasure₂ (f fm rho nu ex_val smul_ex w w_nn)

theorem abs_int {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {E : X → Y} (hE : MeasurableEmbedding E) (ρ0 : Measure Y) {d : Y → ℝ≥0} (hd : Measurable d)
    (N : Measure X) (hN : N.map E = (ρ0.withDensity fun y => (d y : ℝ≥0∞)).restrict (range E)) (G : Y → ℂ) (hG : ∀ y ∉ range E, G y = 0) :
    (Integrable (G ∘ E) N ↔ Integrable (fun y => d y • G y) ρ0) ∧ ∫ x, G (E x) ∂N = ∫ y, d y • G y ∂ρ0 := by
  have hi : (range E).indicator G = G := by
    funext y
    by_cases hy : y ∈ range E
    · exact indicator_of_mem hy _
    · rw [indicator_of_notMem hy, hG y hy]
  constructor
  · rw [← hE.integrable_map_iff, hN, ← integrable_withDensity_iff_integrable_smul hd]
    show IntegrableOn G (range E) _ ↔ _
    rw [← integrable_indicator_iff hE.measurableSet_range, hi]
  · rw [← hE.integral_map, hN, ← integral_indicator hE.measurableSet_range, hi, integral_withDensity_eq_integral_smul hd]

variable {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] {ι : Type} [Fintype ι] {n : ℕ}

theorem map_nu' (μ : Measure 𝕜) : (nu μ).map e = (rho (n := n) μ).restrict (range e) := by
  rw [nu, me.map_comap]

theorem extendByZero_of_notMem_range (F : GL (Fin n) 𝕜 → ℂ) (x : Mx n 𝕜) (hx : x ∉ range (e : GL (Fin n) 𝕜 → Mx n 𝕜)) : ex0 F x = 0 := by
  rw [range_e] at hx
  exact dif_neg hx

theorem one_int (μ : Measure 𝕜) (F : GL (Fin n) 𝕜 → ℂ) : (IGc μ F ↔ Integrable F (nu μ)) ∧ GeneralLinearIntegral μ F = ∫ x, F x ∂nu μ := by
  have h := abs_int me (muM μ n n) fm (nu μ) (map_nu' μ) (ex0 F) (extendByZero_of_notMem_range F)
  rw [smul_ex, ex_val] at h
  refine ⟨h.1.symm, ?_⟩
  have e2 : ∀ x, ex0 F (e x) = F x := fun x => congrFun (ex_val F) x
  simp only [e2] at h
  exact h.2.symm

theorem nu_eq (μ : Measure 𝕜) (ν : Measure (GL (Fin n) 𝕜)) (h : ∀ F : GL (Fin n) 𝕜 → ℂ, (IGc μ F ↔ Integrable F ν) ∧ GeneralLinearIntegral μ F = ∫ x, F x ∂ν) : ν = nu μ :=
  meas_eq _ _ fun F => ⟨(h F).1.symm.trans (one_int μ F).1, (h F).2.symm.trans (one_int μ F).2⟩

def GG (F : (ι → GL (Fin n) 𝕜) → ℂ) (X : ι → Mx n 𝕜) : ℂ := if h : ∀ i, IsUnit (of (X i)) then F fun i => (h i).unit else 0

def EE' (o : ι → GL (Fin n) 𝕜) : ι → Mx n 𝕜 := Pi.map (fun _ => e) o

theorem measurableEmbedding_EE : MeasurableEmbedding (EE' : (ι → GL (Fin n) 𝕜) → ι → Mx n 𝕜) :=
  (Topology.IsOpenEmbedding.piMap fun _ : ι => emb).measurableEmbedding

theorem range_EE_eq_pi : range (EE' : (ι → GL (Fin n) 𝕜) → ι → Mx n 𝕜) = univ.pi fun _ => range e := range_piMap _

theorem GG_comp_EE (F : (ι → GL (Fin n) 𝕜) → ℂ) : GG F ∘ EE' = F := by
  funext o
  have h : ∀ i, IsUnit (of (EE' o i)) := fun i => (o i).isUnit
  simp only [Function.comp, GG, dif_pos h]
  congr 1
  funext i
  exact Units.ext rfl

theorem off_set_aux (F : (ι → GL (Fin n) 𝕜) → ℂ) (X : ι → Mx n 𝕜) (hX : X ∉ range (EE' : (ι → GL (Fin n) 𝕜) → ι → Mx n 𝕜)) : GG F X = 0 := by
  rw [range_EE_eq_pi, range_e] at hX
  exact dif_neg fun h => hX fun i _ => h i

theorem map_pi (μ : Measure 𝕜) [SigmaFinite μ] :
    (Measure.pi fun _ : ι => nu (n := n) μ).map EE' = ((Measure.pi fun _ : ι => muM μ n n).withDensity fun X => ((∏ i, f (X i) : ℝ≥0) : ℝ≥0∞)).restrict (range EE') := by
  have s1 : SigmaFinite (muM μ n n) := by unfold muM; infer_instance
  have s2 : SigmaFinite (rho (n := n) μ) := SigmaFinite.withDensity f
  have s3 : ∀ _ : ι, SigmaFinite ((nu (n := n) μ).map e) := fun _ => by rw [map_nu']; infer_instance
  have h := Measure.pi_map_pi (μ := fun _ : ι => nu (n := n) μ) (f := fun _ => e) (hμ := s3) (fun _ => me.measurable.aemeasurable)
  rw [range_EE_eq_pi, ← pi_wd (muM μ n n) f fm, Measure.restrict_pi_pi]
  simp only [map_nu'] at h
  exact h

theorem prod_int (μ : Measure 𝕜) [SigmaFinite μ] (F : (ι → GL (Fin n) 𝕜) → ℂ) :
    (Integrable F (Measure.pi fun _ : ι => nu μ) ↔ Integrable (fun X : ι → Mx n 𝕜 => GG F X / ∏ i, (md (of (X i)).det : ℂ) ^ n) (Measure.pi fun _ : ι => muM μ n n)) ∧
    ∫ o, F o ∂(Measure.pi fun _ : ι => nu μ) = ∫ X : ι → Mx n 𝕜, GG F X / ∏ i, (md (of (X i)).det : ℂ) ^ n ∂(Measure.pi fun _ : ι => muM μ n n) := by
  have hd : Measurable fun X : ι → Mx n 𝕜 => ∏ i, f (X i) := Finset.measurable_prod _ fun i _ => fm.comp (measurable_pi_apply i)
  have h := abs_int measurableEmbedding_EE (Measure.pi fun _ : ι => muM μ n n) hd (Measure.pi fun _ : ι => nu μ) (map_pi μ) (GG F) (off_set_aux F)
  have e1 : (fun X : ι → Mx n 𝕜 => (∏ i, f (X i)) • GG F X) = fun X => GG F X / ∏ i, (md (of (X i)).det : ℂ) ^ n := by
    funext X
    rw [NNReal.smul_def, Complex.real_smul, div_eq_inv_mul, NNReal.coe_prod, Complex.ofReal_prod, ← Finset.prod_inv_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [f, Real.coe_toNNReal _ (w_nn _), w]
    push_cast
    rw [inv_pow]
  have e2 : ∀ o, GG F (EE' o) = F o := fun o => congrFun (GG_comp_EE F) o
  rw [e1, GG_comp_EE] at h
  simp only [e2] at h
  exact h

end GeneralLinearForms.Proofs₂.AdelicComparisonZetaIntegral
