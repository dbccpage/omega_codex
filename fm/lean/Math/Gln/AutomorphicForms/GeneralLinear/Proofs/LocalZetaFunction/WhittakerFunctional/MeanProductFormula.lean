import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.WhittakerFunctional.InvariantMeanUniqueness
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.ModuliAndShifts

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnipotentMeanProductFormula
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet GeneralLinearForms.EisensteinSums GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.LocalZetaFunction GeneralLinearForms.WhittakerRays
open GeneralLinearForms.Proofs₂.BigCellSupportInduction
open GeneralLinearForms.Proofs₂.MirabolicExpansionPart1 (uni_apply blk_apply uni_add)

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {i : ℕ} {r : ℤ}
variable [ProperSpace (v.adicCompletion k)] [SecondCountableTopology (v.adicCompletion k)] [SecondCountableTopology (GL (Fin i) (v.adicCompletion k))]
variable (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure]
variable {J : Subgroup (GL (Fin (i + 1)) (v.adicCompletion k))} {J' : Subgroup (GL (Fin i) (v.adicCompletion k))} {ν' : Measure (GL (Fin i) (v.adicCompletion k))}

def lam (r : ℤ) : Measure (Blk (i + 1) 1 → v.adicCompletion k) := (Measure.pi fun _ => μ).restrict (Lam v i r)

theorem lam_fin (hq : 2 ≤ q v) : IsFiniteMeasure (lam (i := i) μ r) := ⟨by rw [lam, Measure.restrict_apply_univ]; exact (Lam_vol μ hq).2⟩

def ph (z : GL (Fin i) (v.adicCompletion k) × (Blk (i + 1) 1 → v.adicCompletion k)) : GL (Fin (i + 1)) (v.adicCompletion k) := uni z.2 * io z.1

theorem continuous_productParam : Continuous (ph (v := v) (i := i)) :=
  (GeneralLinearForms.Proofs₂.MirabolicExpansionPart1.cont_uni.comp continuous_snd).mul (continuous_blockEmbedding₄.comp continuous_fst)

theorem ae_productParam_mem (hq : 2 ≤ q v) (hJ : IsNr v r J) (hJ' : IsNr v r J') (hν' : IsHaarProbabilityOn J' ν') : ∀ᵐ z ∂ν'.prod (lam μ r), ph z ∈ J := by
  have := lam_fin (i := i) (r := r) μ hq
  have h2 : ∀ᵐ x ∂lam (i := i) μ r, x ∈ Lam v i r := ae_restrict_mem Lam_meas
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hν'.ae, Measure.quasiMeasurePreserving_snd.ae h2] with z h1 h2
  exact J.mul_mem ((uni_mem hq hJ _).2 h2) (lowerEmbedding_mem_boundedUnipotent hq hJ hJ' h1)

theorem integrable_comp_productParam (hq : 2 ≤ q v) (hJ : IsNr v r J) (hJ' : IsNr v r J') (hν' : IsHaarProbabilityOn J' ν') (hc : IsCompact (J : Set (GL (Fin (i + 1)) (v.adicCompletion k))))
    {f : GL (Fin (i + 1)) (v.adicCompletion k) → ℂ} (hf : Continuous f) : Integrable (fun z => f (ph z)) (ν'.prod (lam μ r)) := by
  have := lam_fin (i := i) (r := r) μ hq
  have := hν'.prob
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.of_bound (hf.comp continuous_productParam).aestronglyMeasurable C ((ae_productParam_mem μ hq hJ hJ' hν').mono fun z hz => hC _ hz)

theorem integral_productParam_eq_iterated (hq : 2 ≤ q v) (hJ : IsNr v r J) (hJ' : IsNr v r J') (hν' : IsHaarProbabilityOn J' ν') (hc : IsCompact (J : Set (GL (Fin (i + 1)) (v.adicCompletion k))))
    {f : GL (Fin (i + 1)) (v.adicCompletion k) → ℂ} (hf : Continuous f) :
    ∫ z, f (ph z) ∂ν'.prod (lam μ r) = ∫ y', ∫ x, f (uni x * io y') ∂lam μ r ∂ν' := by
  have := lam_fin (i := i) (r := r) μ hq
  have := hν'.prob
  exact integral_prod _ (integrable_comp_productParam μ hq hJ hJ' hν' hc hf)

theorem integral_productParam_mul_right (hm : St_mat) (hq : 2 ≤ q v) (hJ : IsNr v r J) (hJ' : IsNr v r J') (hν' : IsHaarProbabilityOn J' ν') (hc : IsCompact (J : Set (GL (Fin (i + 1)) (v.adicCompletion k))))
    {y : GL (Fin (i + 1)) (v.adicCompletion k)} (hy : y ∈ J) {f : GL (Fin (i + 1)) (v.adicCompletion k) → ℂ} (hf : Continuous f) :
    ∫ z, f (ph z * y) ∂ν'.prod (lam μ r) = ∫ z, f (ph z) ∂ν'.prod (lam μ r) := by
  rw [integral_productParam_eq_iterated μ hq hJ hJ' hν' hc hf, integral_productParam_eq_iterated μ hq hJ hJ' hν' hc (f := fun g => f (g * y)) (hf.comp (continuous_id.mul continuous_const))]
  obtain ⟨y₀, hy₀, x₀, hx₀, rfl⟩ := dec_mem hm hJ hJ' hy
  rw [← nu_right hν' hy₀ (fun y' => ∫ x, f (uni x * io y') ∂lam μ r)]
  refine integral_congr_ae (hν'.ae.mono fun y' hy' => ?_)
  have e : ∀ x, uni x * io y' * (io y₀ * uni x₀) = uni (BigCellSupportInduction.sh (y' * y₀)⁻¹ x₀ + x) * io (y' * y₀) := fun x => by
    rw [mul_assoc, ← mul_assoc (io y'), ← lowerEmbedding_mul, io_mul_uni_eq_uni_sh_mul_io, ← mul_assoc, ← uni_add, add_comm x]
  have hz : uni (BigCellSupportInduction.sh (y' * y₀)⁻¹ x₀) ∈ J := by
    have h1 := lowerEmbedding_mem_boundedUnipotent hq hJ hJ' (J'.mul_mem hy' hy₀)
    have : uni (BigCellSupportInduction.sh (y' * y₀)⁻¹ x₀) = io (y' * y₀) * uni x₀ * (io (y' * y₀))⁻¹ := by rw [io_mul_uni_eq_uni_sh_mul_io, mul_inv_cancel_right]
    rw [this]; exact J.mul_mem (J.mul_mem h1 hx₀) (J.inv_mem h1)
  simp only [e]
  refine tr μ (fun x => ?_) (fun x => f (uni x * io (y' * y₀)))
  show (∀ p, _) ↔ (∀ p, _)
  rw [← uni_mem hq hJ, ← uni_mem hq hJ, uni_add, J.mul_mem_cancel_left hz]

theorem fin [SecondCountableTopology (GL (Fin (i + 1)) (v.adicCompletion k))] (hm : St_mat) (hq : 2 ≤ q v) (hJ : IsNr v r J) (hJ' : IsNr v r J') (hν' : IsHaarProbabilityOn J' ν')
    (hc : IsCompact (J : Set (GL (Fin (i + 1)) (v.adicCompletion k)))) {ν : Measure (GL (Fin (i + 1)) (v.adicCompletion k))} (hν : IsHaarProbabilityOn J ν) :
    ∃ V : ℝ, 0 < V ∧ ∀ θ : GL (Fin (i + 1)) (v.adicCompletion k) → ℂ, Continuous θ →
  ∫ y, θ y ∂ν = V⁻¹ * ∫ y', (∫ x : Blk (i + 1) 1 → v.adicCompletion k, (if ∀ p, ‖x p‖ ≤ (q v : ℝ) ^ (r * (p.1.2.val : ℤ)) then θ (uni x * ((wb i 1)⁻¹ * bl y' 1 * wb i 1)) else 0) ∂Measure.pi fun _ => μ) ∂ν' := by
  have := lam_fin (i := i) (r := r) μ hq
  have := hν'.prob
  have hV := Lam_vol (i := i) (r := r) μ hq
  refine ⟨((Measure.pi fun _ => μ) (Lam v i r)).toReal, ENNReal.toReal_pos hV.1 hV.2.ne, fun θ hθ => ?_⟩
  have h1 := uniq hν hc (ν'.prod (lam μ r)) continuous_productParam (ae_productParam_mem μ hq hJ hJ' hν') (fun y hy f hf => integral_productParam_mul_right μ hm hq hJ hJ' hν' hc hy hf) hθ
  have h2 : (ν'.prod (lam (i := i) μ r)).real Set.univ = ((Measure.pi fun _ => μ) (Lam v i r)).toReal := by
    rw [Measure.real, ← Set.univ_prod_univ, Measure.prod_prod, measure_univ, one_mul, lam, Measure.restrict_apply_univ]
  rw [h2, integral_productParam_eq_iterated μ hq hJ hJ' hν' hc hθ] at h1
  have h3 : ∀ y' : GL (Fin i) (v.adicCompletion k), (∫ x : Blk (i + 1) 1 → v.adicCompletion k, (if ∀ p, ‖x p‖ ≤ (q v : ℝ) ^ (r * (p.1.2.val : ℤ)) then θ (uni x * ((wb i 1)⁻¹ * bl y' 1 * wb i 1)) else 0) ∂Measure.pi fun _ => μ)
      = ∫ x, θ (uni x * io y') ∂lam μ r := fun y' => by
    rw [lam, ← integral_indicator Lam_meas]
    congr 1; funext x
    by_cases hx : x ∈ Lam v i r
    · rw [Set.indicator_of_mem hx]; exact if_pos hx
    · rw [Set.indicator_of_notMem hx]; exact if_neg hx
  simp only [h3]
  rw [← h1, Complex.ofReal_inv, inv_mul_cancel_left₀]
  exact_mod_cast (ENNReal.toReal_pos hV.1 hV.2.ne).ne'

theorem main : AdelicAnalysis.St_bas → ReductionTheory.St_mat → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → LocalZetaFunction.UnipotentSubgroupsCompact → AdelicAnalysis.St_cmp → NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.ZetaIntegrandIntegrable → LocalZetaFunction.St_mod → LocalZetaFunction.ModulusWithGivenComponent → LocalZetaFunction.LevelIffLocalLevel → LocalZetaFunction.St_nrP := by
  intro _ hm _ _ hE _ hq hlc _ _ _ _ k _ _ v i r μ _ J ν J' ν' hJ hν hJ' hν'
  have : ProperSpace (v.adicCompletion k) := (hlc k v).1
  have h0 : SecondCountableTopology (v.adicCompletion k) := secondCountable_of_proper
  have h1 : ∀ n, SecondCountableTopology (GL (Fin n) (v.adicCompletion k)) := fun n =>
    haveI : SecondCountableTopology (Matrix (Fin n) (Fin n) (v.adicCompletion k)) := inferInstanceAs (SecondCountableTopology (Fin n → Fin n → _))
    sc_units _
  have := h1 i
  have := h1 (i + 1)
  have hc : IsCompact (J : Set (GL (Fin (i + 1)) (v.adicCompletion k))) := by
    obtain ⟨J₀, hJ₀, hc₀⟩ := (hE k v (i + 1)).1 r
    have : J = J₀ := SetLike.ext fun y => (hJ y).trans (hJ₀ y).symm
    rwa [this]
  exact fin μ hm ((hq k).1 v) hJ hJ' hν' hc hν
end GeneralLinearForms.Proofs₂.UnipotentMeanProductFormula
