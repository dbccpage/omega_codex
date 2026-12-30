import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.ExponentRemoval
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.LaurentExpansion.DeterminantUnit

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical Topology
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.IwahoriForms GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.AdelicAnalysis

namespace GeneralLinearForms.Proofs₂.L_k37

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

theorem singleEntryDiagonal_mul (hm : St_mat) (i : ℕ) (s t : (v.adicCompletion k)ˣ) : (ai n i (s * t) : GL (Fin n) (v.adicCompletion k)) = ai n i s * ai n i t := by
  unfold ai
  rw [← ((hm (v.adicCompletion k) n).dg).1]
  congr 1
  funext j
  simp only [Pi.mul_apply]
  split_ifs <;> simp

theorem ai_mem_Kl_of_norm_sub_one_le (hc : St_cmp) (i : ℕ) (z : (v.adicCompletion k)ˣ) (t : v.adicCompletion k) (h1 : ‖z.val‖ = 1) (h2 : ‖z.val - 1‖ ≤ ‖t‖) : ai n i z ∈ PrincipalCongruenceSubgroup₉ v n t := by
  refine ⟨GeneralLinearForms.Proofs₂.TorusLaurentExpansion.diagonal_mem_maximalCompact hc v _ fun j => by split_ifs <;> simp [h1], fun a b => ?_⟩
  have e : (ai n i z : GL (Fin n) (v.adicCompletion k)).val = diagonal fun j : Fin n => ((if j.val = i then z else 1 : (v.adicCompletion k)ˣ) : v.adicCompletion k) := rfl
  rw [e, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases hab : a = b
  · simp only [hab, if_true]
    split_ifs
    · exact h2
    · simp
  · simp [hab]

theorem ne0 {x : v.adicCompletion k} (h : ‖x‖ = 1) : x ≠ 0 := by
  intro h0; rw [h0, norm_zero] at h; exact zero_ne_one h

def Mid (F : GL (Fin n) (v.adicCompletion k) → ℂ) : Prop := ∀ g, ∃ t : v.adicCompletion k, t ≠ 0 ∧ ∀ κ ∈ PrincipalCongruenceSubgroup₉ v n t, ∀ x, F (x * κ * g) = F (x * g)

theorem integrableOn_unitMean_integrand (hlc : AdicCompletionProperMeasure) (hc : St_cmp) (hm : St_mat) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] {F : GL (Fin n) (v.adicCompletion k) → ℂ} (hF : Mid F)
    (i : ℕ) (τ : (v.adicCompletion k)ˣ) (g : GL (Fin n) (v.adicCompletion k)) :
    IntegrableOn (fun x : v.adicCompletion k => if hx : x = 0 then 0 else F (ai n i (τ * Units.mk0 x hx) * g)) {x | ‖x‖ = 1} μ := by
  have := (hlc k v).1
  have hK : IsCompact {x : v.adicCompletion k | ‖x‖ = 1} := by
    have : {x : v.adicCompletion k | ‖x‖ = 1} = Metric.sphere 0 1 := by ext x; simp
    rw [this]; exact isCompact_sphere _ _
  refine ContinuousOn.integrableOn_compact hK fun x₀ hx₀ => ?_
  obtain ⟨t, ht, hl⟩ := hF g
  have hn₀ : ‖x₀‖ = 1 := hx₀
  have h0 : x₀ ≠ 0 := ne0 hn₀
  refine (continuousWithinAt_const (b := F (ai n i (τ * Units.mk0 x₀ h0) * g))).congr_of_eventuallyEq ?_ (by simp [h0])
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds x₀ (norm_pos_iff.2 ht)), self_mem_nhdsWithin] with x hx hx1
  have hx0 : x ≠ 0 := ne0 hx1
  rw [dif_neg hx0]
  have e : τ * Units.mk0 x hx0 = τ * Units.mk0 x₀ h0 * ((Units.mk0 x₀ h0)⁻¹ * Units.mk0 x hx0) := by
    rw [mul_assoc, mul_inv_cancel_left]
  rw [e, singleEntryDiagonal_mul hm]
  refine hl _ (ai_mem_Kl_of_norm_sub_one_le hc i _ t ?_ ?_) _
  · simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0, norm_mul, norm_inv]
    rw [hx1, hn₀]; simp
  · simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
    have : x₀⁻¹ * x - 1 = x₀⁻¹ * (x - x₀) := by field_simp
    rw [this, norm_mul, norm_inv, hn₀, inv_one, one_mul]
    simpa [dist_eq_norm] using hx

theorem sum_mul_unitMean_eq_zero (hlc : AdicCompletionProperMeasure) (hc : St_cmp) (hm : St_mat) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] {F : GL (Fin n) (v.adicCompletion k) → ℂ} (hF : Mid F)
    (ϖ : (v.adicCompletion k)ˣ) (i : ℕ) {ι : Type} (s : Finset ι) (c : ι → ℂ) (gs : ι → GL (Fin n) (v.adicCompletion k)) (j : ℕ)
    (h : ∀ u : (v.adicCompletion k)ˣ, ‖u.val‖ = 1 → ∑ a ∈ s, c a * F (ai n i (ϖ ^ j * u) * gs a) = 0) : ∑ a ∈ s, c a * ak v μ ϖ i F (gs a) j = 0 := by
  unfold ak
  simp only [← mul_div_assoc, ← Finset.sum_div, ← integral_const_mul]
  rw [← integral_finsetSum _ fun a _ => (integrableOn_unitMean_integrand hlc hc hm μ hF i (ϖ ^ j) (gs a)).const_mul (c a)]
  have hms : MeasurableSet {x : v.adicCompletion k | ‖x‖ = 1} := measurableSet_eq_fun continuous_norm.measurable measurable_const
  rw [setIntegral_congr_fun (g := fun _ => (0 : ℂ)) hms fun x hx => ?_]
  · simp
  · have hx0 : x ≠ 0 := ne0 hx
    simp only [dif_neg hx0]
    exact h (Units.mk0 x hx0) hx

theorem unitMean_ai_mul_eq_succ (hm : St_mat) (μ : Measure (v.adicCompletion k)) (F : GL (Fin n) (v.adicCompletion k) → ℂ)
    (ϖ : (v.adicCompletion k)ˣ) (i : ℕ) (g : GL (Fin n) (v.adicCompletion k)) (j : ℕ) : ak v μ ϖ i F (ai n i ϖ * g) j = ak v μ ϖ i F g (j + 1) := by
  unfold ak
  congr 2
  funext x
  split_ifs with hx
  · rfl
  · rw [← mul_assoc, ← singleEntryDiagonal_mul hm]
    congr 3
    rw [pow_succ, mul_right_comm]

theorem unitMean_unit_mul (hlc : AdicCompletionProperMeasure) (hm : St_mat) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (F : GL (Fin n) (v.adicCompletion k) → ℂ)
    (ϖ : (v.adicCompletion k)ˣ) (i : ℕ) (u₀ : (v.adicCompletion k)ˣ) (hu : ‖u₀.val‖ = 1) (g : GL (Fin n) (v.adicCompletion k)) (j : ℕ) :
    ak v μ ϖ i F (ai n i u₀ * g) j = ak v μ ϖ i F g j := by
  unfold ak
  congr 1
  have hmp : MeasurePreserving (fun x : v.adicCompletion k => u₀.val * x) μ μ := by
    refine ⟨(continuous_const.mul continuous_id).measurable, ?_⟩
    rw [((hlc k v).2.2 μ inferInstance).2.1 u₀.val u₀.ne_zero, hu]; simp
  have hemb : MeasurableEmbedding (fun x : v.adicCompletion k => u₀.val * x) := (Homeomorph.mulLeft₀ u₀.val u₀.ne_zero).measurableEmbedding
  have := hmp.setIntegral_preimage_emb hemb (fun x : v.adicCompletion k => if hx : x = 0 then 0 else F (ai n i (ϖ ^ j * Units.mk0 x hx) * g)) {x | ‖x‖ = 1}
  rw [← this]
  have hpre : (fun x : v.adicCompletion k => u₀.val * x) ⁻¹' {x | ‖x‖ = 1} = {x | ‖x‖ = 1} := by
    ext x; simp [hu]
  rw [hpre]
  congr 1
  funext x
  by_cases hx : x = 0
  · simp [hx]
  · have hx' : u₀.val * x ≠ 0 := mul_ne_zero u₀.ne_zero hx
    rw [dif_neg hx, dif_neg hx', ← mul_assoc, ← singleEntryDiagonal_mul hm]
    congr 3
    apply Units.ext
    simp only [Units.val_mul, Units.val_mk0]
    ring

end GeneralLinearForms.Proofs₂.L_k37
