import Gln.AutomorphicForms.GeneralLinear.Proofs.IwahoriForms.PrincipalSeriesZeta.InnerIntegral

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.PrincipalSeriesZetaIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ClassAdmissibility GeneralLinearForms.LocalZetaFunction GeneralLinearForms.IwahoriForms GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}
variable {μ : Measure (v.adicCompletion k)} [μ.IsAddHaarMeasure] [ProperSpace (v.adicCompletion k)]
variable {χ : v.adicCompletion k → ℂ} {α : List ℂ} {R : ℝ} {s : ℂ} {a : ℕ → ℂ} {V : ℂ}

def GG (χ : v.adicCompletion k → ℂ) (f : GL (Fin n) (v.adicCompletion k) → ℂ) (R : ℝ) (s : ℂ) (x : (Tri n → v.adicCompletion k) × GL (Fin n) (v.adicCompletion k)) : ℂ :=
  PrincipalSeriesZetaIntegrand χ f R s (of.symm (tri x.1 * x.2.val)) * ((∏ i : Fin n, ‖x.1 (dgT i)‖ ^ i.val : ℝ) : ℂ)

theorem measurable_jointIntegrand (hχ : Measurable χ) {f : GL (Fin n) (v.adicCompletion k) → ℂ} (hf : Measurable (ex0 f)) (R : ℝ) (s : ℂ) : Measurable (GG χ f R s) := by
  unfold GG
  refine ((meas_Hs hχ hf R s).comp meas_map).mul (Complex.measurable_ofReal.comp ?_)
  exact Finset.measurable_prod _ fun i _ => (((measurable_pi_apply _).comp measurable_fst).norm).pow_const _

theorem joint (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) {ρ : ℝ} (hχ : Chr χ ρ) (h1 : ∀ x, ‖χ x‖ = 1) (hχm : Measurable χ) {f : GL (Fin n) (v.adicCompletion k) → ℂ} (hf : Ind (chU v α) f)
    (hfm : Measurable (ex0 f)) {ν : Measure (GL (Fin n) (v.adicCompletion k))} (hν : IsHaarProbabilityOn (KO v n) ν) (hdet : ∀ κ ∈ KO v n, ‖κ.val.det‖ = 1) {B : ℝ} (hB : ∀ κ ∈ KO v n, ‖f κ‖ ≤ B)
    (R0 : 0 ≤ R) (D : Dat μ χ α R s a V) : Integrable (GG χ f R s) ((Measure.pi fun _ => μ).prod ν) := by
  haveI := hν.prob
  have hm := measurable_jointIntegrand hχm hfm R s
  have hfac : ∀ κ ∈ KO v n, (fun b => GG χ f R s (b, κ)) = fun b => f κ * ∏ p, ph χ α R s κ p (b p) := fun κ hκ => funext fun b => fac Bs C hχ hf hκ (hdet κ hκ) R0 s b
  rw [integrable_prod_iff' hm.aestronglyMeasurable]
  constructor
  · filter_upwards [hν.ae] with κ hκ
    rw [hfac κ hκ]
    exact (in_int D κ).const_mul _
  · have hm' : Measurable (fun z : GL (Fin n) (v.adicCompletion k) × (Tri n → v.adicCompletion k) => ‖GG χ f R s (z.2, z.1)‖) := (hm.comp measurable_swap).norm
    refine Integrable.of_bound (hm'.aestronglyMeasurable.integral_prod_right' (μ := ν) (ν := Measure.pi fun _ => μ)) (B * ∫ b : Tri n → v.adicCompletion k, ‖∏ p, ph χ α R s 1 p (b p)‖ ∂(Measure.pi fun _ => μ)) ?_
    filter_upwards [hν.ae] with κ hκ
    have e : (fun b => ‖GG χ f R s (b, κ)‖) = fun b => ‖f κ‖ * ‖∏ p, ph χ α R s (1 : GL (Fin n) (v.adicCompletion k)) p (b p)‖ := by
      funext b
      rw [congrFun (hfac κ hκ) b, norm_mul, norm_prod, norm_prod]
      congr 1
      exact Finset.prod_congr rfl fun p _ => norm_entryIntegrand_eq_norm_one h1 _ _ _ _ _ _
    rw [e, integral_const_mul, norm_mul, norm_norm]
    have i0 : 0 ≤ ∫ b : Tri n → v.adicCompletion k, ‖∏ p, ph χ α R s (1 : GL (Fin n) (v.adicCompletion k)) p (b p)‖ ∂(Measure.pi fun _ => μ) := integral_nonneg fun _ => norm_nonneg _
    rw [Real.norm_of_nonneg i0]
    exact mul_le_mul_of_nonneg_right (hB κ hκ) i0

theorem joint_val (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) {ρ : ℝ} (hχ : Chr χ ρ) {f : GL (Fin n) (v.adicCompletion k) → ℂ} (hf : Ind (chU v α) f)
    {ν : Measure (GL (Fin n) (v.adicCompletion k))} (hν : IsHaarProbabilityOn (KO v n) ν) (hdet : ∀ κ ∈ KO v n, ‖κ.val.det‖ = 1)
    (R0 : 0 ≤ R) (D : Dat μ χ α R s a V) (hi : Integrable (GG χ f R s) ((Measure.pi fun _ => μ).prod ν)) (hu : ∀ κ ∈ KO v n, κ ∈ SR χ R n → (∀ i, ‖κ.val i i‖ = 1) ∧ f κ = f 1) :
    ∫ x, GG χ f R s x ∂((Measure.pi fun _ => μ).prod ν) = f 1 * ((∏ i : Fin n, a i.val) * ∏ p : Tri n, (if p.1.1 = p.1.2 then 1 else V)) * ∫ κ, (SR χ R n).indicator (fun _ => (1 : ℂ)) κ ∂ν := by
  haveI := hν.prob
  rw [integral_prod_symm _ hi, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hν.ae] with κ hκ
  have : (fun b => GG χ f R s (b, κ)) = fun b => f κ * ∏ p, ph χ α R s κ p (b p) := funext fun b => fac Bs C hχ hf hκ (hdet κ hκ) R0 s b
  show ∫ b, GG χ f R s (b, κ) ∂_ = _
  rw [this, integral_const_mul, in_val D κ fun h => (hu κ hκ h).1]
  by_cases h : κ ∈ SR χ R n
  · rw [if_pos h, Set.indicator_of_mem h, (hu κ hκ h).2, mul_one]
  · rw [if_neg h, Set.indicator_of_notMem h]; simp

end GeneralLinearForms.Proofs₂.PrincipalSeriesZetaIntegral
