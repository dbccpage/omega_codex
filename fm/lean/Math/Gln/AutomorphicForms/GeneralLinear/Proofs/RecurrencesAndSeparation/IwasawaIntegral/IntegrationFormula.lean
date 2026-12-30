import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.IwasawaIntegral.ZetaIntegrand

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.LocalIwasawaIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.LocalZetaFunction GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_kl GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_loc GeneralLinearForms.Proofs₂.SchwartzBruhatInvariance GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_avg GeneralLinearForms.Proofs₂.WhittakerZetaIntegral₂ GeneralLinearForms.Proofs₂.ClassAdmissibilityAction

variable {k : Type} [Field k] [NumberField k] {n : ℕ} {v : Pl k}

theorem measurable_triangular_mul [ProperSpace (v.adicCompletion k)] : Measurable fun p : (Tri n → v.adicCompletion k) × GL (Fin n) (v.adicCompletion k) => (of.symm (tri p.1 * p.2.val) : Mx n (v.adicCompletion k)) := by
  refine measurable_pi_iff.2 fun a => measurable_pi_iff.2 fun c => ?_
  show Measurable fun p : (Tri n → v.adicCompletion k) × GL (Fin n) (v.adicCompletion k) => (tri p.1 * p.2.val) a c
  simp only [Matrix.mul_apply]
  refine Finset.measurable_sum _ fun d _ => Measurable.mul ?_ ?_
  · simp only [tri, of_apply]
    split_ifs
    · exact (measurable_pi_apply _).comp measurable_fst
    · exact measurable_const
  · have c1 : Continuous fun y : GL (Fin n) (v.adicCompletion k) => y.val d c := Units.continuous_val.matrix_elem d c
    exact c1.measurable.comp measurable_snd

theorem iwasawa_integration_formula₂ [ProperSpace (v.adicCompletion k)] (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (ν : Measure (GL (Fin n) (v.adicCompletion k))) (hν : IsHaarProbabilityOn (KO v n) ν) {c : ℝ}
    (hmap : (((Measure.pi fun _ : Tri n => μ).withDensity fun b => ENNReal.ofReal (∏ i : Fin n, ‖b (dgT i)‖ ^ i.val)).prod ν).map (fun x => of.symm (tri x.1 * x.2.val)) = ENNReal.ofReal c • muM μ n n) (c0 : 0 < c)
    {G : Mx n (v.adicCompletion k) → ℂ} (mG : Measurable G) {B : ℝ} (bG : ∀ x, ‖G x‖ ≤ B) (iG : Integrable G (muM μ n n))
    (ε : GL (Fin n) (v.adicCompletion k) →₀ ℂ) (εs : ∀ y ∈ ε.support, y ∈ KO v n) (ε1 : ∀ (F : GL (Fin n) (v.adicCompletion k) → ℂ) g, (∀ y ∈ KO v n, F (g * y) = F g) → act ε F g = F g)
    (hK : ∀ b : Tri n → v.adicCompletion k, ∀ κ ∈ KO v n, ∀ g, act ε (fun κ => G (of.symm (tri b * κ.val))) (g * κ) = act ε (fun κ => G (of.symm (tri b * κ.val))) g) :
    (c : ℂ) * ∫ x, G x ∂muM μ n n = ∫ b, (∏ i : Fin n, ‖b (dgT i)‖ ^ i.val : ℝ) • ∑ y ∈ ε.support, ε y * G (of.symm (tri b * y.val)) ∂(Measure.pi fun _ : Tri n => μ) := by
  have := hν.prob
  have h1 := integral_map (μ := ((Measure.pi fun _ : Tri n => μ).withDensity fun b => ENNReal.ofReal (∏ i : Fin n, ‖b (dgT i)‖ ^ i.val)).prod ν) (measurable_triangular_mul (n := n) (v := v)).aemeasurable (f := G) mG.aestronglyMeasurable
  have hint : Integrable (fun p : (Tri n → v.adicCompletion k) × GL (Fin n) (v.adicCompletion k) => G (of.symm (tri p.1 * p.2.val))) (((Measure.pi fun _ : Tri n => μ).withDensity fun b => ENNReal.ofReal (∏ i : Fin n, ‖b (dgT i)‖ ^ i.val)).prod ν) :=
    (integrable_map_measure mG.aestronglyMeasurable (measurable_triangular_mul (n := n) (v := v)).aemeasurable).1 (by rw [hmap]; exact iG.smul_measure ENNReal.ofReal_ne_top)
  rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal c0.le, integral_prod _ hint] at h1
  have h4 : ∀ b : Tri n → v.adicCompletion k, ∫ κ, G (of.symm (tri b * κ.val)) ∂ν = ∑ y ∈ ε.support, ε y * G (of.symm (tri b * y.val)) := fun b => by
    have ib : Integrable (fun κ : GL (Fin n) (v.adicCompletion k) => G (of.symm (tri b * κ.val))) ν :=
      Integrable.of_bound (mG.comp ((measurable_triangular_mul (n := n) (v := v)).comp measurable_prodMk_left)).aestronglyMeasurable B (.of_forall fun κ => bG _)
    rw [nu_avg ν (KO v n) hν.ae (fun κ hκ => (hν.inv κ hκ).2) ε εs ε1 _ ib (hK b)]
    unfold act Finsupp.sum
    simp only [one_mul]
  simp only [h4] at h1
  have mρ : Measurable fun b : Tri n → v.adicCompletion k => ENNReal.ofReal (∏ i : Fin n, ‖b (dgT i)‖ ^ i.val) :=
    ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun i _ => ((measurable_pi_apply _).norm).pow_const _)
  rw [integral_withDensity_eq_integral_toReal_smul mρ (.of_forall fun b => ENNReal.ofReal_lt_top)] at h1
  rw [← Complex.real_smul, h1]
  refine integral_congr_ae (.of_forall fun b => ?_)
  beta_reduce
  rw [ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ => pow_nonneg (norm_nonneg _) _)]

end GeneralLinearForms.Proofs₂.LocalIwasawaIntegral
