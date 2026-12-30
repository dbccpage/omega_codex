import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.InductiveStep.IntegrandInvariance

open Filter Complex Matrix MeasureTheory
open scoped Classical ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.KernelMeasurableIntegrable
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.Proofs₂.LastRowIntegrationFormula

variable {𝕜 : Type} [RCLike 𝕜] {m n r : ℕ}

theorem key [MeasurableSpace 𝕜] (μ : Measure 𝕜) (h : m + 1 ≤ n) (W : GL (Fin n) 𝕜 → ℂ) (W' : GL (Fin m) 𝕜 → ℂ) (W'' : GL (Fin (m + 1)) 𝕜 → ℂ)
    (hW : IsWhittakerTypeWithGauges 1 W) (U : Set (GL (Fin (m + 1)) 𝕜)) (S : Set (Fin m → 𝕜)) (cf : (Fin m → 𝕜) → GL (Fin (m + 1)) 𝕜 → ℂ)
    (mu : (Fin m → 𝕜) → GL (Fin (m + 1)) 𝕜 → GL (Fin m) 𝕜) (Φ : (Fin (m + 1) → 𝕜) → ℂ) (s : ℂ)
    (hcf0 : ∀ x ∉ S, ∀ η ∈ U, cf x η = 0)
    (hE : ∀ (a : GL (Fin m) 𝕜), ∀ η ∈ U, W'' (up m.le_succ a * η) = mp a.val.det (1 / 2) *
      ∫ x, cf x η * W' (a * mu x η) * ek (-((-1 : 𝕜) * ∑ i, ArchimedeanWhittaker.lastRow₃ a i * x i)) ∂Measure.pi fun _ => μ)
    (a : GL (Fin m) 𝕜) (y : Fin (m + 1) → 𝕜) (hy : y (Fin.last m) ≠ 0) (hU : eta y ∈ U) :
    SuccRankIntegrand h W W'' Φ s (up m.le_succ a * eta y) * mp a.val.det (-1) = Φ y * mp (y (Fin.last m)) (s - ((n : ℂ) - (m + 1 : ℕ)) / 2) *
      ∫ x in S, cf x (eta y) * archZetaIntegrand (Nat.le_of_succ_le h) (fun g => W (g * (col m x * up h (eta y)))) (fun g => W' (g * mu x (eta y))) s a
        ∂Measure.pi fun _ => μ := by
  have i1 : ∀ x, cf x (eta y) * archZetaIntegrand (Nat.le_of_succ_le h) (fun g => W (g * (col m x * up h (eta y)))) (fun g => W' (g * mu x (eta y))) s a =
      (cf x (eta y) * W' (a * mu x (eta y)) * ek (-((-1 : 𝕜) * ∑ i, ArchimedeanWhittaker.lastRow₃ a i * x i))) *
        (W (up (Nat.le_of_succ_le h) a * up h (eta y)) * mp a.val.det (s - ((n : ℂ) - m) / 2)) := by
    intro x
    unfold archZetaIntegrand
    simp only []
    rw [W_col (Nat.lt_of_succ_le h) W hW]
    have : -((-1 : 𝕜) * ∑ i, ArchimedeanWhittaker.lastRow₃ a i * x i) = ∑ i, ArchimedeanWhittaker.lastRow₃ a i * x i := by ring
    rw [this]; ring
  simp_rw [i1]
  rw [integral_mul_const, setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [hcf0 x hx _ hU]; simp)]
  unfold SuccRankIntegrand archZetaIntegrand
  rw [lrow_up_mul_eta a hy, det_upper_left_mul_eta a hy, mp_mul (det_ne a) hy, hE a _ hU, map_mul, ((hM 𝕜 n).reductionTheoryField1.2 m (m + 1) m.le_succ h).1 a]
  have e : mp a.val.det (s - ((n : ℂ) - m) / 2) = mp a.val.det (s - ((n : ℂ) - (m + 1 : ℕ)) / 2) * mp a.val.det (1 / 2) * mp a.val.det (-1) := by
    rw [← mp_add, ← mp_add]; congr 1; push_cast; ring
  rw [e]; ring

theorem continuous_modulus_pow_det (e : ℂ) : Continuous fun a : GL (Fin m) 𝕜 => mp a.val.det e := by
  unfold mp
  exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp GeneralLinearForms.Proofs₂.ParameterTestIntegral.L_cont))

theorem continuous_lastRow₃ : Continuous (ArchimedeanWhittaker.lastRow₃ : GL (Fin m) 𝕜 → Fin m → 𝕜) := by
  refine continuous_pi fun b => ?_
  unfold ArchimedeanWhittaker.lastRow₃
  refine continuous_finsetSum _ fun a _ => ?_
  by_cases ha : a.val + 1 = m
  · simp only [ha, if_true]; exact GeneralLinearForms.Proofs₂.ParameterTestIntegral.cont_val a b
  · simp only [ha, if_false]; exact continuous_const

theorem continuous_succRankIntegrand (h : m + 1 ≤ n) (W : GL (Fin n) 𝕜 → ℂ) (W'' : GL (Fin (m + 1)) 𝕜 → ℂ) (Φ : (Fin (m + 1) → 𝕜) → ℂ) (s : ℂ)
    (hW : Continuous W) (hW'' : Continuous W'') (hΦ : Continuous Φ) : Continuous (SuccRankIntegrand h W W'' Φ s) := by
  unfold SuccRankIntegrand archZetaIntegrand
  exact (((hW.comp (GeneralLinearForms.Proofs₂.RankinSelbergBaseFubini.cont_up 𝕜 h)).mul hW'').mul (continuous_modulus_pow_det _)).mul (hΦ.comp continuous_lastRow₃)

def Z0 (h' : m ≤ n) (W : GL (Fin n) 𝕜 → ℂ) (W' : GL (Fin m) 𝕜 → ℂ) (s : ℂ) : (GL (Fin n) 𝕜 × GL (Fin m) 𝕜) × GL (Fin m) 𝕜 → ℂ :=
  fun z => archZetaIntegrand h' (fun g => W (g * z.1.1)) (fun g => W' (g * z.1.2)) s z.2

theorem Z0_cont (h' : m ≤ n) (W : GL (Fin n) 𝕜 → ℂ) (W' : GL (Fin m) 𝕜 → ℂ) (s : ℂ) (hW : Continuous W) (hW' : Continuous W') :
    Continuous (Z0 h' W W' s) := by
  unfold Z0 archZetaIntegrand
  exact ((hW.comp (((GeneralLinearForms.Proofs₂.RankinSelbergBaseFubini.cont_up 𝕜 h').comp continuous_snd).mul (continuous_fst.comp continuous_fst))).mul
    (hW'.comp (continuous_snd.mul (continuous_snd.comp continuous_fst)))).mul ((continuous_modulus_pow_det _).comp continuous_snd)

def Z1 (F : GL (Fin (m + 1)) 𝕜 → ℂ) : GL (Fin (m + 1)) 𝕜 × GL (Fin m) 𝕜 → ℂ :=
  fun z => F (up m.le_succ z.2 * z.1) * mp z.2.val.det (-1)

theorem continuous_Z1 (F : GL (Fin (m + 1)) 𝕜 → ℂ) (hF : Continuous F) : Continuous (Z1 F) := by
  unfold Z1
  exact (hF.comp (((GeneralLinearForms.Proofs₂.RankinSelbergBaseFubini.cont_up 𝕜 m.le_succ).comp continuous_snd).mul continuous_fst)).mul ((continuous_modulus_pow_det _).comp continuous_snd)

section
variable {S' : Type} [TopologicalSpace S']
def J0 (Φ : S' × GL (Fin r) 𝕜 → ℂ) (s : S') (p : GL (Fin r) 𝕜 × (Fin r → 𝕜)) : ℂ := inI (fun x => Φ (s, x)) p.1 p.2

theorem contJ0 (Φ : S' × GL (Fin r) 𝕜 → ℂ) (hΦ : Continuous Φ) :
    ContinuousOn (fun q : S' × (GL (Fin r) 𝕜 × (Fin r → 𝕜)) => J0 Φ q.1 q.2) {q | ∀ i, q.2.2 i ≠ 0} :=
  (GeneralLinearForms.Proofs₂.ParameterTestIntegral.continuousOn_parametrisedIntegrand (m := 0) (fun z => Φ (z.1, z.2.1)) (hΦ.comp (by fun_prop))).comp
    (f := fun q : S' × (GL (Fin r) 𝕜 × (Fin r → 𝕜)) => (q.1, (q.2, (0 : Fin r → Fin 0 → 𝕜)))) (by fun_prop) fun q hq => hq
end

theorem J0_meas [MeasurableSpace 𝕜] [BorelSpace 𝕜] (Φ : GL (Fin n) 𝕜 × GL (Fin r) 𝕜 → ℂ) (hΦ : Continuous Φ) :
    Measurable (fun q : GL (Fin n) 𝕜 × (GL (Fin r) 𝕜 × (Fin r → 𝕜)) => J0 Φ q.1 q.2) :=
  (GeneralLinearForms.Proofs₂.RankinSelbergBaseFubini.measurable_JJ (m := 0) (fun z => Φ (z.1, z.2.1)) (hΦ.comp (by fun_prop))).comp
    (f := fun q : GL (Fin n) 𝕜 × (GL (Fin r) 𝕜 × (Fin r → 𝕜)) => (q.1, (q.2, (0 : Fin r → Fin 0 → 𝕜))))
    (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))

theorem iwasawaIntegrand_const_mul_integral [MeasurableSpace 𝕜] {X : Type} [MeasurableSpace X] (l : Measure X) (C : ℂ) (f : X → GL (Fin r) 𝕜 → ℂ) (w : X → ℂ)
    (o : GL (Fin r) 𝕜) (t : Fin r → 𝕜) : inI (fun a => C * ∫ x, w x * f x a ∂l) o t = C * ∫ x, w x * inI (f x) o t ∂l := by
  unfold inI
  by_cases h : ∀ i, t i ≠ 0
  · simp only [dif_pos h]
    rw [mul_assoc, ← integral_mul_const]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only []; ring
  · simp only [dif_neg h]; simp

end GeneralLinearForms.Proofs₂.KernelMeasurableIntegrable
