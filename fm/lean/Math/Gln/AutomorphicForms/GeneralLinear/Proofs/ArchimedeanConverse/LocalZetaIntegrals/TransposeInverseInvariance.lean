import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.LocalZetaIntegrals.DualMeasure

open Filter Complex Matrix MeasureTheory Set
open scoped Classical ENNReal NNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.DualZetaIntegralInversion
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ArchimedeanWhittakerIntegrals
open GeneralLinearForms.Proofs₂.LongWeylElement GeneralLinearForms.Proofs₂.TransposeInverseDuality GeneralLinearForms.Proofs₂.UnitsHaarMeasure

variable {𝕜 : Type} [RCLike 𝕜] {r : ℕ}

lemma mp_add (t : 𝕜) (a b : ℂ) : mp t a * mp t b = mp t (a + b) := by
  unfold mp; rw [← Complex.exp_add]; ring_nf
lemma modulus_inv₂ (t : 𝕜) : md t⁻¹ = (md t)⁻¹ := by unfold md; rw [norm_inv, inv_pow]
lemma mp_inv (t : 𝕜) (a : ℂ) : mp t⁻¹ a = mp t (-a) := by
  unfold mp; rw [modulus_inv₂, Real.log_inv]; push_cast; ring_nf
lemma mp_one (t : 𝕜) (h : t ≠ 0) : mp t 1 = (md t : ℂ) := by
  unfold mp; rw [one_mul, ← Complex.ofReal_exp, Real.exp_log (md_pos_of_ne_zero t h)]

def J (F : GL (Fin r) 𝕜 → ℂ) (o : GL (Fin r) 𝕜) (t : Fin r → 𝕜) : ℂ := inI F o t * ∏ i, (md (t i) : ℂ)

theorem J_eq (F : GL (Fin r) 𝕜 → ℂ) (o : GL (Fin r) 𝕜) (t : Fin r → 𝕜) (h : ∀ i, t i ≠ 0) :
    J F o t = F (dg (fun i => Units.mk0 _ (h i)) * o) * ∏ i : Fin r, mp (t i) (2 * i.val - r + 1) := by
  rw [J, inI, dif_pos h, mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← mp_one _ (h i), mp_add]

section
variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

theorem integrand_transposeInverse (F : GL (Fin r) 𝕜 → ℂ) (o : GL (Fin r) 𝕜) (t : Fin r → 𝕜) :
    J (fun x => F (wl r * transposeInverse₃ x)) o t = J F (cM o) (T r t) := by
  by_cases h : ∀ i, t i ≠ 0
  · have h' : ∀ i, T r t i ≠ 0 := fun i => inv_ne_zero (h _)
    rw [J_eq _ _ _ h, J_eq _ _ _ h']
    congr 1
    · congr 1
      have e : (fun i => Units.mk0 _ (h' i)) = rv (fun i => Units.mk0 _ (h i)) := by
        funext i; apply Units.ext; simp [rv, T]
      rw [e, ← wl_mul_transposeInv_dg_mul_wl, invTranspose_mul₁₁]
      show _ = wl r * transposeInverse₃ (dg _) * wl r * (wl r * transposeInverse₃ o)
      have w := longWeylElement_mul_self (R := 𝕜) (n := r)
      calc _ = wl r * transposeInverse₃ (dg fun i => Units.mk0 _ (h i)) * (wl r * wl r) * transposeInverse₃ o := by rw [w]; group
        _ = _ := by group
    · rw [← Equiv.prod_comp Fin.revPerm (fun i : Fin r => mp (t i) (2 * i.val - r + 1))]
      refine Finset.prod_congr rfl fun i _ => ?_
      show _ = mp (t (Fin.rev i))⁻¹ _
      rw [mp_inv, Fin.revPerm_apply, Fin.val_rev, Nat.cast_sub (by omega)]
      congr 1
      push_cast; ring
  · have h' : ¬ ∀ i, T r t i ≠ 0 := by
      push Not at h ⊢
      obtain ⟨i, hi⟩ := h
      exact ⟨Fin.rev i, by simp [T, hi]⟩
    rw [J, J, inI, inI, dif_neg h, dif_neg h', zero_mul, zero_mul]

theorem fJ (F : GL (Fin r) 𝕜 → ℂ) (o : GL (Fin r) 𝕜) (t : Fin r → 𝕜) : (∏ i, f (t i) : ℝ≥0) • J F o t = inI F o t := by
  by_cases h : ∀ i, t i ≠ 0
  · rw [J, NNReal.smul_def, Complex.real_smul, mul_comm, mul_assoc]
    have : (∏ i, (md (t i) : ℂ)) * (((∏ i, f (t i) : ℝ≥0) : ℝ) : ℂ) = 1 := by
      push_cast
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun i _ => ?_
      have hp := md_pos_of_ne_zero _ (h i)
      rw [f, Real.coe_toNNReal _ (inv_nonneg.2 hp.le)]
      push_cast
      exact mul_inv_cancel₀ (by exact_mod_cast hp.ne')
    rw [this, mul_one]
  · rw [J, inI, dif_neg h]; simp

lemma measurable_prod_apply_nnreal : Measurable fun t : Fin r → 𝕜 => (∏ i, f (t i) : ℝ≥0) :=
  Finset.measurable_prod _ fun i _ => (fm continuous_modulus₃).comp (measurable_pi_apply i)

theorem IN_J (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (ν : Measure (GL (Fin r) 𝕜)) (F : GL (Fin r) 𝕜 → ℂ) :
    UnipotentQuotientIntegral₄ μ ν F = ∫ o, ∫ t, J F o t ∂(Measure.pi fun _ => rho μ) ∂ν := by
  unfold UnipotentQuotientIntegral₄
  congr 1
  funext o
  rw [rho, GeneralLinearForms.Proofs₂.AdelicComparisonZetaIntegral.pi_wd μ f (fm continuous_modulus₃), integral_withDensity_eq_integral_smul measurable_prod_apply_nnreal]
  simp only [fJ]

theorem iwasawaIntegrable_iff_integrable_prod (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (ν : Measure (GL (Fin r) 𝕜)) [SFinite ν] (F : GL (Fin r) 𝕜 → ℂ) :
    INi μ ν F ↔ Integrable (fun p : GL (Fin r) 𝕜 × (Fin r → 𝕜) => J F p.1 p.2) (ν.prod (Measure.pi fun _ => rho μ)) := by
  unfold INi
  rw [rho, GeneralLinearForms.Proofs₂.AdelicComparisonZetaIntegral.pi_wd μ f (fm continuous_modulus₃), prod_withDensity_right measurable_prod_apply_nnreal.coe_nnreal_ennreal,
    integrable_withDensity_iff_integrable_smul (f := fun z : GL (Fin r) 𝕜 × (Fin r → 𝕜) => (∏ i, f (z.2 i) : ℝ≥0)) (measurable_prod_apply_nnreal.comp measurable_snd)]
  simp only [fJ]

theorem inv (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (ν : Measure (GL (Fin r) 𝕜)) (hν : NuK ν) (F : GL (Fin r) 𝕜 → ℂ) :
    UnipotentQuotientIntegral₄ μ ν (fun x => F (wl r * transposeInverse₃ x)) = UnipotentQuotientIntegral₄ μ ν F ∧ (INi μ ν (fun x => F (wl r * transposeInverse₃ x)) ↔ INi μ ν F) := by
  have := hν.1
  constructor
  · rw [IN_J, IN_J]
    simp only [integrand_transposeInverse]
    rw [← (measurePreserving_compactMeasure ν hν).integral_comp' (fun o => ∫ t, J F o t ∂(Measure.pi fun _ => rho μ))]
    congr 1
    funext o
    exact (mpT μ r).integral_comp' (fun t => J F (cM o) t)
  · rw [iwasawaIntegrable_iff_integrable_prod, iwasawaIntegrable_iff_integrable_prod]
    simp only [integrand_transposeInverse]
    exact ((measurePreserving_compactMeasure ν hν).prod (mpT μ r)).integrable_comp_emb (cM.prodCongr (T r)).measurableEmbedding
      (g := fun p : GL (Fin r) 𝕜 × (Fin r → 𝕜) => J F p.1 p.2)
end

end GeneralLinearForms.Proofs₂.DualZetaIntegralInversion
