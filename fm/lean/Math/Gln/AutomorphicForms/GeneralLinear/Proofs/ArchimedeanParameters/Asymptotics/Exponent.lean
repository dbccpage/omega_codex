import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.Asymptotics.FirstRowScaling

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerTorusAsymptotics
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.Proofs₂.ModulusPowerProductNorm GeneralLinearForms.Proofs₂.UnipotentGroupHaarMeasure

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

def T1 (t : 𝕜ˣ) : Fin n → 𝕜ˣ := fun i => if i.val < 1 then t else 1

def cf (T : Fin n → 𝕜ˣ) : {p : Fin n × Fin n // p.1 < p.2} → 𝕜 := fun p => (T p.1.2).val / (T p.1.1).val

def PP (L : List CharacterEntry) (T : Fin n → 𝕜ˣ) : ℂ :=
  ∏ i : Fin n, ch (L.getD i 0) (T (Fin.rev i)) * mp (T (Fin.rev i)).val (((n : ℂ) - 1) / 2 - i.val)

lemma diagonal_one_eq_diagonal (t : 𝕜ˣ) : (blockScalarDiagonal 1 t : GL (Fin n) 𝕜) = dg (T1 t) := by
  apply Units.ext
  show Matrix.diagonal _ = Matrix.diagonal _
  congr 1; ext a; simp only [T1]; split_ifs <;> rfl

lemma cf0 (T : Fin n → 𝕜ˣ) (p) : cf T p ≠ 0 := div_ne_zero (T _).ne_zero (T _).ne_zero

lemma e2 (T : Fin n → 𝕜ˣ) (u : {p : Fin n × Fin n // p.1 < p.2} → 𝕜) (η : GL (Fin n) 𝕜) :
    wl n * nN u * (dg T * η) = 1 * dg (fun i => T (Fin.rev i)) * (wl n * nN (fun p => cf T p * u p) * η) := by
  have h1 : nN u * dg T = dg T * nN (fun p => cf T p * u p) := unipotent_mul_torusDiag (fun u => ⟨nN_uni u, cN_nN_cancel u⟩) u T
  have h2 := longElement_mul_torusDiag T
  calc wl n * nN u * (dg T * η) = wl n * (nN u * dg T) * η := by simp only [mul_assoc]
    _ = (wl n * dg T) * nN (fun p => cf T p * u p) * η := by rw [h1]; simp only [mul_assoc]
    _ = _ := by rw [h2]; simp only [mul_assoc, one_mul]

lemma e3 (t : 𝕜ˣ) (u : {p : Fin n × Fin n // p.1 < p.2} → 𝕜) : sc t.val (fun p => cf (T1 t) p * u p) = u := by
  funext p
  have hp : p.1.1.val < p.1.2.val := p.2
  simp only [sc, cf, T1]
  by_cases h : p.1.1.val = 0
  · have h1 : p.1.1.val < 1 := by omega
    have h2 : ¬ p.1.2.val < 1 := by omega
    rw [if_pos h, if_pos h1, if_neg h2]
    have := t.ne_zero
    simp only [Units.val_one]
    field_simp
  · have h1 : ¬ p.1.1.val < 1 := by omega
    have h2 : ¬ p.1.2.val < 1 := by omega
    rw [if_neg h, if_neg h1, if_neg h2]
    simp

lemma pt (c : 𝕜) (L : List CharacterEntry) (f : GL (Fin n) 𝕜 → ℂ) (hf : f ∈ NormalisedPrincipalSeries L) (t : 𝕜ˣ) (η : GL (Fin n) 𝕜)
    (u : {p : Fin n × Fin n // p.1 < p.2} → 𝕜) :
    f (wl n * nN u * (blockScalarDiagonal 1 t * η)) * ek (-(c * sup 0 (nN u))) = PP (n := n) L (T1 t) * ScaledJacquetIntegrand c f (t.val, η) (fun p => cf (T1 t) p * u p) := by
  unfold ScaledJacquetIntegrand
  simp only
  rw [e3, diagonal_one_eq_diagonal, e2, hf.2 1 _ _ (fun a b _ => by simp [Matrix.one_apply]), mul_assoc]
  rfl

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

lemma chg (hsc : St_sc) (μ : Measure 𝕜) (hμ : μ.IsAddHaarMeasure) {ι : Type} [Fintype ι] (a : ι → 𝕜) (a0 : ∀ p, a p ≠ 0)
    (G : (ι → 𝕜) → ℂ) (Hc : Continuous G) (Hi : Integrable G (Measure.pi fun _ => μ)) :
    Integrable (fun u => G (fun p => a p * u p)) (Measure.pi fun _ => μ) ∧
    ∫ u, G (fun p => a p * u p) ∂(Measure.pi fun _ => μ) = (∏ p, ENNReal.ofReal (md (a p))⁻¹).toReal • ∫ v, G v ∂(Measure.pi fun _ => μ) := by
  have hD : Measurable (fun (z : ι → 𝕜) p => a p * z p) :=
    measurable_pi_lambda fun p => (measurable_pi_apply p).const_mul _
  have hsm := scal hsc μ hμ a a0
  have κt : (∏ p, ENNReal.ofReal (md (a p))⁻¹) ≠ ⊤ := ENNReal.prod_ne_top fun p _ => ENNReal.ofReal_ne_top
  constructor
  · have h1 : Integrable G ((Measure.pi fun _ => μ).map fun z p => a p * z p) := by
      rw [hsm]; exact Hi.smul_measure κt
    exact (integrable_map_measure Hc.aestronglyMeasurable hD.aemeasurable).1 h1
  · rw [← integral_smul_measure, ← hsm, integral_map hD.aemeasurable Hc.aestronglyMeasurable]

lemma expo (hch : ModulusCharacterKernelRules) (m : ℕ) (L : List CharacterEntry) (t : 𝕜ˣ) :
    ‖PP (n := m + 1) L (T1 t)‖ * (∏ p, ENNReal.ofReal (md (cf (n := m + 1) (T1 t) p))⁻¹).toReal =
      md t.val ^ ((L.getD m 0).2.re + (((m + 1 : ℕ) : ℝ) - 1) / 2) := by
  obtain ⟨mmul, mpos, -, -⟩ := hch 𝕜
  unfold PP
  rw [P_norm hch, ENNReal.toReal_prod]
  have e4 : ∀ p, (ENNReal.ofReal (md (cf (n := m + 1) (T1 t) p))⁻¹).toReal = (md (T1 (n := m + 1) t p.1.2).val / md (T1 (n := m + 1) t p.1.1).val)⁻¹ := fun p => by
    rw [ENNReal.toReal_ofReal (inv_nonneg.2 (mpos _ (cf0 _ p)).le)]
    have : md (cf (T1 t) p) * md (T1 (n := m + 1) t p.1.1).val = md (T1 (n := m + 1) t p.1.2).val := by
      rw [← mmul, cf]; congr 1; field_simp
    rw [← this, mul_div_assoc, div_self (mpos _ (T1 t p.1.1).ne_zero).ne', mul_one]
  rw [Finset.prod_congr rfl fun p _ => e4 p, cnt (m + 1) (fun i => md (T1 t i).val) (fun i => mpos _ (T1 t i).ne_zero), ← Finset.prod_mul_distrib,
    Fin.prod_univ_succ, Finset.prod_eq_one, mul_one]
  · have hT0 : T1 (n := m + 1) t 0 = t := by simp [T1]
    rw [hT0, ← Real.rpow_add (mpos _ t.ne_zero)]
    congr 1
    simp
  · intro i _
    have hTi : T1 (n := m + 1) t i.succ = 1 := by simp [T1]
    have : md (1 : 𝕜) = 1 := by unfold md; simp
    rw [hTi, Units.val_one, this, Real.one_rpow, Real.one_rpow, one_mul]

end GeneralLinearForms.Proofs₂.WhittakerTorusAsymptotics
