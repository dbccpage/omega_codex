import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.WhittakerCutoff.NormLeftMultiplication
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.HaarMeasure.Scaling

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology NNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerCutoffKernel
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.Proofs₂.LongWeylElement

variable {𝕜 : Type} [RCLike 𝕜] {m k : ℕ}

def d1 (t : 𝕜) (h : t ≠ 0) : GL (Fin 1) 𝕜 := dg fun _ => Units.mk0 t h

def AA (F : GL (Fin 1) 𝕜 → (Fin 1 → Fin k → 𝕜) → ℂ) (t : 𝕜) (y : Fin k → 𝕜) : ℂ := if h : t = 0 then 0 else F (d1 t h) fun _ => y

def MellinIntegrandGL1 (F : GL (Fin 1) 𝕜 → (Fin 1 → Fin k → 𝕜) → ℂ) (s : ℂ) (p : 𝕜 × (Fin k → 𝕜)) : ℂ := AA F p.1 p.2 * mp p.1 (s - 1)

def ProductIntegrandGL1 (F : GL (Fin 1) 𝕜 → (Fin 1 → Fin k → 𝕜) → ℂ) (s : ℂ) (p : (GL (Fin 1) 𝕜 × (Fin 1 → 𝕜)) × (Fin 1 → Fin k → 𝕜)) : ℂ :=
  inI (fun x => F x p.2 * (fun _ => 1 : GL (Fin 1) 𝕜 → ℂ) x * mp x.val.det s) p.1.1 p.1.2

lemma norm_entry_eq_one_of_unitary {o : GL (Fin 1) 𝕜} (h : IsUnitaryGL o) : ‖o.val 0 0‖ = 1 := by
  have h1 := congrFun (congrFun h 0) 0
  simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, conjTranspose_apply, one_apply_eq] at h1
  have h2 : ‖o.val 0 0‖ * ‖o.val 0 0‖ = 1 := by
    have := congrArg norm h1
    rwa [norm_mul, norm_star, norm_one] at this
  nlinarith [norm_nonneg (o.val 0 0)]

lemma modulus_mul_of_norm_eq_one {ω : 𝕜} (h : ‖ω‖ = 1) (t : 𝕜) : md (ω * t) = md t := by simp [md, h]

lemma pt (F : GL (Fin 1) 𝕜 → (Fin 1 → Fin k → 𝕜) → ℂ) (s : ℂ) {o : GL (Fin 1) 𝕜} (h : IsUnitaryGL o) (t : Fin 1 → 𝕜) (Y : Fin 1 → Fin k → 𝕜) :
    ProductIntegrandGL1 F s ((o, t), Y) = MellinIntegrandGL1 F s (o.val 0 0 * t 0, Y 0) := by
  have hω := norm_entry_eq_one_of_unitary h
  have hω0 : o.val 0 0 ≠ 0 := fun h0 => by rw [h0, norm_zero] at hω; exact zero_ne_one hω
  unfold ProductIntegrandGL1 MellinIntegrandGL1 AA inI
  by_cases ht : t 0 = 0
  · have : ¬ ∀ i, t i ≠ 0 := fun h => h 0 ht
    simp [this, ht]
  · have h1 : ∀ i, t i ≠ 0 := fun i => by rw [Subsingleton.elim i 0]; exact ht
    have h2 : o.val 0 0 * t 0 ≠ 0 := mul_ne_zero hω0 ht
    have e1 : dg (fun i => Units.mk0 _ (h1 i)) * o = d1 (o.val 0 0 * t 0) h2 := by
      apply Units.ext
      ext i j
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      simp [d1, dg, Matrix.mul_apply, mul_comm]
    have e2 : (fun _ : Fin 1 => Y 0) = Y := by funext i; rw [Subsingleton.elim i 0]
    have e3 : (d1 (o.val 0 0 * t 0) h2).val.det = o.val 0 0 * t 0 := by simp [d1, dg]
    simp only [h1, h2, ne_eq, not_false_eq_true, implies_true, dif_pos, dif_neg]
    rw [e1, e2, e3]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton, mp, modulus_mul_of_norm_eq_one hω]
    rw [mul_one, mul_assoc, ← Complex.exp_add]
    congr 2
    have z0 : ((0 : Fin 1) : ℕ) = 0 := rfl
    rw [z0]
    push_cast
    ring

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

def TT (ω : 𝕜) (hω : ω ≠ 0) : (Fin 1 → 𝕜) × (Fin 1 → Fin k → 𝕜) ≃ᵐ 𝕜 × (Fin k → 𝕜) :=
  ((MeasurableEquiv.funUnique (Fin 1) 𝕜).trans (MeasurableEquiv.mulLeft₀ ω hω)).prodCongr (MeasurableEquiv.funUnique (Fin 1) (Fin k → 𝕜))

lemma TT_mp (μ : Measure 𝕜) (hμ : μ.IsAddHaarMeasure) (ω : 𝕜) (hω : ω ≠ 0) (hn : ‖ω‖ = 1) :
    MeasurePreserving (TT (k := k) ω hω) ((Measure.pi fun _ => μ).prod (muM μ 1 k)) (μ.prod (Measure.pi fun _ => μ)) := by
  have s1 : SigmaFinite μ := inferInstance
  have s2 : SigmaFinite (muM μ 1 k) := by unfold muM; infer_instance
  have h1 : MeasurePreserving (ω * ·) μ μ := ⟨measurable_const_mul ω, by rw [GeneralLinearForms.Proofs₂.HaarMeasureScaling₂.main 𝕜 μ hμ ω hω]; simp [md, hn]⟩
  exact (h1.comp (measurePreserving_funUnique μ (Fin 1))).prod (measurePreserving_funUnique (Measure.pi fun _ : Fin k => μ) (Fin 1))

theorem red (ν : Measure (GL (Fin 1) 𝕜)) (hν : NuK ν) (μ : Measure 𝕜) (hμ : μ.IsAddHaarMeasure)
    (F : GL (Fin 1) 𝕜 → (Fin 1 → Fin k → 𝕜) → ℂ) (s : ℂ)
    (hi : Integrable (ProductIntegrandGL1 F s) ((ν.prod (Measure.pi fun _ => μ)).prod (muM μ 1 k))) :
    Integrable (MellinIntegrandGL1 F s) (μ.prod (Measure.pi fun _ => μ)) ∧
      ∫ p, ProductIntegrandGL1 F s p ∂((ν.prod (Measure.pi fun _ => μ)).prod (muM μ 1 k)) = ∫ p, MellinIntegrandGL1 F s p ∂(μ.prod (Measure.pi fun _ => μ)) := by
  obtain ⟨p1, p2, -⟩ := hν
  have s1 : SigmaFinite μ := inferInstance
  have s2 : SigmaFinite (muM μ 1 k) := by unfold muM; infer_instance
  have as := measurePreserving_prodAssoc ν (Measure.pi fun _ : Fin 1 => μ) (muM μ 1 k)
  set g : GL (Fin 1) 𝕜 × (Fin 1 → 𝕜) × (Fin 1 → Fin k → 𝕜) → ℂ := fun z => ProductIntegrandGL1 F s ((z.1, z.2.1), z.2.2) with hg
  have hi' : Integrable g (ν.prod ((Measure.pi fun _ : Fin 1 => μ).prod (muM μ 1 k))) :=
    (as.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).1 hi
  have e0 : ∫ p, ProductIntegrandGL1 F s p ∂((ν.prod (Measure.pi fun _ => μ)).prod (muM μ 1 k)) =
      ∫ z, g z ∂(ν.prod ((Measure.pi fun _ : Fin 1 => μ).prod (muM μ 1 k))) := as.integral_comp' g
  have key : ∀ᵐ o ∂ν, Integrable (MellinIntegrandGL1 F s) (μ.prod (Measure.pi fun _ => μ)) ∧
      ∫ z, g (o, z) ∂((Measure.pi fun _ : Fin 1 => μ).prod (muM μ 1 k)) = ∫ p, MellinIntegrandGL1 F s p ∂(μ.prod (Measure.pi fun _ => μ)) := by
    filter_upwards [hi'.prod_right_ae, p2] with o ho hu
    have hω := norm_entry_eq_one_of_unitary hu
    have hω0 : o.val 0 0 ≠ 0 := fun h0 => by rw [h0, norm_zero] at hω; exact zero_ne_one hω
    have e : (fun z => g (o, z)) = MellinIntegrandGL1 F s ∘ TT (o.val 0 0) hω0 := funext fun z => pt F s hu z.1 z.2
    rw [e] at ho
    simp only [e]
    exact ⟨((TT_mp μ hμ _ hω0 hω).integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).1 ho,
      (TT_mp μ hμ _ hω0 hω).integral_comp' _⟩
  obtain ⟨o, ho⟩ := key.exists
  refine ⟨ho.1, ?_⟩
  rw [e0, integral_prod g hi', integral_congr_ae (key.mono fun o h => h.2), integral_const]
  simp

end GeneralLinearForms.Proofs₂.WhittakerCutoffKernel
