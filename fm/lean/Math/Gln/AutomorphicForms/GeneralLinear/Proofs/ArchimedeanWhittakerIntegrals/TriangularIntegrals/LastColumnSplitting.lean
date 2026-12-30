import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.RankInduction
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.RowReduction.ChangeOfVariables

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TriangularChangeOfVariables
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.Proofs₂.RowReductionRightSide

theorem lintegral_pi_succ_eq_lintegral_cons {V : Type} [MeasurableSpace V] (P : Measure V) [SigmaFinite P] (n : ℕ) (f : (Fin (n + 1) → V) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ z, f z ∂(Measure.pi fun _ : Fin (n + 1) => P) = ∫⁻ t, ∫⁻ c, f (Fin.cons t c) ∂(Measure.pi fun _ : Fin n => P) ∂P := by
  have mp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => P) 0).symm
  rw [← mp.lintegral_comp hf, lintegral_prod (fun a => f ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => V) 0).symm a)) (hf.comp mp.measurable).aemeasurable]
  refine lintegral_congr fun t => lintegral_congr fun c => ?_
  congr 1
  simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]

theorem measurable_fin_cons_prod {V : Type} [MeasurableSpace V] (n : ℕ) : Measurable fun p : V × (Fin n → V) => (Fin.cons p.1 p.2 : Fin (n + 1) → V) := by
  refine measurable_pi_iff.2 fun a => ?_
  refine Fin.cases ?_ (fun i => ?_) a
  · simp only [Fin.cons_zero]; exact measurable_fst
  · simp only [Fin.cons_succ]; exact (measurable_pi_apply i).comp measurable_snd

theorem lintegral_triple_reverse {A B C : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] (α : Measure A) (β : Measure B) (γ : Measure C) [SFinite α] [SFinite β] [SFinite γ]
    (ψ : A × B × C → ℝ≥0∞) (hψ : Measurable ψ) : ∫⁻ a, ∫⁻ b, ∫⁻ c, ψ (a, b, c) ∂γ ∂β ∂α = ∫⁻ c, ∫⁻ b, ∫⁻ a, ψ (a, b, c) ∂α ∂β ∂γ := by
  have m1 : Measurable fun p : A × B => ∫⁻ c, ψ (p.1, p.2, c) ∂γ :=
    (hψ.comp ((measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).lintegral_prod_right'
  rw [lintegral_lintegral_swap m1.aemeasurable]
  have s1 : ∀ b, ∫⁻ a, ∫⁻ c, ψ (a, b, c) ∂γ ∂α = ∫⁻ c, ∫⁻ a, ψ (a, b, c) ∂α ∂γ := fun b =>
    lintegral_lintegral_swap (hψ.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))).aemeasurable
  simp_rw [s1]
  have m2 : Measurable fun p : B × C => ∫⁻ a, ψ (a, p.1, p.2) ∂α :=
    (hψ.comp (measurable_snd.prodMk ((measurable_fst.comp measurable_fst).prodMk (measurable_snd.comp measurable_fst)))).lintegral_prod_right'
  rw [lintegral_lintegral_swap m2.aemeasurable]

variable {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]

theorem scal_pi (hsc : St_sc) (μ : Measure 𝕜) (hμ : μ.IsAddHaarMeasure) (t : 𝕜) (ht : t ≠ 0) (r : ℕ) (g : (Fin r → 𝕜) → ℝ≥0∞) (hg : Measurable g) :
    ENNReal.ofReal (md t ^ r) * ∫⁻ z, g (fun a => t * z a) ∂(Measure.pi fun _ : Fin r => μ) = ∫⁻ z, g z ∂(Measure.pi fun _ : Fin r => μ) := by
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  have pt : 0 < md t := by unfold md; exact pow_pos (norm_pos_iff.2 ht) _
  have h := hsc 𝕜 μ hμ t ht
  induction r with
  | zero =>
    have : ∀ z : Fin 0 → 𝕜, (fun a => t * z a) = z := fun z => funext fun a => a.elim0
    simp [this]
  | succ r ih =>
    have mt : Measurable fun z : Fin (r + 1) → 𝕜 => (fun a => t * z a : Fin (r + 1) → 𝕜) := measurable_pi_iff.2 fun a => measurable_const.mul (measurable_pi_apply a)
    rw [lintegral_pi_succ_eq_cons μ r (fun z => g fun a => t * z a) (hg.comp mt), lintegral_pi_succ_eq_cons μ r g hg]
    have e1 : ∀ (x : 𝕜) (c : Fin r → 𝕜), (fun a => t * (Fin.cons x c : Fin (r + 1) → 𝕜) a) = (Fin.cons (t * x) (fun a => t * c a) : Fin (r + 1) → 𝕜) := fun x c => by
      funext a; refine Fin.cases ?_ (fun i => ?_) a <;> simp
    simp only [e1]
    let G : 𝕜 → ℝ≥0∞ := fun x => ∫⁻ c, g (Fin.cons x c) ∂(Measure.pi fun _ : Fin r => μ)
    have mG : Measurable G := (hg.comp (measurable_fin_cons_prod r)).lintegral_prod_right'
    have e2 : ∀ x : 𝕜, ENNReal.ofReal (md t ^ r) * ∫⁻ c, g (Fin.cons (t * x) (fun a => t * c a)) ∂(Measure.pi fun _ : Fin r => μ) = G (t * x) := fun x =>
      ih (fun c => g (Fin.cons (t * x) c)) (hg.comp ((measurable_fin_cons_prod r).comp (measurable_const.prodMk measurable_id)))
    have e3 : ∫⁻ x, G (t * x) ∂μ = ENNReal.ofReal (md t)⁻¹ * ∫⁻ x, G x ∂μ := by
      rw [← lintegral_map mG (show Measurable fun x : 𝕜 => t * x from measurable_const.mul measurable_id), h, lintegral_smul_measure]; rfl
    have m3 : Measurable fun x : 𝕜 => ∫⁻ c, g (Fin.cons (t * x) (fun a => t * c a)) ∂(Measure.pi fun _ : Fin r => μ) := by
      have : Measurable fun p : 𝕜 × (Fin r → 𝕜) => g (Fin.cons (t * p.1) (fun a => t * p.2 a)) :=
        hg.comp ((measurable_fin_cons_prod r).comp ((measurable_const.mul measurable_fst).prodMk (measurable_pi_iff.2 fun a => measurable_const.mul ((measurable_pi_apply a).comp measurable_snd))))
      exact this.lintegral_prod_right'
    rw [pow_succ, ENNReal.ofReal_mul (by positivity), mul_comm (ENNReal.ofReal (md t ^ r)), mul_assoc, ← lintegral_const_mul _ m3]
    simp_rw [e2]
    rw [e3, ← mul_assoc, ← ENNReal.ofReal_mul pt.le, mul_inv_cancel₀ pt.ne', ENNReal.ofReal_one, one_mul]

theorem split (μ : Measure 𝕜) (hμ : μ.IsAddHaarMeasure) (r c : ℕ) (G : (Fin r → 𝕜) × (Fin r → Fin c → 𝕜) → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ Y, G (fun a => Y a (Fin.last c), fun a j => Y a j.castSucc) ∂muM μ r (c + 1) =
      ∫⁻ z, ∫⁻ Yr, G (z, Yr) ∂muM μ r c ∂(Measure.pi fun _ : Fin r => μ) := by
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  have s0 : SigmaFinite μ := inferInstance
  have s1 : SigmaFinite (Measure.pi fun _ : Fin c => μ) := inferInstance
  have s2 : SigmaFinite (μ.prod (Measure.pi fun _ : Fin c => μ)) := inferInstance
  have s3 : SigmaFinite (Measure.pi fun _ : Fin r => Measure.pi fun _ : Fin c => μ) := inferInstance
  unfold muM
  have m1 := measurePreserving_pi (fun _ : Fin r => Measure.pi fun _ : Fin (c + 1) => μ) (fun _ : Fin r => μ.prod (Measure.pi fun _ : Fin c => μ))
    (fun _ => measurePreserving_piFinSuccAbove (fun _ : Fin (c + 1) => μ) (Fin.last c))
  have m2 := measurePreserving_arrowProdEquivProdArrow 𝕜 (Fin c → 𝕜) (Fin r) (fun _ => μ) (fun _ => Measure.pi fun _ : Fin c => μ)
  have m3 := m2.comp m1
  rw [← lintegral_prod _ hG.aemeasurable]
  have := m3.lintegral_comp hG
  rw [← this]
  refine lintegral_congr fun Y => ?_
  congr 1
  simp [MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]
  rfl

end GeneralLinearForms.Proofs₂.TriangularChangeOfVariables
