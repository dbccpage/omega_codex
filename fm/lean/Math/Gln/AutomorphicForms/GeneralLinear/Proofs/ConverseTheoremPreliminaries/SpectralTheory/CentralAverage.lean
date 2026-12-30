import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.SpectralTheory.SlabAverageCuspidal

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.CentralAverage
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries

section
variable {k : Type} [Field k] [NumberField k] {m : ℕ} [AdeleTopologyProperties k]

def H (m : ℕ) (D φ : G k m → ℂ) (g : G k m) (t : ℝ) : ℂ := D (z k m ((t - lnd g) / m) * g) * φ (z k m ((t - lnd g) / m) * g)

theorem key (hb : St_base) (hs : SliceMeasureIntegration) (hm0 : 0 < m) {D : G k m → ℂ} (hD : Continuous D) (hcu : IsCuspidalFunction₂ D) (hLI : IntegrableOnDetBands D)
    (φ : G k m → ℂ) (hφ : Continuous φ) (C : ℝ) (hC : ∀ g, ‖φ g‖ ≤ C) (hq : IsInvariantRationalUnipotentFromRow m φ) (a b : ℝ) :
    Integrable (Function.uncurry (H m D φ)) ((mu0 k m).prod (volume.restrict (Set.Icc a b))) ∧
    ∫ p, Function.uncurry (H m D φ) p ∂((mu0 k m).prod (volume.restrict (Set.Icc a b))) =
      ∫ g in {g | lnd g ∈ Set.Icc a b}, D g * φ g ∂qm k m m := by
  have hl := hb.ln k
  have ho := hb.om k m
  obtain ⟨hfin, hsl⟩ := hs k m hm0
  have hFc : Continuous (fun g => D g * φ g) := hD.mul hφ
  have hHc : Continuous (Function.uncurry (H m D φ)) := E_cont hb.cont (hb.mat (Ad k) m) hl ho hFc
  have hq' : ∀ h : ℂ → ℝ≥0∞, IsInvariantRationalUnipotentFromRow m (fun g => h (D g * φ g)) := fun h γ g hγ => by
    simp only [hcu.1 γ g hγ, hq γ g hγ]
  have hyp : ∀ h : ℂ → ℝ≥0∞, Measurable h → h 0 = 0 →
      ∫⁻ x, h (Function.uncurry (H m D φ) x) ∂((mu0 k m).prod (volume.restrict (Set.Icc a b))) =
        ENNReal.ofReal 1 * ∫⁻ y, h (D y * φ y) ∂((qm k m m).restrict {g | lnd g ∈ Set.Icc a b}) := by
    intro h hh _
    rw [ENNReal.ofReal_one, one_mul, lintegral_prod (fun x => h (Function.uncurry (H m D φ) x)) (hh.comp hHc.measurable).aemeasurable]
    exact (hsl _ (hh.comp hFc.measurable) (hq' h)).2 a b
  have tr := hb.trans (G k m × ℝ) (G k m) ((mu0 k m).prod (volume.restrict (Set.Icc a b)))
    ((qm k m m).restrict {g | lnd g ∈ Set.Icc a b}) (Function.uncurry (H m D φ)) (fun g => D g * φ g) 1 one_pos
    hHc.measurable hFc.measurable hyp
  have hF' : Integrable (fun g => D g * φ g) ((qm k m m).restrict {g | lnd g ∈ Set.Icc a b}) :=
    (hLI a b).mul_bdd hφ.aestronglyMeasurable (Eventually.of_forall hC)
  exact ⟨tr.1.2 hF', by rw [tr.2, Complex.ofReal_one, one_mul]⟩

theorem H_eq (φ : G k m → ℂ) (hz : IsPositiveScalarInvariant φ) (D : G k m → ℂ) (g : G k m) (t : ℝ) : H m D φ g t = E m D g t * φ g := by
  simp only [H, E]
  rw [show φ (z k m ((t - lnd g) / m) * g) = φ g from hz _ g]
end

section
variable {k : Type} [Field k] [NumberField k] {m : ℕ} [AdeleTopologyProperties k]

theorem part_int (hb : St_base) (hs : SliceMeasureIntegration) (hm0 : 0 < m) {D : G k m → ℂ} (hD : Continuous D) (hcu : IsCuspidalFunction₂ D) (hLI : IntegrableOnDetBands D)
    (a b : ℝ) : Integrable (D1 m a b D) (mu0 k m) := by
  obtain ⟨hint, -⟩ := key hb hs hm0 hD hcu hLI (fun _ => 1) continuous_const 1 (fun _ => by simp) (fun _ _ _ => rfl) a b
  refine hint.integral_prod_left.congr (Eventually.of_forall fun g => ?_)
  simp only [Function.uncurry_apply_pair, H, mul_one]
  rfl

theorem part_id (hb : St_base) (hs : SliceMeasureIntegration) (hm0 : 0 < m) {D : G k m → ℂ} (hD : Continuous D) (hcu : IsCuspidalFunction₂ D) (hLI : IntegrableOnDetBands D)
    (a b : ℝ) (φ : AdelicBoundedContinuous k m) (hq : IsInvariantRationalUnipotentFromRow m φ) (hz : IsPositiveScalarInvariant φ) :
    ∫ g, D1 m a b D g * φ g ∂mu0 k m = ∫ g in {g | lnd g ∈ Set.Icc a b}, D g * φ g ∂qm k m m := by
  have := (hs k m hm0).1
  obtain ⟨hint, heq⟩ := key hb hs hm0 hD hcu hLI φ φ.continuous ‖φ‖ (fun g => φ.norm_coe_le_norm g) hq a b
  rw [← heq, integral_prod _ hint]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  simp only [Function.uncurry_apply_pair, H_eq φ hz, integral_mul_const]
  rfl

theorem part_ne (hb : St_base) {D : G k m → ℂ} (hD : Continuous D) (hne : D ≠ 0) : ∃ a b : ℝ, D1 m a b D ≠ 0 := by
  have hl := hb.ln k
  have ho := hb.om k m
  obtain ⟨g₀, hg₀⟩ : ∃ g, D g ≠ 0 := by
    by_contra h
    exact hne (funext fun g => by_contra fun hg => h ⟨g, hg⟩)
  have hfc : Continuous (fun t : ℝ => Function.uncurry (E m D) (g₀, t)) :=
    (E_cont hb.cont (hb.mat (Ad k) m) hl ho hD).comp ((continuous_const : Continuous fun _ : ℝ => g₀).prodMk continuous_id)
  have hf0 : Function.uncurry (E m D) (g₀, lnd g₀) = D g₀ := by
    show D (z k m ((lnd g₀ - lnd g₀) / m) * g₀) = D g₀
    rw [sub_self, zero_div, z_zero hl, one_mul]
  obtain ⟨ε, _, hI⟩ := int_ne _ hfc (lnd g₀) (by rw [hf0]; exact hg₀)
  refine ⟨lnd g₀ - ε, lnd g₀ + ε, fun h => hI ?_⟩
  have h1 := congrFun h g₀
  exact h1
end

theorem main : GeneralLinearForms.ConverseTheoremPreliminaries.St_base → GeneralLinearForms.ConverseTheoremPreliminaries.SliceMeasureIntegration → GeneralLinearForms.ConverseTheoremPreliminaries.AveragingOverRealScalars := by
  intro hb hs k _ _ _ m D hm0 hD hcu hLI hne
  obtain ⟨a, b, hab⟩ := part_ne hb hD hne
  exact ⟨a, b, D1 m a b D, D1_cont hb.cont (hb.mat (Ad k) m) (hb.ln k) (hb.om k m) hD a b, cuspidal_slabAverage hb hD hcu a b,
    centralInvariant_slabAverage (hb.ln k) (hb.om k m) hm0 D a b, part_int hb hs hm0 hD hcu hLI a b, hab,
    fun φ hq hz => part_id hb hs hm0 hD hcu hLI a b φ hq hz⟩

end GeneralLinearForms.Proofs₂.CentralAverage
