import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.LocalMeasures

open MeasureTheory Measure Set
open scoped ENNReal

namespace GeneralLinearForms.GodementJacquet.IwasawaIntegrationFormula₂

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [SecondCountableTopology Γ]
  [LocallyCompactSpace Γ] [T2Space Γ] [MeasurableSpace Γ] [BorelSpace Γ]

theorem exists_cpt (μ : Measure Γ) (h : μ ≠ 0) : ∃ C, IsCompact C ∧ μ C ≠ 0 := by
  by_contra hc
  push Not at hc
  apply h
  rw [← Measure.measure_univ_eq_zero, ← iUnion_compactCovering]
  exact measure_iUnion_null fun n => hc _ (isCompact_compactCovering Γ n)

theorem fin_cpt (lam ν : Measure Γ) [IsFiniteMeasureOnCompacts lam] [IsProbabilityMeasure ν] (J : Set Γ)
    (hJ : IsCompact J) (hν : ∀ᵐ κ ∂ν, κ ∈ J) (φ ψ : Γ × Γ → Γ) (hφ : Measurable φ) (hψ : Continuous ψ)
    (hx : ∀ x, x.1 = ψ (φ x, x.2)) (C : Set Γ) (hC : IsCompact C) : (lam.prod ν).map φ C ≠ ⊤ := by
  rw [Measure.map_apply hφ hC.measurableSet]
  have h2 : ∀ᵐ x ∂(lam.prod ν), x.2 ∈ J := Measure.quasiMeasurePreserving_snd.ae hν
  have hle : (lam.prod ν) (φ ⁻¹' C) ≤ (lam.prod ν) ((ψ '' (C ×ˢ J)) ×ˢ univ) := by
    apply measure_mono_ae
    filter_upwards [h2] with x hx2 hx1
    exact ⟨⟨(φ x, x.2), ⟨hx1, hx2⟩, (hx x).symm⟩, trivial⟩
  refine ne_top_of_le_ne_top ?_ hle
  rw [Measure.prod_prod, measure_univ, mul_one]
  exact ((hC.prod hJ).image hψ).measure_lt_top.ne

theorem inv_m (m : Measure Γ) (p κ : Γ) (h1 : m.map (p * ·) = m) (h2 : m.map (· * κ) = m) :
    m.map (fun g => p * g * κ) = m := by
  have : (fun g => p * g * κ) = (· * κ) ∘ (p * ·) := rfl
  rw [this, ← Measure.map_map (measurable_mul_const κ) (measurable_const_mul p), h1, h2]

theorem chg (lam ν lam' ν' : Measure Γ) [SFinite lam] [SFinite ν] (a b : Γ → Γ) (ha : Measurable a)
    (hb : Measurable b) (h1 : lam.map a = lam') (h2 : ν.map b = ν') (H : Γ × Γ → ℝ≥0∞) (hH : Measurable H) :
    ∫⁻ x, H (a x.1, b x.2) ∂(lam.prod ν) = ∫⁻ y, H y ∂(lam'.prod ν') := by
  subst h1 h2
  rw [Measure.map_prod_map _ _ ha hb, lintegral_map hH (ha.prodMap hb)]
  rfl

theorem star (m lam ν : Measure Γ) [SFinite m] [SFinite lam] [SFinite ν] (P J : Subgroup Γ)
    (hPJ : ∀ g, ∃ p ∈ P, ∃ κ ∈ J, g = p * κ) (hl : ∀ᵐ p ∂lam, p ∈ P) (hν : ∀ᵐ κ ∂ν, κ ∈ J)
    (hJ : ∀ κ ∈ J, ν.map (· * κ) = ν ∧ m.map (· * κ) = m)
    (hP : ∀ p ∈ P, m.map (p * ·) = m ∧ lam.map (p * ·) = lam)
    (f h : Γ → ℝ≥0∞) (hf : Measurable f) (hh : Measurable h) :
    ∫⁻ g, h g * ∫⁻ x, f (x.1 * g * x.2) ∂(lam.prod ν) ∂m
      = (∫⁻ g, f g ∂m) * ∫⁻ x, h (x.1⁻¹ * x.2⁻¹) ∂(lam.prod ν) := by
  have hae : ∀ᵐ x ∂(lam.prod ν), x.1 ∈ P ∧ x.2 ∈ J :=
    (Measure.quasiMeasurePreserving_fst.ae hl).and (Measure.quasiMeasurePreserving_snd.ae hν)
  calc ∫⁻ g, h g * ∫⁻ x, f (x.1 * g * x.2) ∂(lam.prod ν) ∂m
      = ∫⁻ g, ∫⁻ x, h g * f (x.1 * g * x.2) ∂(lam.prod ν) ∂m := by
        refine lintegral_congr fun g => ?_
        rw [lintegral_const_mul]
        fun_prop
    _ = ∫⁻ x, ∫⁻ g, h g * f (x.1 * g * x.2) ∂m ∂(lam.prod ν) := by
        refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
        unfold Function.uncurry
        fun_prop
    _ = ∫⁻ x, ∫⁻ g, h (x.1⁻¹ * g * x.2⁻¹) * f g ∂m ∂(lam.prod ν) := by
        refine lintegral_congr_ae ?_
        filter_upwards [hae] with x hx
        have hi := inv_m m x.1 x.2 (hP _ hx.1).1 (hJ _ hx.2).2
        have hF : Measurable fun g => h (x.1⁻¹ * g * x.2⁻¹) * f g := by fun_prop
        conv_rhs => rw [← hi]
        rw [lintegral_map hF (by fun_prop)]
        refine lintegral_congr fun g => ?_
        congr 2
        group
    _ = ∫⁻ g, ∫⁻ x, h (x.1⁻¹ * g * x.2⁻¹) * f g ∂(lam.prod ν) ∂m := by
        refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
        unfold Function.uncurry
        fun_prop
    _ = ∫⁻ g, (∫⁻ x, h (x.1⁻¹ * x.2⁻¹) ∂(lam.prod ν)) * f g ∂m := by
        refine lintegral_congr fun g => ?_
        rw [lintegral_mul_const _ (by fun_prop)]
        congr 1
        obtain ⟨p, hp, κ, hκ, rfl⟩ := hPJ g
        rw [← chg lam ν lam ν (p⁻¹ * ·) (· * κ⁻¹) (by fun_prop) (by fun_prop) (hP _ (P.inv_mem hp)).2
          (hJ _ (J.inv_mem hκ)).1 (fun y => h (y.1⁻¹ * y.2⁻¹)) (by fun_prop)]
        refine lintegral_congr fun x => ?_
        congr 1
        group
    _ = _ := by
        rw [lintegral_const_mul _ hf, mul_comm]

theorem dil (lam ν : Measure Γ) [SFinite lam] [SFinite ν] (p κ : Γ) (c : ℝ≥0∞) (h1 : lam.map (· * p) = c • lam)
    (h2 : ν.map (κ * ·) = ν) (f : Γ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x, f (x.1 * (p * κ) * x.2) ∂(lam.prod ν) = c * ∫⁻ x, f (x.1 * x.2) ∂(lam.prod ν) := by
  have := chg lam ν (c • lam) ν (· * p) (κ * ·) (by fun_prop) (by fun_prop) h1 h2 (fun y => f (y.1 * y.2)) (by fun_prop)
  rw [Measure.prod_smul_left, lintegral_smul_measure] at this
  rw [smul_eq_mul] at this
  rw [← this]
  refine lintegral_congr fun x => ?_
  congr 1
  group

end GeneralLinearForms.GodementJacquet.IwasawaIntegrationFormula₂
