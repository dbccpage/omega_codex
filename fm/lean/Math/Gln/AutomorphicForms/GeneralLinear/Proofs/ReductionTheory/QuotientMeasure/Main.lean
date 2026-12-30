import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.QuotientMeasure.DiscreteSubgroup

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdelicQuotientMeasure
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

theorem lintegral_eq_setLIntegral_tsum {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n p : ℕ} (D : Set (G k n)) (hD : MeasurableSet D)
    (hu : ∀ g, ∃! γ : {γ : GL (Fin n) k // IsUnipotentFromRow p γ}, (rat γ.1 : G k n) * g ∈ D)
    (hinv : ∀ γ : GL (Fin n) k, IsUnipotentFromRow p γ → IsUnipotentFromRow p γ⁻¹) [Countable {γ : GL (Fin n) k // IsUnipotentFromRow p γ}]
    (f : G k n → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ g, f g ∂Measure.haar = ∫⁻ g in D, ∑' γ : {γ : GL (Fin n) k // IsUnipotentFromRow p γ}, f (rat γ.1 * g) ∂Measure.haar := by
  have hone : ∀ g, ∑' γ : {γ : GL (Fin n) k // IsUnipotentFromRow p γ}, D.indicator (fun _ => (1 : ℝ≥0∞)) (rat γ.1 * g) = 1 := by
    intro g
    obtain ⟨γ0, h0, hu0⟩ := hu g
    rw [tsum_eq_single γ0 (fun b hb => Set.indicator_of_notMem (fun hb' => hb (hu0 b hb')) _),
      Set.indicator_of_mem h0]
  have hm : ∀ γ : G k n, Measurable fun g : G k n => γ * g := fun γ => measurable_const_mul γ
  let e : {γ : GL (Fin n) k // IsUnipotentFromRow p γ} ≃ {γ : GL (Fin n) k // IsUnipotentFromRow p γ} :=
    ⟨fun γ => ⟨γ.1⁻¹, hinv _ γ.2⟩, fun γ => ⟨γ.1⁻¹, hinv _ γ.2⟩, fun γ => by simp, fun γ => by simp⟩
  calc ∫⁻ g, f g ∂Measure.haar
      = ∫⁻ g, ∑' γ : {γ : GL (Fin n) k // IsUnipotentFromRow p γ}, D.indicator (fun _ => (1 : ℝ≥0∞)) (rat γ.1 * g) * f g
          ∂Measure.haar := by
        congr 1; funext g; rw [ENNReal.tsum_mul_right, hone, one_mul]
    _ = ∑' γ : {γ : GL (Fin n) k // IsUnipotentFromRow p γ}, ∫⁻ g, D.indicator (fun _ => (1 : ℝ≥0∞)) (rat γ.1 * g) * f g
          ∂Measure.haar :=
        lintegral_tsum fun γ => (((measurable_const.indicator hD).comp (hm _)).mul hf).aemeasurable
    _ = ∑' γ : {γ : GL (Fin n) k // IsUnipotentFromRow p γ}, ∫⁻ g in D, f ((rat γ.1)⁻¹ * g) ∂Measure.haar := by
        congr 1; funext γ
        rw [← lintegral_indicator hD]
        refine Eq.trans ?_ (lintegral_mul_left_eq_self (D.indicator fun h => f ((rat γ.1)⁻¹ * h)) (rat γ.1))
        congr 1; funext g
        by_cases h : rat γ.1 * g ∈ D <;> simp [h]
    _ = ∫⁻ g in D, ∑' γ : {γ : GL (Fin n) k // IsUnipotentFromRow p γ}, f ((rat γ.1)⁻¹ * g) ∂Measure.haar :=
        (lintegral_tsum fun γ => (hf.comp (hm _)).aemeasurable).symm
    _ = _ := by
        congr 1; funext g
        refine Eq.trans ?_ (Equiv.tsum_eq e (fun γ : {γ : GL (Fin n) k // IsUnipotentFromRow p γ} => f (rat γ.1 * g)))
        congr 1

theorem main : AdelicAnalysis.St_sa → St_mat → St_fd → ReductionTheoryDef4 := by
  intro hsa hmat hfd k _ _ _ n p
  have hM := hmat k n
  haveI hc := count k n p
  obtain ⟨hD, hfdu⟩ := hfd (G k n) ((Subgroup.closure {γ : GL (Fin n) k | IsUnipotentFromRow p γ}).map rat) (nbhd hsa k n p hM)
  have hu : ∀ g, ∃! γ : {γ : GL (Fin n) k // IsUnipotentFromRow p γ}, (rat γ.1 : G k n) * g ∈
      fd ((Subgroup.closure {γ : GL (Fin n) k | IsUnipotentFromRow p γ}).map rat) := by
    intro g
    obtain ⟨⟨x, hx⟩, h1, h2⟩ := hfdu g
    obtain ⟨γ, hq, rfl⟩ := (mem_map_closure_mirabolic_iff p hM x).1 hx
    refine ⟨⟨γ, hq⟩, h1, fun δ hδ => Subtype.ext (rat_inj hsa ?_)⟩
    have := h2 ⟨rat δ.1, (mem_map_closure_mirabolic_iff p hM _).2 ⟨δ.1, δ.2, rfl⟩⟩ hδ
    exact congrArg Subtype.val this
  have hq : qm k n p = Measure.haar.restrict (fd ((Subgroup.closure {γ : GL (Fin n) k | IsUnipotentFromRow p γ}).map rat)) := rfl
  refine ⟨hc, ?_, fun f hf => ?_, _, hD, hq, hu⟩
  · rw [hq]; infer_instance
  · rw [hq]; exact lintegral_eq_setLIntegral_tsum _ hD hu (fun γ h => (hM.qs p).2.2 γ h) f hf
