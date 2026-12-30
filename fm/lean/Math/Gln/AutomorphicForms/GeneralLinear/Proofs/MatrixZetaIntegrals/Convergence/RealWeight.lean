import Gln.AutomorphicForms.GeneralLinear.Proofs.MatrixZetaIntegrals.Convergence.Majorant

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.MatrixZetaConvergence
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MatrixZetaIntegrals
open GeneralLinearForms.Proofs₂.ReductionTorusIntegral (box_meas)

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ}

theorem Ps_ge (B : AdeleComponentProperties k) (hl : IdeleLogNormProperties k) (ho : OmApi k n) [(muA k).IsAddHaarMeasure]
    (hsc : ∀ a : (Ad k)ˣ, (muA k).map (a.val * ·) = ENNReal.ofReal (Real.exp (-ln a)) • muA k)
    (P₁ P₂ : ℕ) (τ C : ℝ) (g : G k n) (t₀ : Fin n → (Ad k)ˣ) (V : Set (Fin n → (Ad k)ˣ)) (hV : MeasurableSet V) (s : (Ad k)ˣ)
    (a : (Fin n → (Ad k)ˣ) → Fin (n * n) → Ad k) (L : ℝ≥0∞)
    (H : ∀ c ∈ V, ∀ x : Fin (n * n) → Ad k, (∀ p, (s⁻¹).val * (x p - a c p) ∈ box 1) →
      ((t₀ * c, x), g) ∈ TriangularIncidenceSet (k := k) (n := n) C ∧ L ≤ MajorantWeight P₁ P₂ τ (t₀ * c, x)) :
    L * (ENNReal.ofReal (Real.exp (ln s)) * muA k (box 1)) ^ (n * n) * (Measure.pi fun _ => Measure.haar) V ≤ ZetaMajorant P₁ P₂ τ C g := by
  have hm : Measurable fun ξ : X k n => MajorantWeight P₁ P₂ τ ξ * (TriangularIncidenceSet C).indicator (fun _ => (1 : ℝ≥0∞)) (ξ, g) :=
    (measurable_majorantWeight B hl P₁ P₂ τ).mul ((measurable_const.indicator (measurableSet_triangularIncidenceSet ho C)).comp measurable_prodMk_right)
  have : SFinite (muP k (Fin (n * n))) := by unfold muP; infer_instance
  unfold ZetaMajorant muX
  rw [lintegral_prod _ hm.aemeasurable]
  set m : ℝ≥0∞ := ENNReal.ofReal (Real.exp (ln s)) * muA k (box 1) with hmdef
  have hVm : MeasurableSet ((fun t => t₀⁻¹ * t) ⁻¹' V) := (measurable_const_mul _) hV
  calc L * m ^ (n * n) * (Measure.pi fun _ => Measure.haar) V
      = ∫⁻ t, ((fun t => t₀⁻¹ * t) ⁻¹' V).indicator (fun _ => L * m ^ (n * n)) t ∂(Measure.pi fun _ => Measure.haar) := by
        rw [lintegral_indicator_const hVm, measure_preimage_mul]
    _ ≤ _ := by
        refine lintegral_mono fun t => ?_
        by_cases ht : t ∈ (fun t => t₀⁻¹ * t) ⁻¹' V
        · rw [Set.indicator_of_mem ht]
          have et : t = t₀ * (t₀⁻¹ * t) := by simp
          set c := t₀⁻¹ * t with hc
          have hS : ∀ p, MeasurableSet {z : Ad k | (s⁻¹).val * (z - a c p) ∈ box 1} := fun p =>
            (continuous_const.mul (continuous_id.sub continuous_const)).measurable (box_meas B 1)
          have hSm : MeasurableSet (Set.pi Set.univ fun p => {z : Ad k | (s⁻¹).val * (z - a c p) ∈ box 1}) :=
            MeasurableSet.univ_pi hS
          calc L * m ^ (n * n) = ∫⁻ x, (Set.pi Set.univ fun p => {z : Ad k | (s⁻¹).val * (z - a c p) ∈ box 1}).indicator
                (fun _ => L) x ∂muP k (Fin (n * n)) := by
                rw [lintegral_indicator_const hSm]
                unfold muP
                rw [Measure.pi_pi]
                simp only [measure_affine_preimage_box B hl hsc, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hmdef]
            _ ≤ _ := by
                refine lintegral_mono fun x => ?_
                by_cases hx : x ∈ Set.pi Set.univ fun p => {z : Ad k | (s⁻¹).val * (z - a c p) ∈ box 1}
                · obtain ⟨h1, h2⟩ := H c ht x fun p => hx p (Set.mem_univ p)
                  rw [← et] at h1 h2
                  rw [Set.indicator_of_mem hx, Set.indicator_of_mem h1, mul_one]
                  exact h2
                · rw [Set.indicator_of_notMem hx]; exact zero_le
        · rw [Set.indicator_of_notMem ht]; exact zero_le

def AwR (P₁ P₂ : ℕ) (τ : ℝ) (ξ : X k n) : ℝ :=
  (∏ i, gz P₂ 1 (ξ.1 i).val * Real.exp (τ * ln (ξ.1 i))) * ∏ p, gz P₁ 1 (ξ.2 p)

theorem decayFunction_nonneg₂ (N : ℕ) (M : (Ad k)ˣ) (a : Ad k) : 0 ≤ gz N M a := by
  unfold gz; split_ifs
  · positivity
  · exact le_rfl

theorem majorantWeight_eq_ofReal (P₁ P₂ : ℕ) (τ : ℝ) (ξ : X k n) : MajorantWeight P₁ P₂ τ ξ = ENNReal.ofReal (AwR P₁ P₂ τ ξ) := by
  unfold MajorantWeight AwR
  rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => mul_nonneg (decayFunction_nonneg₂ _ _ _) (Real.exp_pos _).le),
    ENNReal.ofReal_prod_of_nonneg fun i _ => mul_nonneg (decayFunction_nonneg₂ _ _ _) (Real.exp_pos _).le,
    ENNReal.ofReal_prod_of_nonneg fun i _ => decayFunction_nonneg₂ _ _ _]

end GeneralLinearForms.Proofs₂.MatrixZetaConvergence
