import Gln.AutomorphicForms.GeneralLinear.Proofs.MatrixZetaIntegrals.Convergence.AdelicDecayIntegral

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.MatrixZetaConvergence
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MatrixZetaIntegrals

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ}

variable (k n) in
abbrev X : Type := (Fin n → (Ad k)ˣ) × (Fin (n * n) → Ad k)
variable (k n) in
def muX : Measure (X k n) := (Measure.pi fun _ => Measure.haar).prod (muP k (Fin (n * n)))

def MajorantWeight (P₁ P₂ : ℕ) (τ : ℝ) (ξ : X k n) : ℝ≥0∞ :=
  (∏ i, ENNReal.ofReal (gz P₂ 1 (ξ.1 i).val * Real.exp (τ * ln (ξ.1 i)))) * ∏ p, ENNReal.ofReal (gz P₁ 1 (ξ.2 p))

theorem m1 (B : AdeleComponentProperties k) (hl : IdeleLogNormProperties k) (P₂ : ℕ) (τ : ℝ) :
    Measurable fun a : (Ad k)ˣ => ENNReal.ofReal (gz P₂ 1 a.val * Real.exp (τ * ln a)) :=
  (((measurable_decayFunction B P₂ 1).comp Units.continuous_val.measurable).mul
    (Real.continuous_exp.comp (continuous_const.mul hl.cont)).measurable).ennreal_ofReal

theorem measurable_majorantWeight (B : AdeleComponentProperties k) (hl : IdeleLogNormProperties k) (P₁ P₂ : ℕ) (τ : ℝ) : Measurable (MajorantWeight (k := k) (n := n) P₁ P₂ τ) :=
  (Finset.measurable_prod _ fun i _ => (m1 B hl P₂ τ).comp ((measurable_pi_apply i).comp measurable_fst)).mul
    (Finset.measurable_prod _ fun p _ => (measurable_decayFunction B P₁ 1).ennreal_ofReal.comp ((measurable_pi_apply p).comp measurable_snd))

theorem lintegral_Aw_of_lintegral_gz_lt_top (B : AdeleComponentProperties k) (hl : IdeleLogNormProperties k) [(muA k).IsAddHaarMeasure] (P₁ P₂ : ℕ) (τ : ℝ)
    (h1 : ∫⁻ a, ENNReal.ofReal (gz P₁ 1 a) ∂muA k < ⊤)
    (h2 : ∫⁻ a : (Ad k)ˣ, ENNReal.ofReal (gz P₂ 1 a.val * Real.exp (τ * ln a)) ∂Measure.haar < ⊤) :
    ∫⁻ ξ, MajorantWeight (n := n) P₁ P₂ τ ξ ∂muX k n < ⊤ := by
  unfold MajorantWeight muX muP
  rw [lintegral_prod_mul
    (f := fun t : Fin n → (Ad k)ˣ => ∏ i, ENNReal.ofReal (gz P₂ 1 (t i).val * Real.exp (τ * ln (t i))))
    (g := fun x : Fin (n * n) → Ad k => ∏ p, ENNReal.ofReal (gz P₁ 1 (x p)))
    (Finset.measurable_prod _ fun i _ => (m1 B hl P₂ τ).comp (measurable_pi_apply i)).aemeasurable
    (Finset.measurable_prod _ fun p _ => (measurable_decayFunction B P₁ 1).ennreal_ofReal.comp (measurable_pi_apply p)).aemeasurable,
    GeneralLinearForms.Proofs₂.TorusIntegralRootProduct.lint_pi _ n (fun _ a => ENNReal.ofReal (gz P₂ 1 a.val * Real.exp (τ * ln a))) (fun _ => m1 B hl P₂ τ),
    GeneralLinearForms.Proofs₂.TorusIntegralRootProduct.lint_pi _ (n * n) (fun _ a => ENNReal.ofReal (gz P₁ 1 a)) (fun _ => (measurable_decayFunction B P₁ 1).ennreal_ofReal)]
  exact ENNReal.mul_lt_top (ENNReal.prod_lt_top fun _ _ => h2) (ENNReal.prod_lt_top fun _ _ => h1)

theorem continuous_Mx_snd_fst : Continuous fun ξ : X k n => Mx ξ.2 ξ.1 := by
  refine continuous_matrix fun i j => ?_
  show Continuous fun ξ : X k n => if i = j then (ξ.1 i).val else if i < j then ξ.2 (finProdFinEquiv (i, j)) else 0
  split_ifs
  · exact Units.continuous_val.comp ((continuous_apply i).comp continuous_fst)
  · exact (continuous_apply _).comp continuous_snd
  · exact continuous_const

def TriangularIncidenceSet (C : ℝ) : Set (X k n × G k n) := {p | (p.2⁻¹).val * Mx p.1.2 p.1.1 ∈ Units.val '' (BoundedEntriesSet₂ C : Set (G k n))}

theorem measurableSet_triangularIncidenceSet (ho : OmApi k n) (C : ℝ) : MeasurableSet (TriangularIncidenceSet (k := k) (n := n) C) := by
  have hc : IsClosed (Units.val '' (BoundedEntriesSet₂ C : Set (G k n))) := ((ho.cpt C).image Units.continuous_val).isClosed
  have hf : Continuous fun p : X k n × G k n => (p.2⁻¹).val * Mx p.1.2 p.1.1 :=
    (Units.continuous_val.comp (continuous_inv.comp continuous_snd)).matrix_mul (continuous_Mx_snd_fst.comp continuous_fst)
  exact (hc.preimage hf).measurableSet

theorem lintegral_triangularIncidenceSet_le (ho : OmApi k n) (C : ℝ) (ξ : X k n) :
    ∫⁻ g, (TriangularIncidenceSet C).indicator (fun _ => (1 : ℝ≥0∞)) (ξ, g) ∂Measure.haar ≤ (Measure.haar : Measure (G k n)) (BoundedEntriesSet₂ (n * C * C)) := by
  by_cases he : ∃ g₀, (ξ, g₀) ∈ TriangularIncidenceSet (k := k) (n := n) C
  · obtain ⟨g₀, o₀, ho₀, e₀⟩ := he
    have hm : MeasurableSet ((fun h => g₀⁻¹ * h) ⁻¹' (BoundedEntriesSet₂ (n * C * C) : Set (G k n))) :=
      (measurable_const_mul _) (ho.cpt _).measurableSet
    calc _ ≤ ∫⁻ g, ((fun h => g₀⁻¹ * h) ⁻¹' (BoundedEntriesSet₂ (n * C * C) : Set (G k n))).indicator (fun _ => (1 : ℝ≥0∞)) g ∂Measure.haar := by
          refine lintegral_mono fun g => ?_
          by_cases hg : (ξ, g) ∈ TriangularIncidenceSet (k := k) (n := n) C
          · obtain ⟨o, hoo, e⟩ := id hg
            have e1 : g * o = g₀ * o₀ := by
              apply Units.ext
              rw [Units.val_mul, Units.val_mul, e, e₀]
              simp only [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
            have e2 : g₀⁻¹ * g = o₀ * o⁻¹ := by
              rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← e1, mul_inv_cancel_right]
            rw [Set.indicator_of_mem hg, Set.indicator_of_mem]
            show g₀⁻¹ * g ∈ (BoundedEntriesSet₂ (n * C * C) : Set (G k n))
            rw [e2]
            exact (ho.mul C C o₀ ho₀).2 _ (ho.mul C C o hoo).1
          · rw [Set.indicator_of_notMem hg]; exact zero_le
      _ = _ := by rw [lintegral_indicator_const hm, one_mul, measure_preimage_mul]
  · have : ∀ g, (TriangularIncidenceSet C).indicator (fun _ => (1 : ℝ≥0∞)) (ξ, g) = 0 := fun g =>
      Set.indicator_of_notMem (fun h => he ⟨g, h⟩) _
    simp [this]

def ZetaMajorant (P₁ P₂ : ℕ) (τ C : ℝ) (g : G k n) : ℝ≥0∞ :=
  ∫⁻ ξ, MajorantWeight P₁ P₂ τ ξ * (TriangularIncidenceSet C).indicator (fun _ => (1 : ℝ≥0∞)) (ξ, g) ∂muX k n

theorem Ps_int (B : AdeleComponentProperties k) (hl : IdeleLogNormProperties k) (ho : OmApi k n) [(muA k).IsAddHaarMeasure] (P₁ P₂ : ℕ) (τ C : ℝ) :
    ∫⁻ g : G k n, ZetaMajorant P₁ P₂ τ C g ∂Measure.haar ≤
      (∫⁻ ξ, MajorantWeight (n := n) P₁ P₂ τ ξ ∂muX k n) * (Measure.haar : Measure (G k n)) (BoundedEntriesSet₂ (n * C * C)) := by
  unfold ZetaMajorant
  have hm : Measurable fun p : X k n × G k n => MajorantWeight P₁ P₂ τ p.1 * (TriangularIncidenceSet C).indicator (fun _ => (1 : ℝ≥0∞)) p :=
    ((measurable_majorantWeight B hl P₁ P₂ τ).comp measurable_fst).mul (measurable_const.indicator (measurableSet_triangularIncidenceSet ho C))
  have : SFinite (muX k n) := by unfold muX muP; infer_instance
  rw [lintegral_lintegral_swap (f := fun g ξ => MajorantWeight P₁ P₂ τ ξ * (TriangularIncidenceSet C).indicator (fun _ => (1 : ℝ≥0∞)) (ξ, g))
    (hm.comp measurable_swap).aemeasurable, ← lintegral_mul_const'' _ (measurable_majorantWeight B hl P₁ P₂ τ).aemeasurable]
  refine lintegral_mono fun ξ => ?_
  have hm2 : Measurable fun g : G k n => (TriangularIncidenceSet C).indicator (fun _ => (1 : ℝ≥0∞)) (ξ, g) :=
    (measurable_const.indicator (measurableSet_triangularIncidenceSet ho C)).comp measurable_prodMk_left
  rw [lintegral_const_mul _ hm2]
  gcongr
  exact lintegral_triangularIncidenceSet_le ho C ξ

end GeneralLinearForms.Proofs₂.MatrixZetaConvergence
