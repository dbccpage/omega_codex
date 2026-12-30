import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.BandIdentity.DominatedSeries

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.BandIdentityComparison
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem logDet_rational (l : AllIdeleLogNormProperties) (γ : GL (Fin m) k) : lnd (rat γ : G k m) = 0 := by
  unfold lnd
  have e : GeneralLinearGroup.det (rat γ : G k m) =
      Units.map (algebraMap k (Ad k)).toMonoidHom (GeneralLinearGroup.det γ) := by
    ext1
    simp only [Matrix.GeneralLinearGroup.val_det_apply, Units.coe_map]
    exact (RingHom.map_det (algebraMap k (Ad k)) γ.val).symm
  rw [e, (l k).rat]

theorem measurableSet_logDet_mem_Icc (l : AllIdeleLogNormProperties) (a b : ℝ) : MeasurableSet {h : G k m | lnd h ∈ Set.Icc a b} :=
  (logDet_continuous l).measurable measurableSet_Icc

theorem bshift [AdeleTopologyProperties k] (K : AdelicBasicFacts) (f : G k m → ℂ) (hf : Measurable f) (hi : IsInvariantRationalUnipotentFromRow m f) (y : G k m) (a b : ℝ) :
    bd (fun h => f (h * y)) a b = bd f (a + lnd y) (b + lnd y) := by
  set s : Set (G k m) := {h | lnd h ∈ Set.Icc (a + lnd y) (b + lnd y)} with hs
  have hsm : MeasurableSet s := measurableSet_logDet_mem_Icc K.ln _ _
  have hE : Measurable (s.indicator f) := hf.indicator hsm
  have h1 : bd f (a + lnd y) (b + lnd y) = ∫ h, s.indicator f h ∂qm k m m := (integral_indicator hsm).symm
  have h2 : bd (fun h => f (h * y)) a b = ∫ h, s.indicator f (h * y) ∂qm k m m := by
    unfold bd
    rw [← integral_indicator (measurableSet_logDet_mem_Icc K.ln a b)]
    refine integral_congr_ae (ae_of_all _ fun h => ?_)
    have : h * y ∈ s ↔ h ∈ {h : G k m | lnd h ∈ Set.Icc a b} := by
      simp only [hs, Set.mem_setOf_eq, Set.mem_Icc, logDet_mul_eq_add₂ K.ln]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    by_cases hh : h ∈ {h : G k m | lnd h ∈ Set.Icc a b}
    · simp only [Set.indicator_of_mem hh, Set.indicator_of_mem (this.mpr hh)]
    · simp only [Set.indicator_of_notMem hh, Set.indicator_of_notMem (fun h' => hh (this.mp h'))]
  rw [h1, h2]
  have := (K.trans _ _ (qm k m m) (qm k m m) (fun h => s.indicator f (h * y)) (s.indicator f) 1 one_pos
    (hE.comp (continuous_mul_const y).measurable) hE fun H hH _ => by
      rw [ENNReal.ofReal_one, one_mul]
      exact ((K.right k m m (fun g => H (s.indicator f g)) (hH.comp hE) fun γ g hγ => by
        simp only [Set.indicator_apply, hs, Set.mem_setOf_eq, logDet_mul_eq_add₂ K.ln, logDet_rational K.ln, zero_add, hi γ g hγ]).1 y)).2
  simpa using this

theorem tr_cont (v : Pl k) (F : G k m → ℂ) (hF : Continuous F) (μ : GL (Fin m) (v.adicCompletion k) →₀ ℂ) :
    Continuous fun h => μ.sum fun x c => c * F (h * finitePlaceEmbedding v x) := by
  unfold Finsupp.sum
  exact continuous_finset_sum _ fun x _ => continuous_const.mul (hF.comp (continuous_mul_const _))

theorem tr_inv (v : Pl k) (F : G k m → ℂ) (hF : IsInvariantRationalUnipotentFromRow m F) (μ : GL (Fin m) (v.adicCompletion k) →₀ ℂ) :
    IsInvariantRationalUnipotentFromRow m fun h => μ.sum fun x c => c * F (h * finitePlaceEmbedding v x) := fun γ g hγ => by
  simp only [mul_assoc, hF γ _ hγ]

theorem tr_bd (K : AdelicBasicFacts) (v : Pl k) (F : G k m → ℂ) (μ : GL (Fin m) (v.adicCompletion k) →₀ ℂ) (r : ℝ)
    (hr : ∀ x ∈ μ.support, ‖x.val.det‖ = r) (ν b C : ℝ) (hb : ∀ h, lnd h ≤ b → ‖F h‖ ≤ C * Real.exp (ν * lnd h))
    (h : G k m) (hh : lnd h + Real.log r ≤ b) :
    ‖μ.sum fun x c => c * F (h * finitePlaceEmbedding v x)‖ ≤ (μ.sum fun _ c => ‖c‖) * (C * Real.exp (ν * (lnd h + Real.log r))) := by
  unfold Finsupp.sum
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x hx => ?_)
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have e : lnd (h * finitePlaceEmbedding v x) = lnd h + Real.log r := by rw [logDet_mul_eq_add₂ K.ln, logDet_localEmbed_eq_log_norm_det K.cmp K.ln, hr x hx]
  have := hb (h * finitePlaceEmbedding v x) (by rw [e]; exact hh)
  rwa [e] at this

theorem ser [AdeleTopologyProperties k] (K : AdelicBasicFacts) (hm : 0 < m) (P : ℕ → G k m → ℂ) (hP : ∀ j, Continuous (P j)) (φ : G k m → ℂ) (hφ : Continuous φ)
    (a b : ℝ) (c : ℕ → ℝ) (hc : Summable c) (hb : ∀ j h, lnd h ∈ Set.Icc a b → ‖P j h * φ h‖ ≤ c j) :
    IntegrableOn (fun h => (∑' j, P j h) * φ h) {h | lnd h ∈ Set.Icc a b} (qm k m m) ∧
    HasSum (fun j => bd (fun h => P j h * φ h) a b) (bd (fun h => (∑' j, P j h) * φ h) a b) := by
  haveI : IsFiniteMeasure ((qm k m m).restrict {h | lnd h ∈ Set.Icc a b}) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (K.band k m hm).1 a b⟩
  have := ds ((qm k m m).restrict {h | lnd h ∈ Set.Icc a b}) (fun j h => P j h * φ h) c
    (fun j => ((hP j).mul hφ).aestronglyMeasurable)
    (fun j => ae_restrict_of_forall_mem (measurableSet_logDet_mem_Icc K.ln a b) fun h hh => hb j h hh) hc
  simp only [tsum_mul_right] at this
  exact this

end GeneralLinearForms.Proofs₂.BandIdentityComparison
