import Gln.AutomorphicForms.GeneralLinear.Proofs.GlobalArchimedeanVectors.ClassData

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ContDiff ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.GlobalArchimedeanVectors_cjC
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.PoincareParseval

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem sf {ν : Measure (GL (Fin n) 𝕜)} (h : IsBiInvariantHaarMeasure ν) : SFinite ν := by
  have := h.1
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  have : LocallyCompactSpace (Matrix (Fin n) (Fin n) 𝕜) := inferInstanceAs (LocallyCompactSpace (_ → _ → _))
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) 𝕜) := inferInstanceAs (SecondCountableTopology (_ → _ → _))
  have : SecondCountableTopology (GL (Fin n) 𝕜) := sc_units _
  infer_instance

theorem cci {ν : Measure (GL (Fin n) 𝕜)} (h : IsBiInvariantHaarMeasure ν) {α : GL (Fin n) 𝕜 → ℂ} (hα : IsContinuousCompactSupport₅ α) : Integrable α ν := by
  have := h.1
  exact hα.1.integrable_of_hasCompactSupport hα.2

theorem cc_star {α : GL (Fin n) 𝕜 → ℂ} (hα : IsContinuousCompactSupport₅ α) : IsContinuousCompactSupport₅ fun x => conj (α x⁻¹) :=
  ⟨continuous_conj.comp (hα.1.comp continuous_inv), (hα.2.comp_homeomorph (Homeomorph.inv _)).comp_left (g := conj) (map_zero _)⟩

theorem main : ConverseTheoremPreliminaries.St_base → ConverseTheoremPreliminaries.SliceMeasureIntegration → SmoothVectors₃.LevelEigenspaceClosed → ClassAdmissibility.ClassInnerProductProperties → PoincareParseval.AllPlaceFactorProperties → GlobalArchimedeanVectors.ArchimedeanConvolutionPreservesLevel := by
  intro b slz hsp ipT hpc k _ _ _ 𝕜 _ P n ν α hP hν hα
  have A := hpc k 𝕜 P n
  have := sf hν
  have hj : Measurable (P.j : GL (Fin n) 𝕜 → G k n) := A.cont.1.measurable
  have lev : ∀ (w : AdelicBoundedContinuous k n) M x, Lev Set.univ M w → Lev Set.univ M (RightTranslationOperator₂ (P.j x) w) := fun w M x h => by
    rw [← (A.inf hP.fin).1 x]
    exact ((hsp k n 1 Set.univ Set.univ (fun _ => 0) M fun v hv => absurd trivial hv).2 w).2 _ h
  have one : ∀ α (hα : IsContinuousCompactSupport₅ α) (w : AdelicBoundedContinuous k n), (∀ M, Lev Set.univ M w → Lev Set.univ M (cb (cci hν hα) hj w)) ∧ ∀ η S a, In η S a w → In η S a (cb (cci hν hα) hj w) :=
    fun α hα w => ⟨fun M h => lev_cb_of_lev_translate _ hj w _ M fun x _ => lev w M x h, fun η S a h => in_cb_of_in_translate b _ hj w η S a (fun v hv => (h.2.2 v hv).1) fun x _ =>
      ((hsp k n η S ∅ a 1 fun v hv => (h.2.2 v hv).1).2 w).1 _ (fun u _ => (A.ap u (hP.fin u)).1 x) h⟩
  refine ⟨fun w => ⟨cb (cci hν hα) hj w, rfl, (one α hα w).1, (one α hα w).2, fun c => funext fun g => co_cb_eq_integral_co b _ hj c w g⟩, fun h φ hφ w hw => ?_⟩
  obtain ⟨w, rfl⟩ := exists_boundedContinuous_of_cuspForm hw.1
  refine ⟨fun hne => ?_, fun w' hw' => ?_⟩
  · obtain ⟨η, S, a, M, h1, h2, h3, h4⟩ := cl_data b _ _ hw
    exact h4 (cb (cci hν hα) hj w) M ((one α hα w).2 η S a h1) h2 ((one α hα w).1 M h3) hne
  · obtain ⟨w', rfl⟩ := exists_boundedContinuous_of_cuspForm hw'.1
    have := (slz k n h).1
    have := hν.1
    have := hν.2.2
    refine (ip_cb_left_eq_integral (cci hν hα) hj w w').trans (Eq.trans ?_ (innerProduct_convolution_right (cci hν (cc_star hα)) hj w w').symm)
    rw [← integral_inv_eq_self]
    congr 1
    funext x
    rw [Complex.conj_conj, (ipT k _ w w' hw hw').2.1, map_inv, inv_inv]

end GeneralLinearForms.Proofs₂.GlobalArchimedeanVectors_cjC
