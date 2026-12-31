import Gln.AutomorphicForms.GeneralLinear.Proofs.GlobalArchimedeanVectors.ConjugateClass
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanBounds.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ContDiff ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.ArchimedeanMeanAnnihilation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.PoincareParseval GeneralLinearForms.Proofs₂.GlobalArchimedeanVectors_cjC

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem tr (wk : ArchimedeanBounds.WeakInfinitesimalCharacterTranslates) {P : AdelicFactorPlace k 𝕜} (A : PlaceFactorProperties P n) {ν : Measure (GL (Fin n) 𝕜)} (hν : IsBiInvariantHaarMeasure ν) {l} {φ : G k n → ℂ} (h : WkI ν P.j l φ) (x : G k n) :
    WkI ν P.j l fun g => φ (g * x) := by
  borelize 𝕜
  have := ((wk 𝕜 n ν _ P.j φ l hν).2 h).1 (P.π x) (P.off x) fun h => A.commuteOfProjEqOne _ h (A.off.2.1 x)
  rwa [← A.commuteOfProjEqOne _ _ (A.off.2.1 x), A.off.2.2.2.2] at this

theorem mean (wk : ArchimedeanBounds.WeakInfinitesimalCharacterTranslates) {P : AdelicFactorPlace k 𝕜} (A : PlaceFactorProperties P n) {ν : Measure (GL (Fin n) 𝕜)} (hν : IsBiInvariantHaarMeasure ν) {l} {φ : AdelicBoundedContinuous k n} (h : WkI ν P.j l φ) (m : Measure (G k n)) [IsFiniteMeasure m]
    (β : G k n → ℂ) (hβ : Measurable β) (C : ℝ) (hC : ∀ y, ‖β y‖ ≤ C) : WkI ν P.j l fun g => ∫ y, β y * φ (g * y) ∂m := by
  refine ⟨h.1, fun F hF g => ?_⟩
  have := sf hν
  unfold AdaptedFunctions.cj
  rw [← fubini_integral_weighted_integral_swap (cci hν hF.1) m (fun y x => β y * φ (g * P.j x * y)) ((hβ.comp measurable_fst).mul (φ.continuous.measurable.comp
    (((A.cont.1.measurable.comp measurable_snd).const_mul g).mul measurable_fst))) (C * ‖φ‖) fun y x => by
      rw [norm_mul]; exact mul_le_mul (hC y) (φ.norm_coe_le_norm _) (norm_nonneg _) ((norm_nonneg _).trans (hC y))]
  refine (integral_congr_ae (.of_forall fun y => ?_)).trans (integral_zero _ _)
  have := (tr wk A hν h y).2 F hF g
  unfold AdaptedFunctions.cj at this
  beta_reduce
  simp only [mul_left_comm _ (β y)]
  rw [integral_const_mul, this, mul_zero]

def ConvolutionEvaluation {P : AdelicFactorPlace k 𝕜} (A : PlaceFactorProperties P n) {ν : Measure (GL (Fin n) 𝕜)} (hν : IsBiInvariantHaarMeasure ν) {F : GL (Fin n) 𝕜 → ℂ} (hF : IsContinuousCompactSupport₅ F) (g : G k n) : AdelicBoundedContinuous k n →ₗ[ℂ] ℂ where
  toFun w := AdaptedFunctions.cj ν P.j F w g
  map_add' w v := by
    unfold AdaptedFunctions.cj
    rw [← integral_add (itg (cci hν hF) A.cont.1.measurable w g) (itg (cci hν hF) A.cont.1.measurable v g)]
    simp only [BoundedContinuousFunction.coe_add, Pi.add_apply, mul_add]
  map_smul' c w := by
    unfold AdaptedFunctions.cj
    rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
    simp only [BoundedContinuousFunction.coe_smul, smul_eq_mul, mul_left_comm c]

theorem one (wk : ArchimedeanBounds.WeakInfinitesimalCharacterTranslates) (cjC : GlobalArchimedeanVectors.ArchimedeanConvolutionPreservesLevel) (no : ClassAdmissibility.St_no) (clX : ClassAdmissibility.ClassRightTranslate) (ipT : ClassAdmissibility.ClassInnerProductProperties) {P : AdelicFactorPlace k 𝕜} (f : Form k) (A : PlaceFactorProperties P f.n) (hP : P.Inf)
    {ν : Measure (GL (Fin f.n) 𝕜)} (hν : IsBiInvariantHaarMeasure ν) {l} (v₀ v : G k f.n → ℂ) (h₀ : InCuspidalClass f v₀) (hw : WkI ν P.j l v₀) (hv : InCuspidalClass f v) : WkI ν P.j l v := by
  borelize 𝕜
  refine ⟨hw.1, fun F hF g => ?_⟩
  by_contra hne
  have c1 := (cjC k 𝕜 P f.n ν F hP hν hF.1).2 f.pos f.φ f.cusp
  have c2 := (cjC k 𝕜 P f.n ν _ hP hν (cc_star hF.1)).2 f.pos f.φ f.cusp
  simp only [inv_inv, Complex.conj_conj] at c2
  have θC : InCuspidalClass f (AdaptedFunctions.cj ν P.j F v) := (c1 v hv).1 fun e => hne (congrFun e g)
  obtain ⟨x, hx⟩ := no k f v₀ _ h₀ θC
  have φC := clX k f v₀ x h₀
  have φW := tr wk A hν hw x
  rw [← (c2 _ φC).2 v hv] at hx
  have ψC : InCuspidalClass f _ := (c2 _ φC).1 fun e => hx (by rw [e]; simp [ip])
  have ψW := (((wk 𝕜 _ ν _ P.j _ l hν).2 φW).2 fun g => φC.1.cont.comp (continuous_const.mul A.cont.1)).1 _ (cc_star hF.1)
  refine (ipT k f _ _ ψC ψC).2.2 ?_
  rw [(c2 _ φC).2 _ ψC, show AdaptedFunctions.cj ν P.j F _ = 0 from funext (ψW.2 F hF)]
  simp [ip]

theorem main : ArchimedeanBounds.WeakInfinitesimalCharacterTranslates → GlobalArchimedeanVectors.ArchimedeanConvolutionPreservesLevel → PoincareParseval.AllPlaceFactorProperties → ClassAdmissibility.St_no → ClassAdmissibility.ClassRightTranslate → ClassAdmissibility.ClassInnerProductProperties → DeterminantOperators.TranslateIntegralHasLevel → NumberFieldPlaces.St_q1 → GlobalArchimedeanVectors.WeakInfinitesimalCharacterTransfer := by
  intro wk cjC hpc no clX ipT lvM hq k _ _ _ 𝕜 _ P f ν l hP hν
  have A := hpc k 𝕜 P f.n
  refine ⟨one wk cjC no clX ipT f A hP hν, fun g v hs hI hv => ?_, fun hl => ?_⟩
  · have := (hq k).2.1
    obtain ⟨u, a, a1, a2⟩ := hs.exists
    have hn : g.n = f.n := a2.1.symm.trans a1.1
    obtain ⟨n, pos, φ, hφ⟩ := g
    dsimp only at hn
    subst hn
    have : ∀ v, ∃ a, (∃ a, Sat v f.φ a ∧ Sat v φ a) → Sat v f.φ a ∧ Sat v φ a := fun v => by
      by_cases e : ∃ a, Sat v f.φ a ∧ Sat v φ a
      · exact e.imp fun a ha _ => ha
      · exact ⟨0, fun e' => absurd e' e⟩
    choose a ha using this
    have fin : {v : Pl k | ¬ ∃ a, Sat v f.φ a ∧ Sat v φ a}.Finite := hs
    have hS : ∀ v ∉ fin.toFinset, Sat v f.φ (a v) ∧ Sat v φ (a v) := fun v hv => ha v (by_contra fun e => hv (fin.mem_toFinset.2 e))
    obtain ⟨m, M, _, -, ⟨c1, -, c2⟩, -, c3⟩ := lvM k ⟨f.n, pos, φ, hφ⟩ fin.toFinset a fun v hv => (hS v hv).2
    refine one wk cjC no clX ipT f A hP hν _ v ⟨c1, ?_, c2⟩ ?_ hv
    · exact fin.toFinset.eventually_cofinite_notMem.mono fun v hv => ⟨a v, (hS v hv).1, c3 v hv⟩
    · obtain ⟨w, rfl⟩ := exists_boundedContinuous_of_cuspForm hφ
      borelize 𝕜
      simpa only [one_mul] using mean wk A hν ((wk 𝕜 _ ν _ P.j _ l hν).1 hI) m (fun _ => 1) measurable_const 1 fun _ => norm_one.le
  · have mem : ∀ w : AdelicBoundedContinuous k f.n, w ∈ (⨅ (F) (hF : Ann ν l F) (g), LinearMap.ker (ConvolutionEvaluation A hν hF.1 g)) ↔ WkI ν P.j l w := fun w => by
      simp only [Submodule.mem_iInf, LinearMap.mem_ker]
      exact ⟨fun h => ⟨hl, h⟩, fun h => h.2⟩
    refine ⟨_, ⟨?_, fun w hw y => (mem _).2 (tr wk A hν ((mem _).1 hw) y), fun w hw β hβ hc w' hw' => (mem _).2 ?_⟩, mem⟩
    · simp only [Submodule.coe_iInf]
      refine isClosed_iInter fun F => isClosed_iInter fun hF => isClosed_iInter fun g => isClosed_eq ?_ continuous_const
      exact AddMonoidHomClass.continuous_of_bound _ _ fun w => bd (cci hν hF.1) _ _ fun x _ => w.norm_coe_le_norm _
    · have : IsFiniteMeasure ((Measure.haar : Measure (G k f.n)).restrict (tsupport β)) := ⟨by rw [Measure.restrict_apply_univ]; exact hc.isCompact.measure_lt_top⟩
      obtain ⟨C, hC⟩ := hβ.bounded_above_of_compact_support hc
      have e : ⇑w' = fun g => ∫ y in tsupport β, β y * w (g * y) ∂Measure.haar := funext fun g => by
        rw [hw', setIntegral_eq_integral_of_forall_compl_eq_zero]
        intro y hy
        rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
      rw [e]
      exact mean wk A hν ((mem _).1 hw) _ β hβ.measurable C hC

end GeneralLinearForms.Proofs₂.ArchimedeanMeanAnnihilation
