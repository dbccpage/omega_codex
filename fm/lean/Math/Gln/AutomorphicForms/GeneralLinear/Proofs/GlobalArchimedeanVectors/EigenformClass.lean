import Gln.AutomorphicForms.GeneralLinear.Proofs.GlobalArchimedeanVectors.GardingApproximation
import Gln.AutomorphicForms.GeneralLinear.Proofs.GlobalArchimedeanVectors.PointwiseBound
import Gln.AutomorphicForms.GeneralLinear.Proofs.GlobalArchimedeanVectors.SelfAdjointConvolution

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ContDiff ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.GlobalArchimedeanVectors_pkg
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.Proofs₂.GlobalArchimedeanVectors_cjC GeneralLinearForms.Proofs₂.NearIdentityTestVectors
open scoped Pointwise

theorem core (b : ConverseTheoremPreliminaries.St_base) (hun : GlobalArchimedeanVectors.UniformBoundSmoothCuspidalVectors) (hrz : GlobalArchimedeanVectors.RieszRepresentationCuspidalSpace) (nsf : PoincareParseval.UnipotentQuotientFiniteMeasure) (hnk : RankinSelbergIntegrals.UnipotentCompactSetClopen) (hmod : ReductionTheory.St_mod) (hunS : GammaMultiplicativity.ExistsUnramifiedOutsideSuperset) (hprep : RankinSelbergIntegrals.ExistsPreparedData)
    (hdat : AdelicAnalysis.TrivialExtensionDatumExists) (hsp' : ArchimedeanConverse.SphericalSatakeParametersAgree) (wa : AdelicAnalysis.CharacterWeakApproximation) (hsp : SmoothVectors₃.LevelEigenspaceClosed) (hker : ArchimedeanModels.LevelKernelWithSmallSupportExists) (slz : ConverseTheoremPreliminaries.SliceMeasureIntegration) (sa2 : KernelsHeckeCharacters.St_sa2) (ipT : ClassAdmissibility.ClassInnerProductProperties)
    (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (f : Form k) (hf : Eigen f) (hZ : IsPositiveScalarInvariant f.φ) :
    ∃ (p : G k f.n → ℂ) (M : (Ad k)ˣ) (x C₀ : ℝ) (Ω₀ : Set (GL (Fin f.n) (EE k))), InCuspidalClass f p ∧ Lev Set.univ M p ∧ x < 1 ∧ IsCompact Ω₀ ∧
    (∀ w B, InCuspidalClass f w → Lev Set.univ M w → (∀ y ∈ Ω₀, ‖co 1 0 w (jE y)‖ ≤ B) → ‖ip w p‖ ≤ C₀ * B) ∧
    ∀ Y : Set (GL (Fin f.n) (EE k)), IsCompact Y → ∃ C : ℝ, ∀ τ : Fin f.n → (Ad k)ˣ, τ ⟨f.n - 1, by have := f.pos; omega⟩ = 1 → (∀ v, gv v (dg τ : G k f.n) = 1) → ∀ y ∈ Y,
      ‖co 1 0 p (dg τ * jE y)‖ ≤ C * Real.exp ((∑ i : Fin f.n, ((f.n : ℝ) - 1 - 2 * i.val - x) * ln (τ i)) / 2) := by
  obtain ⟨S, a, η, M, w₀, hUn, hCu, hη, hM, hIn, hL, h0, hzr, cl, lc⟩ := data b hunS hprep hdat hsp' wa f hf hZ
  have Cm := b.cmp k f.n
  have C1 := b.co1 k f.n 1
  have := (slz k _ f.pos).1
  obtain ⟨x, hx, hun'⟩ := hun k f.n S a f.pos hUn hCu
  obtain ⟨⟨V, hVc, hV⟩, s2⟩ := hsp k f.n η S Set.univ a M fun v hv => (hIn.2.2 v hv).1
  have cc := PairIntegralEqualRank.co_cont (n := f.n) (k := k) b.co1 1 0
  have cv' : ∀ w ∈ V, Lev Set.univ M (co 1 0 w) := fun w hw => PairIntegralEqualRank.co_lev b.co1 1 0 _ ((hV w).1 hw).2
  obtain ⟨U, hU, hU'⟩ := exists_nhds_one_split (s := {y : GL (Fin f.n) (EE k) | 0 < (conj (co 1 0 w₀ 1) * co 1 0 w₀ (jE y)).re})
    ((isOpen_lt continuous_const (continuous_re.comp (continuous_const.mul ((cc w₀).comp Cm.cont.2.1)))).mem_nhds (by
      show 0 < (conj (co 1 0 w₀ 1) * co 1 0 w₀ (jE 1)).re
      rw [map_one, ← Complex.normSq_eq_conj_mul_self]
      exact Complex.normSq_pos.2 h0))
  obtain ⟨α, K, hα⟩ := hker k f.n M U hU
  have TV : ∀ w ∈ V, T K w ∈ V := fun w hw => (hV _).2 (T_mem b hsp K ((hV w).1 hw).1 ((hV w).1 hw).2)
  have RV : ∀ y, ∀ w ∈ V, RightTranslationOperator₂ (jE y) w ∈ V := fun y w hw => (hV _).2 ⟨(s2 w).1 _ (fun v _ => (Cm.jE y).2 v) ((hV w).1 hw).1, (s2 w).2 y ((hV w).1 hw).2⟩
  have ZV : ∀ w ∈ V, IsPositiveScalarInvariant w := fun w hw t g => by rw [((hV w).1 hw).1.2.1, hzr, one_mul]
  have CV : ∀ w ∈ V, w ≠ 0 → InCuspidalClass f w := fun w hw => cl w ((hV w).1 hw).1 ((hV w).1 hw).2
  have sym : ∀ u ∈ V, ∀ w ∈ V, ip (T K u) w = ip u (T K w) := fun u hu w hw =>
    ArchimedeanVectorRealisation.sym sa2 f.pos K u w ((hV u).1 hu).1.1.1 (ZV u hu) ((hV w).1 hw).1.1.1 (ZV w hw)
  have adj : ∀ u ∈ V, ∀ w ∈ V, ∀ y, ip (RightTranslationOperator₂ y u) w = ip u (RightTranslationOperator₂ y⁻¹ w) := fun u hu w hw y => by
    by_cases e : u = 0
    · simp [e, ip]
    by_cases e' : w = 0
    · simp [e', ip]
    exact (ipT k f u w (CV u hu e) (CV w hw e')).2.1 y
  obtain ⟨L, -, hL'⟩ := C1.clm 0
  obtain ⟨p₀, hp₀, hp⟩ := hrz k f.n M α V ((BoundedContinuousFunction.evalCLM ℂ 1).comp L) f.pos K hVc fun w hw => ⟨((hV w).1 hw).1.1, ZV w hw, _, TV w hw, T_eq K w⟩
  have R : ∀ w ∈ V, ip w p₀ = co 1 0 (T K (T K w)) 1 := fun w hw => (hp w hw (T K (T K w)) (by rw [T_eq, T_eq])).trans (congrFun (hL' _) 1)
  have w₀V : w₀ ∈ V := (hV _).2 ⟨hIn, hL⟩
  have n0 : ip w₀ p₀ ≠ 0 := fun e => by
    have := pos_step K (cc (T K w₀)) (cv' _ (TV _ w₀V)) (conj (co 1 0 w₀ 1)) 1 fun z hz => by
      rw [T_co b]
      refine pos_step K (cc w₀) (cv' _ w₀V) _ _ fun z' hz' => ?_
      rw [one_mul, ← map_mul]
      exact hU' _ (hα z hz) _ (hα z' hz')
    rw [← T_co b K, ← R _ w₀V, e, mul_zero] at this
    exact lt_irrefl _ this
  have n1 : T K (T K p₀) ≠ 0 := fun e => by
    have e0 : p₀ ≠ 0 := fun e' => n0 (by simp [e', ip])
    refine (ipT k f p₀ p₀ (CV _ hp₀ e0) (CV _ hp₀ e0)).2.2 ?_
    rw [R _ hp₀, e, RankinSelbergWhittakerCutoff.co_zero C1]
    rfl
  obtain ⟨ε, e0, hε⟩ := T_ne K _ n1
  obtain ⟨s, s1, s3, s4, Y, hY, s5⟩ := exists_garding_approximation (π := pE k f.n) (v := T K p₀) ((T_cs K p₀).comp Cm.cont.2.1) e0
  have sV : s ∈ V := s4 V hVc RV (TV _ hp₀)
  have hW : IsCompact (glInfiniteComponent '' tsupport α) := K.cpt.isCompact.image Cm.cont.1
  refine ⟨T K s, M, x, (∫ x, ‖(α x : ℂ)‖ ∂Measure.haar) ^ 4, {1} * glInfiniteComponent '' tsupport α * glInfiniteComponent '' tsupport α * glInfiniteComponent '' tsupport α * Y⁻¹ * glInfiniteComponent '' tsupport α,
    CV _ (TV s sV) (hε s s3), ((hV _).1 (TV s sV)).2, hx, (((((isCompact_singleton.mul hW).mul hW).mul hW).mul hY.inv).mul hW), fun w B hw hl hB => ?_, ?_⟩
  · obtain ⟨w, rfl⟩ := exists_boundedContinuous_of_cuspForm hw.1
    have wV : w ∈ V := (hV _).2 ⟨lc _ hw hl, hl⟩
    rw [← sym w wV s sV, innerProduct_conj_symm, RCLike.norm_conj]
    refine s5 (ipL (T K w)) _ fun g hg => ?_
    have uV := RV g⁻¹ _ (TV w wV)
    show ‖ip (RightTranslationOperator₂ (jE g) (T K p₀)) (T K w)‖ ≤ _
    rw [adj _ (TV _ hp₀) _ (TV w wV), ← map_inv, innerProduct_conj_symm, RCLike.norm_conj, ← sym _ uV _ hp₀, R _ (TV _ uV)]
    have b1 := bd_step K (cv' w wV) _ B hB
    rw [← T_co b K] at b1
    have b2 := bd_step K (cv' _ uV) _ _ fun y hy => by
      rw [coefficient_rightTranslate C1, ← map_mul]
      exact b1 _ (Set.mul_mem_mul hy (Set.inv_mem_inv.2 hg))
    rw [← T_co b K] at b2
    have b3 := bd_step K (cv' _ (TV _ uV)) _ _ b2
    rw [← T_co b K] at b3
    have b4 := bd_step K (cv' _ (TV _ (TV _ uV))) _ _ b3 1 rfl
    rw [← T_co b K, map_one] at b4
    exact b4.trans_eq (by ring)
  · rw [T_co b]
    exact tor b hnk hmod nsf f.pos K S s ((hV s).1 sV).1.1.1 x fun Φ => hun' η M s Φ hη hM ((hV s).1 sV).1 ((hV s).1 sV).2 (smooth_iff_orbit_smooth.2 s1)

theorem main : ConverseTheoremPreliminaries.St_base → GlobalArchimedeanVectors.UniformBoundSmoothCuspidalVectors → GlobalArchimedeanVectors.RieszRepresentationCuspidalSpace → PoincareParseval.AllPlaceFactorProperties → PoincareParseval.UnipotentQuotientFiniteMeasure → RankinSelbergIntegrals.UnipotentCompactSetClopen → ReductionTheory.St_mod → GammaMultiplicativity.ExistsUnramifiedOutsideSuperset → RankinSelbergIntegrals.ExistsPreparedData → AdelicAnalysis.TrivialExtensionDatumExists → ArchimedeanConverse.SphericalSatakeParametersAgree → AdelicAnalysis.CharacterWeakApproximation → SmoothVectors₃.LevelEigenspaceClosed → ArchimedeanModels.LevelKernelWithSmallSupportExists → ConverseTheoremPreliminaries.SliceMeasureIntegration → KernelsHeckeCharacters.St_sa2 → ClassAdmissibility.ClassInnerProductProperties → ClassicalMaassForms.St_Etw → ClassicalMaassForms.TwistFixedByPositiveScalars → GlobalArchimedeanVectors.St_pkg := by
  intro b hun hrz hpc nsf hnk hmod hunS hprep hdat hsp' wa hsp hker slz sa2 ipT hE hEZ k _ _ _ m φ hφ hf
  obtain ⟨u, hu⟩ := hEZ k ⟨m + 1, m.succ_pos, φ, hφ⟩
  have E := hE k (m + 1)
  have hφ' := (E u φ).2.2.2.1 hφ
  obtain ⟨p, M, σ, C, Ω, h1, h2, h3, h4, h5, h6⟩ := core b hun hrz nsf hnk hmod hunS hprep hdat hsp' wa hsp hker slz sa2 ipT k ⟨m + 1, m.succ_pos, ClassicalMaassForms.tw u φ, hφ'⟩
    (Filter.Eventually.mono hf fun v ⟨a, ha⟩ => ⟨_, (E u φ).2.2.2.2.2.2 v a ha⟩) hu
  have e : ClassicalMaassForms.tw u (ClassicalMaassForms.tw (-u) p) = p := by
    have := (E (-u) p).2.2.1
    rwa [neg_neg] at this
  refine ⟨ClassicalMaassForms.tw (-u) p, M, σ / 2, C, Ω, ?_, (E _ p).2.2.2.2.2.1 M h2, by linarith, h4, fun w B hw hl hB => ?_, fun 𝕜 _ P Y hP hY Ω' hΩ' => ?_⟩
  · have := cl_tw hE (-u) _ _ hφ' ((E _ _).2.2.2.1 hφ') p h1
    revert this
    generalize (E _ _).2.2.2.1 hφ' = h'
    revert h'
    rw [(E u φ).2.2.1]
    exact fun _ h => h
  · rw [← innerProduct_twist u, e]
    exact h5 _ B (cl_tw hE u _ φ hφ hφ' w hw) ((E u w).2.2.2.2.2.1 M hl) fun y hy => by rw [co_tw b hE]; exact hB y hy
  · simp only [co_tw b hE]
    exact pt b hpc _ σ h6 𝕜 P Y hP hY Ω' hΩ'

end GeneralLinearForms.Proofs₂.GlobalArchimedeanVectors_pkg
