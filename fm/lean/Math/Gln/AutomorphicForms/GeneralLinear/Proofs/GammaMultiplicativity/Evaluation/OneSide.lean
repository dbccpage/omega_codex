import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.Evaluation.TwistInvariance

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.AdelicAnalysis
open GeneralLinearForms.Proofs₂.LocalRayVector (act_def orbit_fin cont_act inv_act moderateGrowth_act₂)
open GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue₂ (comm1)
open GeneralLinearForms.Proofs₂.BandIdentityComparison (logDet_mul_eq_add₂ logDet_continuous)
open GeneralLinearForms.Proofs₂.QuotientMeasureRightInvariance (invTranspose_mul₁₂ invTranspose_rational)

namespace GeneralLinearForms.Proofs₂.GammaGlobalIntegralEvaluation

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

theorem infiniteComponent_upperLeftEmbedding (hm : St_mat) (y : G k m) : glInfiniteComponent (up m.le_succ y) = up m.le_succ (glInfiniteComponent y) :=
  ((hm (Ad k) (m + 1)).map (EE k) pinf).2.1 m m.le_succ y

theorem logNormDet_unipotent_mul₃ (hl : AllIdeleLogNormProperties) (hm : St_mat) (y g : G k m) (hy : Uni y) : lnd (y * g) = lnd g := by
  rw [logDet_mul_eq_add₂ hl]
  have h1 : lnd y = 0 := by
    unfold lnd
    rw [((hm (Ad k) m).z0 y).2.2.2.2.2.2 hy]
    have := (hl k).mul 1 1
    rw [mul_one] at this
    linarith
  rw [h1, zero_add]

theorem unipotentEquivariant_whittakerCoeff [AdeleTopologyProperties k] (hm : St_mat) (hC : MirabolicCoefficientProperties) (c : k) (Φ : G k (m + 1) → ℂ) (hΦ : Continuous Φ) (hI : IsInvariantRationalUnipotentFromRow (m + 1) Φ) (z : G k (m + 1)) :
    IsUnipotentEquivariant₃ c fun x : G k m => co c 0 Φ (up m.le_succ x * z) := by
  intro y g hy
  have h1 := (hC k (m + 1) c Φ (m + 1) hΦ hI 0 (Nat.zero_le _)).2.2.1 (up m.le_succ y) (up m.le_succ g * z)
    (((hm (Ad k) (m + 1)).up m m.le_succ y).2.2.1 1 (((hm (Ad k) m).z0 y).2.2.1.1 hy))
  rw [((hm (Ad k) (m + 1)).up m m.le_succ y).2.2.2.1 0] at h1
  show co c 0 Φ (up m.le_succ (y * g) * z) = _
  rw [map_mul, mul_assoc, h1]

theorem integ [AdeleTopologyProperties k] (hl : AllIdeleLogNormProperties) (hm : St_mat) (hL1 : GaugeIntegrableFarRight) (hw : WhittakerProductIntegrable) (c : k) (A : G k m → ℂ) (hA : IsGaugeDominated A) (hNE : IsUnipotentEquivariant₃ c A) (r : ℕ) :
    ∃ σ₀ : ℝ, ∀ s : ℂ, σ₀ ≤ s.re → ∀ φ : G k m → ℂ, HasModerateGrowthOfOrder r φ → IsInvariantRationalUnipotentFromRow m φ → Integrable (fun x => A x * co (-c) 0 φ x * exp (s * lnd x)) (qm k m 0) := by
  obtain ⟨σ₀, h0⟩ := hL1 k m A r hA
  refine ⟨σ₀, fun s hs φ hφ hφI => ?_⟩
  have hc : Continuous fun x : G k m => A x * exp (s * lnd x) :=
    hA.1.mul (continuous_exp.comp (continuous_const.mul (continuous_ofReal.comp (logDet_continuous hl))))
  have hne : IsUnipotentEquivariant₃ c fun x : G k m => A x * exp (s * lnd x) := by
    intro y g hy
    simp only [logNormDet_unipotent_mul₃ hl hm y g hy, hNE y g hy, mul_assoc]
  have hfin : ∫⁻ x, ‖A x * exp (s * lnd x)‖ₑ * ENNReal.ofReal (hN x ^ r) ∂qm k m 0 < ⊤ := by
    refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun x => ?_)) (h0 s.re hs)
    rw [enorm_mul, ENNReal.ofReal_mul' (Real.exp_pos _).le, ← ofReal_norm (exp _), Complex.norm_exp]
    have : (s * (lnd x : ℂ)).re = s.re * lnd x := by simp
    rw [this]; ring
  have := (hw k m c _ φ r hc.measurable hne hφ hφI hfin).2.1
  refine this.congr (Eventually.of_forall fun x => ?_)
  simp only; ring

theorem oneSide [AdeleTopologyProperties k] (hl : AllIdeleLogNormProperties) (hm : St_mat) (hC : MirabolicCoefficientProperties) (hL : RecurrencesAndSeparation.CoefficientTranslationLinearity) (hL1 : GaugeIntegrableFarRight) (hw : WhittakerProductIntegrable) (hop : St_op) (c : k)
    (Φ : G k (m + 1) → ℂ) (hΦ : Continuous Φ) (hI : IsInvariantRationalUnipotentFromRow (m + 1) Φ) (hG : ∀ y, glInfiniteComponent y = 1 → IsGaugeDominated fun x => co c 0 Φ (up m.le_succ x * y))
    (Ξ : G k m → ℂ) (r : ℕ) (hΞ : HasModerateGrowthOfOrder r Ξ) (hΞI : IsInvariantRationalUnipotentFromRow m Ξ) (χ : (Ad k)ˣ →* ℂ) (hχ : IsChar χ) (μ : G k m →₀ ℂ) (hμ : ∀ y ∈ μ.support, glInfiniteComponent y = 1)
    (opv : ℂ → ℂ) (hrel : ∀ s x, (μ.sum fun y a => a * (GammaMultiplicativity.tw Ξ χ (x * y⁻¹) * exp ((s - 1 / 2) * lnd (x * y⁻¹)))) = opv s * (GammaMultiplicativity.tw Ξ χ x * exp ((s - 1 / 2) * lnd x))) :
    ∃ σ : ℝ, ∀ s : ℂ, σ < s.re → UnfoldedPairIntegral c (act (μ.mapDomain (up m.le_succ)) Φ) Ξ χ s = opv s * UnfoldedPairIntegral c Φ Ξ χ s := by
  have hwH : wH c (act (μ.mapDomain (up m.le_succ)) Φ) = act μ (wH c Φ) := by
    funext x
    simp only [wH]
    rw [hL k (m + 1) c 0 _ Φ hΦ]
    unfold act
    rw [Finsupp.sum_mapDomain_index (by simp) (by intro a b c; ring)]
    simp [wH, map_mul]
  have hy : ∀ y : G k m, ∃ σ₀ : ℝ, glInfiniteComponent y = 1 → ∀ s : ℂ, σ₀ ≤ s.re →
      Integrable (fun x => wH c Φ (x * y) * co (-c) 0 (GammaMultiplicativity.tw Ξ χ) x * exp (s * lnd x)) (qm k m 0) := by
    intro y
    by_cases h1 : glInfiniteComponent y = 1
    · have e : (fun x => wH c Φ (x * y)) = fun x => co c 0 Φ (up m.le_succ x * up m.le_succ y) := by
        funext x; simp [wH, map_mul]
      obtain ⟨σ₀, h⟩ := integ hl hm hL1 hw c (fun x => wH c Φ (x * y)) (by rw [e]; exact hG _ (by rw [infiniteComponent_upperLeftEmbedding hm, h1, map_one]))
        (by rw [e]; exact unipotentEquivariant_whittakerCoeff hm hC c Φ hΦ hI _) r
      exact ⟨σ₀, fun _ s hs => h s hs _ (moderateGrowth_twist₂ hχ hΞ) (inv_tw hχ hΞI)⟩
    · exact ⟨0, fun h => absurd h h1⟩
  choose σf hσ using hy
  obtain ⟨M, hM⟩ := ((insert 1 μ.support).image σf).exists_le
  refine ⟨M + 1 / 2, fun s hs => ?_⟩
  have e1 : wH c Φ = fun x => co c 0 Φ (up m.le_succ x * 1) := by funext x; simp [wH]
  unfold UnfoldedPairIntegral
  rw [hwH]
  refine hop k m c μ (wH c Φ) (GammaMultiplicativity.tw Ξ χ) (s - 1 / 2) (opv s) ?_ ?_ (moderateGrowth_twist₂ hχ hΞ).1 (inv_tw hχ hΞI) (fun y hy => ?_) (hrel s)
  · rw [e1]; exact (hG 1 (map_one _)).1.measurable
  · rw [e1]; exact unipotentEquivariant_whittakerCoeff hm hC c Φ hΦ hI 1
  · have hy1 : glInfiniteComponent y = 1 := by
      rcases hy with hy | rfl
      · exact hμ y hy
      · exact map_one _
    have hy2 : y ∈ insert 1 μ.support := by
      rcases hy with hy | rfl
      · exact Finset.mem_insert_of_mem hy
      · exact Finset.mem_insert_self _ _
    refine hσ y hy1 _ (le_trans (hM _ (Finset.mem_image_of_mem _ hy2)) ?_)
    simp; linarith

end GeneralLinearForms.Proofs₂.GammaGlobalIntegralEvaluation
