import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.InducedSections.DerivativeEmbedding

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology BoundedContinuousFunction

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetFunctionalUnderIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals
open GeneralLinearForms.Proofs₂.InducedSectionFunctionalIntegral (zero_mem WordUnitaryIndex int_bool uk1)

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem word_derivative_add (cvd : DifferentiationUnderIntegralFamily) (M : List CharacterEntry) (N : ℕ) (f f' : GL (Fin n) 𝕜 → ℂ) (hf : f ∈ NormalisedPrincipalSeries M) (hf' : f' ∈ NormalisedPrincipalSeries M) (B B' : ℝ)
    (hB : PBk N f B) (hB' : PBk N f' B') (w : List (Fin n × Fin n × Bool)) (hw : w.length ≤ N) (g) :
    wordDerivative w (f + f') g = wordDerivative w f g + wordDerivative w f' g := by
  have H := cvd 𝕜 n Bool (Measure.dirac true + Measure.dirac false) M N (fun b => if b then f else f') (fun _ => max B B')
    (fun b => by cases b; exacts [hf', hf]) (integrable_const _)
    (fun b w hw x hx => by
      cases b
      · exact (hB' w hw x hx).trans (le_max_right _ _)
      · exact (hB w hw x hx).trans (le_max_left _ _))
    (fun y₀ ε hε => by
      rw [nhds_discrete]
      refine Filter.eventually_pure.2 fun w _ x _ => ?_
      rw [sub_self, JacquetTaylorDividedDifference.wordDeriv_zero]; simpa using hε.le) w hw g
  have := H.2
  simp only [int_bool] at this
  exact this

def WW (k1d : InducedSpaceStability) (cvd : DifferentiationUnderIntegralFamily) (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (M : List CharacterEntry) (N : ℕ) : Submodule ℂ (GL (Fin n) 𝕜 → ℂ) where
  carrier := {f | f ∈ NormalisedPrincipalSeries M ∧ ∃ B, PBk N f B}
  add_mem' := fun {a b} ha hb => by
    refine ⟨by have := (k1d 𝕜 n M a b ha.1 hb.1).1 1; simpa using this, ?_⟩
    obtain ⟨A, hA⟩ := ha.2
    obtain ⟨B, hB⟩ := hb.2
    refine ⟨A + B, fun w hw x hx => ?_⟩
    rw [word_derivative_add cvd M N a b ha.1 hb.1 A B hA hB w hw x]
    exact (norm_add_le _ _).trans (add_le_add (hA w hw x hx) (hB w hw x hx))
  zero_mem' := ⟨zero_mem M, 0, fun w _ x _ => by rw [JacquetTaylorDividedDifference.wordDeriv_zero]; simp⟩
  smul_mem' := fun c x hx => by
    refine ⟨by have := (k1d 𝕜 n M x 0 hx.1 (zero_mem M)).1 c; simpa using this, ?_⟩
    obtain ⟨A, hA⟩ := hx.2
    refine ⟨‖c‖ * A, fun w hw y hy => ?_⟩
    rw [JacquetTaylorDividedDifference.wordDeriv_smul, Pi.smul_apply, norm_smul]
    exact mul_le_mul_of_nonneg_left (hA w hw y hy) (norm_nonneg _)

def io (k1d : InducedSpaceStability) (cvd : DifferentiationUnderIntegralFamily) (M : List CharacterEntry) (N : ℕ) : WW k1d cvd 𝕜 n M N →ₗ[ℂ] (WordUnitaryIndex 𝕜 n N →ᵇ ℂ) where
  toFun := fun v => BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (fun p : WordUnitaryIndex 𝕜 n N => wordDerivative p.1.1 v.1 p.1.2) (Classical.choose v.2.2)
    (fun p => Classical.choose_spec v.2.2 p.1.1 p.2.1 p.1.2 p.2.2)
  map_add' := fun u v => by
    ext p
    obtain ⟨A, hA⟩ := u.2.2
    obtain ⟨B, hB⟩ := v.2.2
    exact word_derivative_add cvd M N u.1 v.1 u.2.1 v.2.1 A B hA hB p.1.1 p.2.1 p.1.2
  map_smul' := fun c v => by
    ext p
    show wordDerivative p.1.1 (c • v.1) p.1.2 = c • wordDerivative p.1.1 v.1 p.1.2
    rw [JacquetTaylorDividedDifference.wordDeriv_smul]; rfl

theorem norm_finiteNormEmbedding_le (k1d : InducedSpaceStability) (cvd : DifferentiationUnderIntegralFamily) (M : List CharacterEntry) (N : ℕ) (v : WW k1d cvd 𝕜 n M N) (B : ℝ) (h : PBk N v.1 B) :
    ‖io k1d cvd M N v‖ ≤ B :=
  (BoundedContinuousFunction.norm_le ((norm_nonneg _).trans (h [] (Nat.zero_le _) 1 uk1))).2 fun p => h p.1.1 p.2.1 p.1.2 p.2.2

theorem bound_norm_finiteNormEmbedding (k1d : InducedSpaceStability) (cvd : DifferentiationUnderIntegralFamily) (M : List CharacterEntry) (N : ℕ) (v : WW k1d cvd 𝕜 n M N) : PBk N v.1 ‖io k1d cvd M N v‖ :=
  fun w hw x hx => (io k1d cvd M N v).norm_coe_le_norm (⟨(w, x), hw, hx⟩ : WordUnitaryIndex 𝕜 n N)

theorem main : St_k1 → InducedSpaceStability → St_k2 → DifferentiationUnderIntegralFamily → FunctionalCommutesWithIntegral := by
  intro _ k1d _ cvd 𝕜 _ n Y _ _ _ _ ν M N C l Φ b hl hΦ hb hPb hc H hH hHe
  have hHf : H = fun g => ∫ y, Φ y g ∂ν := funext hHe
  have D := cvd 𝕜 n Y ν M N Φ b hΦ hb hPb hc
  have hHB : PBk N H (∫ y, b y ∂ν) := fun w hw x hx => by
    rw [hHf, (D w hw x).2]
    exact norm_integral_le_of_norm_le hb (Eventually.of_forall fun y => hPb y w hw x hx)
  let T : Y → WW k1d cvd 𝕜 n M N := fun y => ⟨Φ y, hΦ y, b y, hPb y⟩
  let Hv : WW k1d cvd 𝕜 n M N := ⟨H, hH, _, hHB⟩
  let ι := io k1d cvd M N (𝕜 := 𝕜) (n := n)
  have hcont : Continuous fun y => ι (T y) := by
    refine continuous_iff_continuousAt.2 fun y₀ => Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [hc y₀ (ε / 2) (half_pos hε)] with y hy
    rw [dist_eq_norm, ← map_sub]
    exact (norm_finiteNormEmbedding_le k1d cvd M N (T y - T y₀) (ε / 2) hy).trans_lt (half_lt_self hε)
  have hint : Integrable (fun y => ι (T y)) ν :=
    hb.mono' hcont.stronglyMeasurable.aestronglyMeasurable (Eventually.of_forall fun y => norm_finiteNormEmbedding_le k1d cvd M N (T y) (b y) (hPb y))
  have hev : ι Hv = ∫ y, ι (T y) ∂ν := by
    ext p
    have h1 := (BoundedContinuousFunction.evalCLM ℂ p).integral_comp_comm hint
    simp only [BoundedContinuousFunction.evalCLM_apply] at h1
    rw [← h1]
    show wordDerivative p.1.1 H p.1.2 = ∫ y, wordDerivative p.1.1 (Φ y) p.1.2 ∂ν
    rw [hHf, (D p.1.1 p.2.1 p.1.2).2]
  obtain ⟨Λ, hΛ⟩ := GeneralLinearForms.Proofs₂.InducedSectionFunctionalIntegral.hb ι (l.domRestrict _) C (fun v => hl v.1 v.2.1 _ (bound_norm_finiteNormEmbedding k1d cvd M N v))
  have e : ∀ y, l (Φ y) = Λ (ι (T y)) := fun y => (hΛ (T y)).symm
  refine ⟨by simp only [e]; exact Λ.integrable_comp hint, ?_⟩
  have : l H = Λ (ι Hv) := (hΛ Hv).symm
  rw [this, hev, ← Λ.integral_comp_comm hint]
  simp only [e]

end GeneralLinearForms.Proofs₂.JacquetFunctionalUnderIntegral
