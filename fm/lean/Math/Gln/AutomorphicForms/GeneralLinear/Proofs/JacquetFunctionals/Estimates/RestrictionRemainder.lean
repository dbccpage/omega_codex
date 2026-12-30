import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.SmoothFunctions.InfinitesimalEquivariance
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.UnipotentCoordinates.FirstRowMatrices

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetRemainderBound
open GeneralLinearForms.Proofs₂.SmoothFunctionsOnGL GeneralLinearForms.Proofs₂.SmoothTranslationBounds GeneralLinearForms.Proofs₂.LieDerivativeBound GeneralLinearForms.Proofs₂.NilpotentTaylorExpansion GeneralLinearForms.Proofs₂.JacquetUnipotentEquivariance GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

lemma rowMatrix_mul_self (e : Fin n → 𝕜) : rwM e * rwM e = 0 := GeneralLinearForms.Proofs₂.JacquetUnipotentRow.Rw_mul e e

lemma norm_rowMatrix_apply_le (e : Fin n → 𝕜) (a b : Fin (n + 1)) : ‖rwM e a b‖ ≤ ‖e‖ := by
  unfold rwM
  rw [of_apply]
  by_cases ha : a = 0
  · rw [if_pos ha]
    refine Fin.cases ?_ (fun j => ?_) b
    · simp
    · exact norm_le_pi_norm e j
  · rw [if_neg ha]; simp

lemma rowMatrix_smul (e : Fin n → 𝕜) (t : ℝ) : rwM (t • e) = (t : 𝕜) • rwM e := by
  ext a b
  unfold rwM
  simp only [of_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases ha : a = 0
  · simp only [ha, if_true]
    refine Fin.cases ?_ (fun j => ?_) b
    · simp
    · simp [RCLike.real_smul_eq_coe_mul]
  · simp [ha]

lemma exp_smul_rowMatrix (e : Fin n → 𝕜) (t : ℝ) : ex ((t : 𝕜) • rwM e) = ur (t • e) := by
  apply Units.ext
  have h1 : (ex ((t : 𝕜) • rwM e)).val = NormedSpace.exp ((t : 𝕜) • rwM e) := IsUnit.unit_spec _
  have h2 : ((t : 𝕜) • rwM e) * ((t : 𝕜) • rwM e) = 0 := by rw [Matrix.smul_mul, Matrix.mul_smul, rowMatrix_mul_self]; simp
  rw [h1, exp_sq_zero _ h2, GeneralLinearForms.Proofs₂.JacquetUnipotentRow.unipotentRow_val, ← rowMatrix_smul]
  rfl

lemma res_tr (F : GL (Fin (n + 1)) 𝕜 → ℂ) (x e : Fin n → 𝕜) (t : ℝ) : JacquetFunctionals.res (fun g => F (g * ex ((t : 𝕜) • rwM e))) x = JacquetFunctionals.res F (x + t • e) := by
  funext h
  unfold JacquetFunctionals.res
  rw [exp_smul_rowMatrix, ← (GeneralLinearForms.Proofs₂.JacquetUnipotentRow.main 𝕜 n).2.1 x (t • e), ← mul_assoc]

theorem rem (hk1d : InducedSpaceStability) (h3 : SmoothNormPolynomialGrowth) (h5 : SquareZeroTaylorFormula) (hres : St_res) (hresb : RestrictionDecayBound) (M : List CharacterEntry) (l : (GL (Fin n) 𝕜 → ℂ) →ₗ[ℂ] ℂ) (hC : Ctk (NormalisedPrincipalSeries M) l)
    (F : GL (Fin (n + 1)) 𝕜 → ℂ) (hF : F ∈ NormalisedPrincipalSeries (n := n + 1) M) (x : Fin n → 𝕜) : ∃ C₁ C₂ : ℝ, ∀ e : Fin n → 𝕜, ‖e‖ ≤ 1 →
      ‖l (JacquetFunctionals.res (li (rwM e) F) x)‖ ≤ C₂ ∧ ∀ t : ℝ, |t| ≤ 1 → ‖l (JacquetFunctionals.res F (x + t • e)) - l (JacquetFunctionals.res F x) - t * l (JacquetFunctionals.res (li (rwM e) F) x)‖ ≤ C₁ * t ^ 2 := by
  obtain ⟨N, C, hN⟩ := hC
  obtain ⟨Cr, r, hr⟩ := hresb 𝕜 n M 0 N
  obtain ⟨A, hA⟩ := h5 𝕜 (n + 1) M 0 N
  obtain ⟨_, _, hk⟩ := h3 𝕜 (n + 1) M 0 (N + 2)
  obtain ⟨B, hB⟩ := (hk M (fun i _ => by simp) F hF).1
  set W : ℝ := nx x ^ (r + dd 𝕜 / 2 * (M.getD n 0).2.re) with hW
  refine ⟨C * (Cr * (A * B) * W), C * (Cr * ((Fintype.card (Fin (n + 1) × Fin (n + 1) × Bool) : ℝ) * (1 * B)) * W), fun e he => ⟨?_, fun t ht => ?_⟩⟩
  · have hm : li (rwM e) F ∈ NormalisedPrincipalSeries (n := n + 1) M := (hk1d 𝕜 (n + 1) M F F hF hF).2.1 _
    have p := PBk_li_of_norm_apply_le hF.1 (derivBound_mono_order (by omega) hB : PBk (N + 1) F B) (rwM e) 1 (fun a b => (norm_rowMatrix_apply_le e a b).trans he)
    exact hN _ ((hres 𝕜 n M x).1 _ hm) _ (hr M (fun i _ => by simp) _ hm _ p x)
  · have h1 := (hA M (fun i _ => by simp) F hF B (rwM e) t (rowMatrix_mul_self e) (fun a b => (norm_rowMatrix_apply_le e a b).trans he) ht hB).2
    have hm : (fun g => F (g * ex ((t : 𝕜) • rwM e)) - F g - t * li (rwM e) F g) ∈ NormalisedPrincipalSeries (n := n + 1) M := by
      have e' : (fun g => F (g * ex ((t : 𝕜) • rwM e)) - F g - t * li (rwM e) F g) = (-(t : ℂ)) • li (rwM e) F + ((-1 : ℂ) • F + fun g => F (g * ex ((t : 𝕜) • rwM e))) := by
        funext g; simp; ring
      rw [e']
      exact (hk1d 𝕜 (n + 1) M _ _ ((hk1d 𝕜 (n + 1) M F F hF hF).2.1 _) ((hk1d 𝕜 (n + 1) M _ _ hF ((hk1d 𝕜 (n + 1) M F F hF hF).2.2.2.2 _)).1 (-1))).1 _
    have h2 := hN _ ((hres 𝕜 n M x).1 _ hm) _ (hr M (fun i _ => by simp) _ hm _ h1 x)
    have e2 : JacquetFunctionals.res (fun g => F (g * ex ((t : 𝕜) • rwM e)) - F g - t * li (rwM e) F g) x = JacquetFunctionals.res F (x + t • e) - JacquetFunctionals.res F x - (t : ℂ) • JacquetFunctionals.res (li (rwM e) F) x := by
      rw [← res_tr]
      funext h
      simp only [JacquetFunctionals.res, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [e2, map_sub, map_sub, map_smul, smul_eq_mul] at h2
    calc _ ≤ C * (Cr * (A * t ^ 2 * B) * W) := h2
      _ = _ := by ring

theorem main : InducedSpaceStability → SmoothNormPolynomialGrowth → SquareZeroTaylorFormula → St_res → RestrictionDecayBound → RestrictionFunctionalDerivative := by
  intro hk1d h3 h5 hres hresb 𝕜 _ n M l hC F hF
  refine ⟨?_, fun x e => ?_⟩
  · rw [continuous_iff_continuousAt]
    intro x
    obtain ⟨C₁, C₂, h⟩ := rem hk1d h3 h5 hres hresb M l hC F hF x
    have hb : ∀ y : Fin n → 𝕜, ‖y - x‖ ≤ 1 → ‖l (JacquetFunctionals.res F y) - l (JacquetFunctionals.res F x)‖ ≤ |C₁| * ‖y - x‖ ^ 2 + ‖y - x‖ * |C₂| := by
      intro y hy
      by_cases h0 : ‖y - x‖ = 0
      · have : y = x := by rw [norm_eq_zero, sub_eq_zero] at h0; exact h0
        rw [this]; simp
      · set t := ‖y - x‖ with ht
        have htp : 0 < t := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
        set e : Fin n → 𝕜 := t⁻¹ • (y - x) with he
        have hen : ‖e‖ ≤ 1 := by rw [he, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr htp.le), ← ht, inv_mul_cancel₀ h0]
        have hye : x + t • e = y := by rw [he, smul_smul, mul_inv_cancel₀ h0, one_smul]; abel
        obtain ⟨a1, a2⟩ := h e hen
        have a3 := a2 t (by rw [abs_of_pos htp]; exact hy)
        rw [hye] at a3
        have : l (JacquetFunctionals.res F y) - l (JacquetFunctionals.res F x) = (l (JacquetFunctionals.res F y) - l (JacquetFunctionals.res F x) - t * l (JacquetFunctionals.res (li (rwM e) F) x)) + t * l (JacquetFunctionals.res (li (rwM e) F) x) := by ring
        rw [this]
        refine (norm_add_le _ _).trans (add_le_add (a3.trans ?_) ?_)
        · exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
        · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg htp.le]
          exact mul_le_mul_of_nonneg_left (a1.trans (le_abs_self _)) htp.le
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Tendsto (fun y : Fin n → 𝕜 => |C₁| * ‖y - x‖ ^ 2 + ‖y - x‖ * |C₂|) (𝓝 x) (𝓝 0) := by
      have hc : Continuous fun y : Fin n → 𝕜 => |C₁| * ‖y - x‖ ^ 2 + ‖y - x‖ * |C₂| := by fun_prop
      have := hc.tendsto x
      simpa using this
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
    filter_upwards [Metric.ball_mem_nhds x one_pos] with y hy
    exact hb y (by rw [← dist_eq_norm]; exact (Metric.mem_ball.mp hy).le)
  · obtain ⟨C₁, C₂, h⟩ := rem hk1d h3 h5 hres hresb M l hC F hF x
    set r : ℝ := ‖e‖ + 1 with hr
    have hr0 : 0 < r := by positivity
    set e₁ : Fin n → 𝕜 := r⁻¹ • e with he₁
    have hen : ‖e₁‖ ≤ 1 := by
      rw [he₁, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr0.le), inv_mul_le_iff₀ hr0]; linarith
    have hee : e = r • e₁ := by rw [he₁, smul_smul, mul_inv_cancel₀ hr0.ne', one_smul]
    have hd := deriv_of_sq (fun t : ℝ => l (JacquetFunctionals.res F (x + t • e₁))) (l (JacquetFunctionals.res (li (rwM e₁) F) x)) C₁ (fun t ht => by
      have := (h e₁ hen).2 t ht
      simpa using this)
    have h1 : HasDerivAt (fun t : ℝ => r * t) r 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_mul r
    have hd' : HasDerivAt (fun t : ℝ => l (JacquetFunctionals.res F (x + t • e₁))) (l (JacquetFunctionals.res (li (rwM e₁) F) x)) (r * 0) := by rw [mul_zero]; exact hd
    have h2 := HasDerivAt.scomp (g₁ := fun t : ℝ => l (JacquetFunctionals.res F (x + t • e₁))) (h := fun t : ℝ => r * t) 0 hd' h1
    have e3 : li (rwM e) F = (r : ℂ) • li (rwM e₁) F := by rw [hee, rowMatrix_smul, lieDeriv_real_smul hF.1]
    have e4 : l (JacquetFunctionals.res (li (rwM e) F) x) = r • l (JacquetFunctionals.res (li (rwM e₁) F) x) := by
      rw [e3]
      have : JacquetFunctionals.res ((r : ℂ) • li (rwM e₁) F) x = (r : ℂ) • JacquetFunctionals.res (li (rwM e₁) F) x := by
        funext h; simp only [JacquetFunctionals.res, Pi.smul_apply, smul_eq_mul]; ring
      rw [this, map_smul, Complex.real_smul, smul_eq_mul]
    rw [e4]
    refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    simp only [Function.comp]
    rw [hee, smul_smul, mul_comm t r]

end GeneralLinearForms.Proofs₂.JacquetRemainderBound
