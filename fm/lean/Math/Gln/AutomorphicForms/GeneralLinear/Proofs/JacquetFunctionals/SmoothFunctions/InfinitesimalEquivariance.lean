import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.Preliminaries.ElementaryMatrices
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.SmoothFunctions.InducedSpaceStability

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetUnipotentEquivariance
open GeneralLinearForms.Proofs₂.SmoothFunctionsOnGL GeneralLinearForms.Proofs₂.SmoothTranslationBounds GeneralLinearForms.Proofs₂.NilpotentTaylorExpansion GeneralLinearForms.Proofs₂.ElementaryMatrixExponentials GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem deriv_of_sq (φ : ℝ → ℂ) (d : ℂ) (C : ℝ) (h : ∀ t : ℝ, |t| ≤ 1 → ‖φ t - φ 0 - t * d‖ ≤ C * t ^ 2) : HasDerivAt φ d 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  have h1 : (fun t : ℝ => φ (0 + t) - φ 0 - t • d) =O[𝓝 0] fun t : ℝ => t ^ 2 := by
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with t ht
    have ht' : |t| ≤ 1 := by
      have : |t| < 1 := by simpa [Real.dist_eq] using ht
      exact this.le
    have := h t ht'
    rw [zero_add, Complex.real_smul, Real.norm_of_nonneg (by positivity)]
    exact this
  exact h1.trans_isLittleO (Asymptotics.isLittleO_pow_id one_lt_two)

theorem uni_ex (a b : Fin n) (z : 𝕜) (h : a < b) : Uni (ex (single a b z)) ∧ sup 0 (ex (single a b z)) = if a.val + 1 = b.val then z else 0 := by
  have hv := ex_single a b z h.ne
  refine ⟨fun i j hji => ?_, ?_⟩
  · rw [hv, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
    have : ¬ (a = i ∧ b = j) := fun ⟨e1, e2⟩ => by subst e1; subst e2; exact absurd h (not_lt.mpr hji)
    rw [if_neg this, add_zero]
  · unfold sup
    rw [hv]
    by_cases hab : a.val + 1 = b.val
    · rw [if_pos hab, Finset.sum_eq_single a, Finset.sum_eq_single b]
      · simp [hab, h.ne]
      · intro j _ hj
        by_cases hc : 0 ≤ a.val ∧ a.val + 1 = j.val
        · exact absurd (Fin.ext (by omega)) hj
        · rw [if_neg hc]
      · simp
      · intro i _ hi
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases hc : 0 ≤ i.val ∧ i.val + 1 = j.val
        · have hij : i ≠ j := fun e => by subst e; omega
          rw [if_pos hc, Matrix.add_apply, Matrix.one_apply, if_neg hij, Matrix.single_apply, if_neg (fun e => hi e.1.symm), add_zero]
        · rw [if_neg hc]
      · simp
    · rw [if_neg hab]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      by_cases hc : 0 ≤ i.val ∧ i.val + 1 = j.val
      · have hij : i ≠ j := fun e => by subst e; omega
        have hne : ¬ (a = i ∧ b = j) := fun ⟨e1, e2⟩ => by subst e1; subst e2; exact hab hc.2
        rw [if_pos hc, Matrix.add_apply, Matrix.one_apply, if_neg hij, Matrix.single_apply, if_neg hne, add_zero]
      · rw [if_neg hc]

theorem hasDerivAt_additiveCharacter_zero (w : 𝕜) : HasDerivAt (fun t : ℝ => ek ((t : 𝕜) * w)) (2 * Real.pi * I * dd 𝕜 * (RCLike.re w : ℝ)) 0 := by
  unfold ek
  have e : (fun t : ℝ => exp (2 * Real.pi * I * dd 𝕜 * ((RCLike.re ((t : 𝕜) * w) : ℝ) : ℂ))) = fun t : ℝ => exp ((t : ℂ) * (2 * Real.pi * I * dd 𝕜 * (RCLike.re w : ℝ))) := by
    funext t
    rw [RCLike.re_ofReal_mul]
    push_cast; ring_nf
  rw [e]
  have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * (2 * Real.pi * I * dd 𝕜 * (RCLike.re w : ℝ))) (2 * Real.pi * I * dd 𝕜 * (RCLike.re w : ℝ)) 0 := by
    have := (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const (2 * Real.pi * I * dd 𝕜 * (RCLike.re w : ℝ) : ℂ)
    simpa using this
  have := h1.cexp
  simpa using this

theorem sq0 (a b : Fin n) (z : 𝕜) (h : a ≠ b) : (single a b z : Matrix (Fin n) (Fin n) 𝕜) * single a b z = 0 := Matrix.single_mul_single_of_ne _ _ _ _ (Ne.symm h) _

theorem main : LieDerivativeRules → InducedSpaceStability → SmoothNormPolynomialGrowth → SquareZeroTaylorFormula → ElementaryMatricesGenerateUnipotent → WhittakerTypeLieAction := by
  intro _ hk1d h3 h5 _ 𝕜 _ n c M l hC
  refine ⟨fun hT f hf a b z hab => ?_, fun hL f hf a b hab => ?_⟩
  · obtain ⟨N, C, hN⟩ := hC
    obtain ⟨A, hA⟩ := h5 𝕜 n M 0 N
    obtain ⟨_, _, hk⟩ := h3 𝕜 n M 0 (N + 2)
    obtain ⟨B, hB⟩ := (hk M (fun i _ => by simp) f hf).1
    set r : ℝ := ‖z‖ + 1 with hr
    have hr0 : 0 < r := by positivity
    set z₁ : 𝕜 := ((r⁻¹ : ℝ) : 𝕜) * z with hz₁
    have hz1 : ‖z₁‖ ≤ 1 := by
      rw [hz₁, norm_mul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hr0), inv_mul_le_iff₀ hr0]
      linarith
    set X := (single a b z₁ : Matrix (Fin n) (Fin n) 𝕜) with hX
    have hXe : ∀ i j, ‖X i j‖ ≤ 1 := fun i j => by
      rw [hX, Matrix.single_apply]; split_ifs
      · exact hz1
      · simp
    have hsm : ∀ t : ℝ, (t : 𝕜) • X = single a b ((t : 𝕜) * z₁) := fun t => by rw [hX, Matrix.smul_single, smul_eq_mul]
    have hφ : ∀ t : ℝ, l (fun x => f (x * ex ((t : 𝕜) • X))) = ek ((t : 𝕜) * (c * if a.val + 1 = b.val then z₁ else 0)) * l f := by
      intro t
      obtain ⟨u1, u2⟩ := uni_ex a b ((t : 𝕜) * z₁) hab
      rw [hsm, hT f hf _ u1, u2]
      congr 2
      split_ifs <;> ring
    have hd1 : HasDerivAt (fun t : ℝ => l (fun x => f (x * ex ((t : 𝕜) • X)))) (l (li X f)) 0 := by
      refine deriv_of_sq _ _ (C * (A * B)) fun t ht => ?_
      have h1 := (hA M (fun i _ => by simp) f hf B X t (sq0 a b z₁ hab.ne) hXe ht hB).2
      have hm : (fun x => f (x * ex ((t : 𝕜) • X)) - f x - t * li X f x) ∈ NormalisedPrincipalSeries (n := n) M := by
        have e : (fun x => f (x * ex ((t : 𝕜) • X)) - f x - t * li X f x) = (-(t : ℂ)) • li X f + ((-1 : ℂ) • f + fun x => f (x * ex ((t : 𝕜) • X))) := by
          funext x; simp; ring
        rw [e]
        exact (hk1d 𝕜 n M _ _ ((hk1d 𝕜 n M f f hf hf).2.1 X) ((hk1d 𝕜 n M _ _ hf ((hk1d 𝕜 n M f f hf hf).2.2.2.2 _)).1 (-1))).1 _
      have h2 := hN _ hm _ h1
      have e0 : ex (((0 : ℝ) : 𝕜) • X) = 1 := by
        apply Units.ext
        have : (ex (((0 : ℝ) : 𝕜) • X)).val = NormedSpace.exp (((0 : ℝ) : 𝕜) • X) := IsUnit.unit_spec _
        rw [this]; simp
      have e : l (fun x => f (x * ex ((t : 𝕜) • X))) - l (fun x => f (x * ex (((0 : ℝ) : 𝕜) • X))) - t * l (li X f) = l (fun x => f (x * ex ((t : 𝕜) • X)) - f x - t * li X f x) := by
        have e' : (fun x => f (x * ex ((t : 𝕜) • X)) - f x - t * li X f x) = (fun x => f (x * ex ((t : 𝕜) • X))) - f - (t : ℂ) • li X f := by
          funext x; simp
        rw [e', map_sub, map_sub, map_smul, e0]; simp
      rw [e]
      calc _ ≤ C * (A * t ^ 2 * B) := h2
        _ = _ := by ring
    have hd2 : HasDerivAt (fun t : ℝ => l (fun x => f (x * ex ((t : 𝕜) • X)))) (2 * Real.pi * I * dd 𝕜 * (RCLike.re (c * if a.val + 1 = b.val then z₁ else 0) : ℝ) * l f) 0 := by
      simp only [hφ]
      exact (hasDerivAt_additiveCharacter_zero _).mul_const _
    have huniq := hd1.unique hd2
    have hzz : z = ((r : ℝ) : 𝕜) * z₁ := by
      rw [hz₁, ← mul_assoc, ← RCLike.ofReal_mul, mul_inv_cancel₀ hr0.ne']; simp
    have hli : li (single a b z) f = (r : ℂ) • li X f := by
      rw [← lieDeriv_real_smul hf.1, hsm, ← hzz]
    rw [hli, map_smul, huniq, smul_eq_mul]
    by_cases hab' : a.val + 1 = b.val
    · simp only [hab', if_true]
      have : (RCLike.re (c * z) : ℝ) = r * RCLike.re (c * z₁) := by
        rw [hzz, mul_left_comm, RCLike.re_ofReal_mul]
      rw [this]; push_cast; ring
    · simp [hab']
  · have e : dH a b f = ((Module.finrank ℝ 𝕜 : ℂ))⁻¹ • ((-I) • li (single a b RCLike.I) f + li (single a b 1) f) := by
      funext g
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      show (li (single a b 1) f g - I * li (single a b RCLike.I) f g) / (Module.finrank ℝ 𝕜 : ℂ) = _
      rw [div_eq_inv_mul]; ring
    have hd0 : (Module.finrank ℝ 𝕜 : ℂ) ≠ 0 := by
      have : 0 < Module.finrank ℝ 𝕜 := Module.finrank_pos
      exact_mod_cast this.ne'
    rw [e, map_smul, map_add, map_smul, hL f hf a b _ hab, hL f hf a b _ hab]
    by_cases hab' : a.val + 1 = b.val
    · simp only [hab', if_true, smul_eq_mul, mul_one]
      have h1 : (RCLike.re (c * (RCLike.I : 𝕜)) : ℝ) = -RCLike.im c := by rw [mul_comm, RCLike.I_mul_re]
      rw [h1]
      unfold c0 cc
      have hdd : (dd 𝕜 : ℂ) = (Module.finrank ℝ 𝕜 : ℂ) := rfl
      rw [hdd]
      field_simp
      push_cast
      ring_nf
    · simp [hab']

end GeneralLinearForms.Proofs₂.JacquetUnipotentEquivariance
