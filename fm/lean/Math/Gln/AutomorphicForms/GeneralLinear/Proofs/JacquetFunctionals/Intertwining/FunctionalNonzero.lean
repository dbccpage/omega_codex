import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.IntertwiningConstant.Cancellation
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.UnipotentCoordinates.ColumnDecomposition

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetSwapFormula
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals
open GeneralLinearForms.Proofs₂.UnipotentColumnDecomposition (nN_val nM continuous_unipotentMatrix₄)
open GeneralLinearForms.Proofs₂.JacquetIntertwiningConstant (continuous_addChar_rclike norm_addChar_apply ctk)

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem gF (f : Fin n → CharacterEntry) (i : Fin n) : (List.ofFn f).getD i.val 0 = f i := by
  simp [List.getD_eq_getElem?_getD]

theorem gF' (f : Fin n → CharacterEntry) (j : ℕ) (h : n ≤ j) : (List.ofFn f).getD j 0 = 0 :=
  List.getD_eq_default _ _ (by simpa using h)

theorem shiftExponents_getD_val (L : List CharacterEntry) (z : Fin n → ℂ) (i : Fin n) : (auxiliaryItem₄ L z).getD i.val 0 = ((L.getD i 0).1, (L.getD i 0).2 + z i) := gF _ i

theorem swL_lnp_eq_shl_swL (L : List CharacterEntry) (p q : Fin n) (s : ℂ) :
    swL n p q (parameterCoordinateLine L p s) = auxiliaryItem₄ (swL n p q L) (s • (Pi.single q 1 : Fin n → ℂ)) := by
  unfold swL parameterCoordinateLine
  conv_rhs => unfold auxiliaryItem₄
  congr 1
  funext i
  rw [shiftExponents_getD_val, gF]
  congr 2
  simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  congr 1
  by_cases h1 : i = q
  · subst h1; simp
  · rw [if_neg h1, if_neg]
    intro h2
    have h3 := congrArg (Equiv.swap p q) h2
    simp at h3
    exact h1 h3

theorem chi_s (L : List CharacterEntry) (p q : Fin n) (hpq : p ≠ q) (s : ℂ) :
    (parameterCoordinateLine L p s).getD p 0 - (parameterCoordinateLine L p s).getD q 0 = ((L.getD p 0 - L.getD q 0).1, (L.getD p 0 - L.getD q 0).2 + s) := by
  unfold parameterCoordinateLine
  rw [shiftExponents_getD_val, shiftExponents_getD_val]
  ext
  · simp
  · simp [hpq.symm]; ring

theorem differentiable_invLFactor_affine (𝕜 : Type) [RCLike 𝕜] (i : ℤ) (a b : ℂ) : Differentiable ℂ fun s : ℂ => iL 𝕜 (i, a + b * s) := by
  unfold iL
  have h : Differentiable ℂ fun s : ℂ => a + b * s := by fun_prop
  split_ifs
  · exact differentiable_Gammaℝ_inv.comp (h.add_const (wt 𝕜 i : ℂ))
  · exact differentiable_Gammaℂ_inv.comp (h.add_const ((wt 𝕜 i : ℂ) / 2))

theorem E_diff (i : ℤ) (z ε : ℂ) (e : 𝕜ˣ) : Differentiable ℂ fun s : ℂ => ε * ch (-i, 1 - (z + s)) e * iR 𝕜 (i, z + s) := by
  unfold ArchimedeanWhittaker.ch iR
  have h := differentiable_invLFactor_affine 𝕜 (-i) (1 - z) (-1)
  have e1 : ∀ s : ℂ, 1 - (z + s) = 1 - z + -1 * s := fun s => by ring
  simp only [e1]
  fun_prop

theorem sup_cont : Continuous fun x : {p : Fin n × Fin n // p.1 < p.2} → 𝕜 => sup 0 (nN x) := by
  unfold sup
  simp only [nN_val]
  refine continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => ?_
  split_ifs
  · exact continuous_unipotentMatrix₄.matrix_elem a b
  · exact continuous_const

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

theorem nz (big1 : St_big1) (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (c : 𝕜) (hL : IsLam (n := n) μ c (lam μ c)) (L : List CharacterEntry) :
    ∃ f ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n) L, lam μ c L f ≠ 0 := by
  by_contra! h
  have hk : Continuous fun x : {p : Fin n × Fin n // p.1 < p.2} → 𝕜 => ek (-(c * sup 0 (nN x))) :=
    continuous_addChar_rclike.comp (continuous_const.mul sup_cont).neg
  have H : ∀ᵐ x ∂(Measure.pi fun _ : {p : Fin n × Fin n // p.1 < p.2} => μ), ek (-(c * sup 0 (nN x))) = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hk.locallyIntegrable fun g hg hgc => ?_
    have g1 : ContDiff ℝ ∞ (fun x => (g x : ℂ)) := Complex.ofRealCLM.contDiff.comp hg
    have g2 : HasCompactSupport (fun x => (g x : ℂ)) := hgc.comp_left (g := fun r : ℝ => (r : ℂ)) (by simp)
    obtain ⟨f, hf, hfx⟩ := big1 𝕜 n L (fun x => (g x : ℂ)) ⟨g1, g2⟩
    have hi : Integrable (fun x => f (wl n * nN x) * ek (-(c * sup 0 (nN x)))) (Measure.pi fun _ => μ) := by
      simp only [hfx]
      exact (g1.continuous.mul hk).integrable_of_hasCompactSupport g2.mul_right
    have := hL.int L f hf hi
    rw [h f hf, UnipotentIntegral₂] at this
    simp only [hfx] at this
    simp only [Complex.real_smul]
    exact this.symm
  have H2 : ∀ᵐ x ∂(Measure.pi fun _ : {p : Fin n × Fin n // p.1 < p.2} => μ), False := by
    filter_upwards [H] with x hx
    have := norm_addChar_apply (-(c * sup 0 (nN x)))
    rw [hx] at this; simp at this
  rw [Filter.eventually_false_iff_eq_bot, ae_eq_bot] at H2
  have h3 := isOpen_univ.measure_pos (Measure.pi fun _ : {p : Fin n × Fin n // p.1 < p.2} => μ) Set.univ_nonempty
  rw [H2] at h3; simp at h3

end GeneralLinearForms.Proofs₂.JacquetSwapFormula
