import Gln.AutomorphicForms.GeneralLinear.CayleyRelation.FourierTransformRelation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.DeeplyRamifiedTwistRelation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels GeneralLinearForms.DeterminantOperators GeneralLinearForms.CayleyRelation

theorem main : ArchimedeanModels.TwistedEulerProductConvergence → CayleyRelation.St_tDe → CayleyRelation.FourierCayleyDualSide → CayleyRelation.ExistsTestFunctionZetaNonzero → CayleyRelation.GodementJacquetTestFunction → CayleyRelation.St_rec → CayleyRelation.St_rel := by
  intro hlrB htDe htrf ha0T hgjb hrec k _ _ _ M₀ T a l hEx
  rintro ⟨n, M, φ, hn, vec, hWI⟩
  obtain ⟨j₀, hj⟩ := hgjb k n M₀ T M a φ hn hEx vec
  refine ⟨j₀, fun j hjj χ hχ => ?_⟩
  obtain ⟨he1, μ, κ, b₁, c, hκ, hZ⟩ := hj j hjj χ hχ
  intro H H' σ₁ hH hH'
  obtain ⟨c5, hc5, htr⟩ := htrf k n
  set σ₂ : ℝ := max σ₁ ((n : ℝ) * n + 2) with hσ₂
  have l1 : σ₁ ≤ σ₂ := le_max_left _ _
  have l2 : (n : ℝ) * n + 2 ≤ σ₂ := le_max_right _ _
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  obtain ⟨b, hTF, w₀, hw₀, hA⟩ := ha0T k n T M a φ (σ₂ + n) hn vec
  obtain ⟨dD, cD, -, -⟩ := htDe k n b hTF.1 hTF.2.1
  obtain ⟨Z, bZ, hZb⟩ := hZ b hTF.1 hTF.2.1
  obtain ⟨Z', bZ', hZb'⟩ := hZ (ProductSquaredCayleyOperator b) dD cD
  have hd : ∀ d : ℂ, Differentiable ℂ fun s : ℂ => s + d := fun d => differentiable_id.add_const d
  refine ⟨fun s => Z' (s + ((n : ℂ) - 1) / 2), fun s => Z (s - 2 + ((n : ℂ) - 1) / 2), c5 * exp (-(2 * b₁)), σ₂ + 2, bZ'.1.comp (hd _),
    bZ.1.comp ((differentiable_id.sub_const 2).add_const _), mul_ne_zero hc5 (exp_ne_zero _), ?_, ?_, ?_⟩
  · set s₀ : ℂ := w₀ - ((n : ℂ) - 1) / 2 with hs₀
    have hre : s₀.re = w₀.re - ((n : ℝ) - 1) / 2 := by
      have : ((n : ℂ) - 1) / 2 = (((n : ℝ) - 1) / 2 : ℝ) := by push_cast; ring
      rw [hs₀, this, Complex.sub_re, Complex.ofReal_re]
    have hs2 : σ₂ < s₀.re := by rw [hre]; linarith
    refine ⟨s₀ + 2, ?_⟩
    have e1 : s₀ + 2 - 2 + ((n : ℂ) - 1) / 2 = s₀ + ((n : ℂ) - 1) / 2 := by ring
    have e2 : s₀ + ((n : ℂ) - 1) / 2 = w₀ := by rw [hs₀]; ring
    show Z (s₀ + 2 - 2 + ((n : ℂ) - 1) / 2) ≠ 0
    rw [e1, (hZb s₀ (by linarith)).1 (H s₀) (hH s₀ (by linarith)), e2]
    obtain ⟨C, hC⟩ := hlrB k T a (DeepCharacters.dc χ) n 1 s₀.re (fun u hu => ⟨(vec.loc u hu).1.1.le, he1 u hu, fun z hz => by
      rw [Real.rpow_one]; exact (vec.loc u hu).2.2 z hz⟩) (by nlinarith)
    obtain ⟨L, hL, hL0, -⟩ := hC s₀ rfl
    have : H s₀ = L := (hH s₀ (by linarith)).unique hL
    rw [this]
    exact mul_ne_zero (mul_ne_zero (by exact_mod_cast hκ.ne') hL0) hA
  · intro s hs
    have r2 : (s - 2).re = s.re - 2 := by simp
    show Z' (s + ((n : ℂ) - 1) / 2) * H (s - 2) = _ * H s * Z (s - 2 + ((n : ℂ) - 1) / 2)
    rw [(hZb' s (by linarith)).1 (H s) (hH s (by linarith)), (hZb (s - 2) (by rw [r2]; linarith)).1 (H (s - 2)) (hH (s - 2) (by rw [r2]; linarith)),
      hrec k n T M a φ l b s hn vec hWI hTF]
    ring
  · intro s hs
    have r2 : (s + 2).re = s.re + 2 := by simp
    have e1 : 1 - s - 2 + ((n : ℂ) - 1) / 2 = 1 - (s + 2) + ((n : ℂ) - 1) / 2 := by ring
    have e2 : s + ((n : ℂ) - 1) / 2 + 2 = s + 2 + ((n : ℂ) - 1) / 2 := by ring
    have e3 : exp (-(2 * (b₁ : ℂ))) * exp (b₁ * (s + 2)) = exp (b₁ * s) := by rw [← Complex.exp_add]; congr 1; ring
    show Z' (1 - s + ((n : ℂ) - 1) / 2) * H' (s + 2) = c5 * exp (-(2 * b₁)) * H' s * Z (1 - s - 2 + ((n : ℂ) - 1) / 2)
    rw [e1, (hZb' s (by linarith)).2 (H' s) (hH' s (by linarith)), (hZb (s + 2) (by rw [r2]; linarith)).2 (H' (s + 2)) (hH' (s + 2) (by rw [r2]; linarith)),
      htr M μ φ b _ hTF.1 hTF.2.1, e2, ← e3]
    ring

end GeneralLinearForms.Proofs₂.DeeplyRamifiedTwistRelation
