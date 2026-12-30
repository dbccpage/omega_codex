import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.PoleOrders.InverseFactorNonvanishing

open Filter Complex Matrix MeasureTheory Set RamanujanSelberg
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.PoleOrderRatio
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanConverse

theorem map_add_zero_pair (L : Multiset CharacterEntry) : L.map (· + ((0 : ℤ), (0 : ℂ))) = L := by
  have : (fun x : CharacterEntry => x + ((0 : ℤ), (0 : ℂ))) = id := by funext x; ext <;> simp
  rw [this, Multiset.map_id]

theorem main : ArchimedeanWhittakerIntegrals.FactorKernelDecayContourShift → ArchimedeanWhittakerIntegrals.KernelMellinTransforms → ArchimedeanWhittakerIntegrals.St_kl → ArchimedeanModels.MellinZetaFunctionalEquation → ZetaIntegralsNonvanishingTestFunction → St_rat := by
  intro hkd hmel hkl hzz hzN 𝕜 _ _ _ μ hSD n H _ j w L L' hw hG hG'
  have hμ := hSD.1
  obtain ⟨g₀, hg₀⟩ := Function.ne_iff.1 hw
  obtain ⟨σ₀, hσ⟩ := hzz 𝕜 μ n H j w hμ hG.1
  obtain ⟨c, hc, hkl'⟩ := hkl 𝕜 μ hμ
  obtain ⟨c', hc', hmel'⟩ := hmel 𝕜 μ hμ
  have hk₀ : IsRapidDecayAtZeroAndInfinity (leftFactorKernel 0 : 𝕜ˣ → ℂ) := (hkd 𝕜 0).1
  obtain ⟨r, hr⟩ := hG.1
  have cw : Continuous fun y : GL (Fin n) 𝕜 => w (g₀ * j y) := (hr g₀).1
  have nw : (fun y : GL (Fin n) 𝕜 => w (g₀ * j y)) ≠ 0 := fun h => hg₀ (by
    have := congrFun h 1
    simpa using this)
  have key : ∀ s : ℂ, s.re < -σ₀ → 0 < s.im → pL 𝕜 L s * reducedGammaFactorProd 𝕜 L' s = pL 𝕜 L' s * reducedGammaFactorProd 𝕜 L s := by
    intro s hs him
    obtain ⟨Ψ, hΨ, hZ⟩ := (hzN 𝕜 μ n _ s hμ cw nw).1
    have eZ : GodementJacquetIntegralLeft μ j w Ψ ((0 : ℤ), s) g₀ = GodementJacquetIntegralLeft μ (MonoidHom.id _) (fun y : GL (Fin n) 𝕜 => w (g₀ * j y)) Ψ ((0 : ℤ), s) 1 := by
      unfold GodementJacquetIntegralLeft; simp
    rw [← eZ] at hZ
    have hM : UnitsMellinTransform μ (leftFactorKernel 0 : 𝕜ˣ → ℂ) ((0 : ℤ), s) ≠ 0 := by
      rw [(hmel' 0 0 s).1, sub_zero, if_pos (wt0 𝕜), leftFactor_eq_expSquareProduct_mul]
      refine mul_ne_zero hc' (mul_ne_zero (Ex_ne _ _) ?_)
      unfold pL
      simpa using invLFactor_ne_zero_of_im_pos 𝕜 s him
    have E1 := hσ _ _ (hkl' 0 _ hk₀ L).1 (hkl' 0 _ hk₀ L).2.1 (hG.2 0 _ hk₀) Ψ ((0 : ℤ), s) g₀ (Or.inl ⟨hΨ, hs⟩)
    have E2 := hσ _ _ (hkl' 0 _ hk₀ L').1 (hkl' 0 _ hk₀ L').2.1 (hG'.2 0 _ hk₀) Ψ ((0 : ℤ), s) g₀ (Or.inl ⟨hΨ, hs⟩)
    rw [((hkl' 0 _ hk₀ L).2.2.1 s).1, ((hkl' 0 _ hk₀ L).2.2.1 s).2, map_add_zero_pair, leftFactor_eq_expSquareProduct_mul, rightFactor_eq_expSquareProduct_mul_reducedGamma] at E1
    rw [((hkl' 0 _ hk₀ L').2.2.1 s).1, ((hkl' 0 _ hk₀ L').2.2.1 s).2, map_add_zero_pair, leftFactor_eq_expSquareProduct_mul, rightFactor_eq_expSquareProduct_mul_reducedGamma] at E2
    generalize GodementJacquetIntegralLeft μ j w Ψ ((0 : ℤ), s) g₀ = Z at *
    generalize GodementJacquetIntegralRight μ j w (MatrixFourierTransform₂ μ Ψ) ((0 : ℤ), s) g₀ = Z' at *
    generalize UnitsMellinTransform μ (leftFactorKernel 0 : 𝕜ˣ → ℂ) ((0 : ℤ), s) = M at *
    have q1 : c ^ L.length * ExpSquareProduct (L : Multiset CharacterEntry) s * M ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero _ hc) (Ex_ne _ _)) hM
    have q2 : c ^ L'.length * ExpSquareProduct (L' : Multiset CharacterEntry) s * M ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero _ hc) (Ex_ne _ _)) hM
    have h1 : pL 𝕜 L s * Z = reducedGammaFactorProd 𝕜 L s * Z' := mul_left_cancel₀ q1 (by linear_combination E1)
    have h2 : pL 𝕜 L' s * Z = reducedGammaFactorProd 𝕜 L' s * Z' := mul_left_cancel₀ q2 (by linear_combination E2)
    exact mul_right_cancel₀ hZ (by linear_combination reducedGammaFactorProd 𝕜 L' s * h1 - reducedGammaFactorProd 𝕜 L s * h2)
  have d1 : Differentiable ℂ fun s => pL 𝕜 L s * reducedGammaFactorProd 𝕜 L' s := (differentiable_pL 𝕜 _).mul (differentiable_pRr 𝕜 _)
  have d2 : Differentiable ℂ fun s => pL 𝕜 L' s * reducedGammaFactorProd 𝕜 L s := (differentiable_pL 𝕜 _).mul (differentiable_pRr 𝕜 _)
  have hU : IsOpen {s : ℂ | s.re < -σ₀ ∧ 0 < s.im} :=
    (isOpen_lt continuous_re continuous_const).inter (isOpen_lt continuous_const continuous_im)
  have hz : (⟨-σ₀ - 1, 1⟩ : ℂ) ∈ {s : ℂ | s.re < -σ₀ ∧ 0 < s.im} := ⟨by simp, by simp⟩
  have := AnalyticOnNhd.eq_of_eventuallyEq (fun s _ => d1.analyticAt s) (fun s _ => d2.analyticAt s) (z₀ := (⟨-σ₀ - 1, 1⟩ : ℂ))
    (by filter_upwards [hU.mem_nhds hz] with s hs using key s hs.1 hs.2)
  exact fun s => congrFun this s

end GeneralLinearForms.Proofs₂.PoleOrderRatio
