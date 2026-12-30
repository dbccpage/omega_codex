import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.WeakEquations

open Filter Complex Matrix MeasureTheory Set
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.MellinTransformInterpolation
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittakerIntegrals

theorem interp {m σ σ1 σ2 C1 C2 r : ℝ} (hm : 0 < m) (h1 : σ ≤ σ1) (h2 : σ2 ≤ σ) (b1 : r ≤ C1 * m ^ σ1)
    (b2 : r ≤ C2 * m ^ σ2) : r ≤ (|C1| + |C2|) * m ^ σ := by
  have p : 0 ≤ m ^ σ := Real.rpow_nonneg hm.le _
  rcases le_total m 1 with h | h
  · calc r ≤ C1 * m ^ σ1 := b1
      _ ≤ |C1| * m ^ σ1 := mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hm.le _)
      _ ≤ |C1| * m ^ σ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hm h h1) (abs_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [abs_nonneg C2]) p
  · calc r ≤ C2 * m ^ σ2 := b2
      _ ≤ |C2| * m ^ σ2 := mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hm.le _)
      _ ≤ |C2| * m ^ σ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h h2) (abs_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [abs_nonneg C1]) p

theorem main : ModulusCharacterKernelRules → MellinEntireBoundedInStrips → St_Mc → EntireOfWeakEquation := by
  intro hc hb hM 𝕜 _ _ _ μ hμ X Y _ _ α β _ _ l l' u v kL kR σ₀ hl hl' hkL hkR hu hv he i
  have hL := fun σ (h : σ₀ < σ) => hM 𝕜 μ hμ X α l u kL hl hkL σ (hu σ h)
  have hR := fun σ (h : σ < -σ₀) => hM 𝕜 μ hμ Y β l' v kR hl' hkR σ (hv σ h)
  have hfe : (fun a : 𝕜ˣ => ∫ y, v y * kR (a * l' y) ∂β) = fun a : 𝕜ˣ => ∫ x, u x * kL (a * l x) ∂α :=
    funext fun a => (he a).symm
  have hK : IsRapidDecayAtZeroAndInfinity fun a : 𝕜ˣ => ∫ x, u x * kL (a * l x) ∂α := by
    refine ⟨(hL (σ₀ + 1) (by linarith)).1, fun σ => ?_⟩
    obtain ⟨C1, h1⟩ := (hL (max σ (σ₀ + 1)) (lt_of_lt_of_le (by linarith) (le_max_right _ _))).2.1
    obtain ⟨C2, h2⟩ := (hR (min σ (-σ₀ - 1)) (lt_of_le_of_lt (min_le_right _ _) (by linarith))).2.1
    refine ⟨|C1| + |C2|, fun a => ?_⟩
    have h2a := h2 a
    rw [← he a] at h2a
    exact interp ((hc 𝕜).2.1 _ a.ne_zero) (le_max_left _ _) (min_le_left _ _) (h1 a) h2a
  refine ⟨_, hb 𝕜 μ hμ _ hK i, fun s hs => ?_, fun s hs => ?_⟩
  · exact (((hL s.re hs).2.2 (i, s) rfl).2).symm
  · have := ((hR s.re hs).2.2 (i, s) rfl).2
    rw [hfe] at this
    exact this.symm
end GeneralLinearForms.Proofs₂.MellinTransformInterpolation
