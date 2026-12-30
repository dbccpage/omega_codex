import Gln.AutomorphicForms.GeneralLinear.RankinSelbergIntegrals.TestVectorFamilies

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.TestVectorGauge
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions

lemma zero_le_seminorm_boundedContinuous {k : Type} [Field k] [NumberField k] {n : ℕ} (N : ℕ) (w : AdelicBoundedContinuous k n) : 0 ≤ pN N w :=
  Real.iSup_nonneg fun y => div_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)

lemma adelicGauge_nonneg {k : Type} [Field k] [NumberField k] (N : ℕ) (M : (Ad k)ˣ) (a : Ad k) : 0 ≤ gz N M a := by
  unfold gz; split_ifs <;> positivity

lemma lev_mono {k : Type} [Field k] [NumberField k] {n : ℕ} {M : (Ad k)ˣ} {φ : G k n → ℂ} (v : Pl k)
    (h : Lev Set.univ M φ) : Lev {v} M φ := fun y g hy =>
  h y g ⟨hy.1, fun u hu => absurd (Set.mem_univ u) hu, hy.2.2⟩

theorem main : GeneralLinearForms.AdelicAnalysis.St_bas → GeneralLinearForms.SmoothVectors₃.SmoothFunctionGaugeEstimates → GeneralLinearForms.RankinSelbergIntegrals.FourierCoefficientGaugeBound := by
  intro _ hga k _ _ _ n c D C N hc hD
  obtain ⟨N', B, hB⟩ := hga k n c D C N hc hD
  refine ⟨N', max B 0, Units.map (algebraMap k (Ad k)).toMonoidHom (Units.mk0 c hc) * D⁻¹,
    le_max_right _ _, ?_⟩
  intro w M₂ p y o t hQ hS hI hL hy ho
  obtain ⟨h1, h2⟩ := hB w hQ p y t o hy ho
  have hnn : 0 ≤ ‖w‖ + pN N' w := add_nonneg (norm_nonneg _) (zero_le_seminorm_boundedContinuous _ _)
  by_cases h0 : co c p w (y * dg t * o) = 0
  · rw [h0, norm_zero]
    exact mul_nonneg (mul_nonneg (le_max_right _ _) hnn) (Finset.prod_nonneg fun i _ => adelicGauge_nonneg _ _ _)
  · have h3 : ∀ i ∈ Finset.univ.filter (fun i : Fin n => p ≤ i.val ∧ i.val + 1 < n),
        gz N (Units.map (algebraMap k (Ad k)).toMonoidHom (Units.mk0 c hc) * D⁻¹ * M₂) (rt t i).val
          = ((1 + ‖pinf (rt t i).val‖) ^ N)⁻¹ := by
      intro i hi
      rw [Finset.mem_filter] at hi
      unfold gz
      rw [if_pos]
      intro v
      have := h2 v M₂ hI (lev_mono v hL) h0 i hi.2.1 hi.2.2
      convert this using 3
      simp only [Units.val_mul, Units.coe_map, Units.val_mk0, RingHom.toMonoidHom_eq_coe,
        MonoidHom.coe_coe]
      ring
    rw [Finset.prod_congr rfl h3, Finset.prod_inv_distrib, ← div_eq_mul_inv, le_div_iff₀
      (Finset.prod_pos fun i _ => by positivity)]
    exact (h1 hS).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hnn)

end GeneralLinearForms.Proofs₂.TestVectorGauge
