import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalSphericalIntegrals.ProductOverRoots

open Complex Finset
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.SphericalRootProduct
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SpinorDefinitions GeneralLinearForms.LocalSphericalIntegrals

theorem localFactor_zero₂ {n : ℕ} (d : Bool) (q : ℝ) (b : Fin n → ℂ) (α : RadicalRoot d n) :
    fac 0 q b α = (1 - b α.1.1 * b α.1.2 / q) / (1 - b α.1.1 * b α.1.2) := by
  simp [fac]

theorem localFactor_one {n : ℕ} (d : Bool) (q : ℝ) (b : Fin n → ℂ) (hq : 1 < q) (hb : ∀ i, ‖b i‖ < 1) (α : RadicalRoot d n) :
    fac 1 q b α = (fun p : Fin n × Fin n => if p.1 = p.2 then (1 + √q * b p.1) / (1 + b p.1 / √q) else (q : ℂ)) α.1 *
      ((1 - b α.1.1 * b α.1.2 / q) / (1 - b α.1.1 * b α.1.2)) := by
  unfold fac
  by_cases h : α.1.1 = α.1.2
  · simp only [← h, and_self, if_true]
    set z := b α.1.1 with hz
    have hs1 : (1 : ℝ) < √q := by
      rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt zero_le_one hq
    have hs0 : ((√q : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (√q : ℝ) ≠ 0)
    have hsq : (q : ℂ) = ((√q : ℝ) : ℂ) * ((√q : ℝ) : ℂ) := by
      exact_mod_cast (Real.mul_self_sqrt (by linarith : (0 : ℝ) ≤ q)).symm
    have hB : 1 + z / ((√q : ℝ) : ℂ) ≠ 0 := by
      intro h0
      have h1 : z = -((√q : ℝ) : ℂ) := by
        field_simp at h0
        linear_combination h0
      have h2 := hb α.1.1
      rw [← hz, h1, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at h2
      linarith
    have hC : 1 - z * z / (q : ℂ) = (1 - z / ((√q : ℝ) : ℂ)) * (1 + z / ((√q : ℝ) : ℂ)) := by
      rw [hsq]; field_simp; ring
    rw [hC, pow_two]
    generalize 1 + z / ((√q : ℝ) : ℂ) = B at hB ⊢
    field_simp
  · simp [h]

theorem main : RootFactorProduct := by
  intro n d q b hq hb
  refine ⟨?_, ?_, fun a c => cFunction_map_mul d q a c⟩
  · rw [cFunction_eq_prod_roots]; exact Finset.prod_congr rfl fun α _ => localFactor_zero₂ d q b α
  · rw [Finset.prod_congr rfl fun α _ => localFactor_one d q b hq (fun i => (hb i).2) α, Finset.prod_mul_distrib, ← cFunction_eq_prod_roots,
      prod_roots_eq_prod_lt_mul_prod_diag d (fun p : Fin n × Fin n => if p.1 = p.2 then (1 + √q * b p.1) / (1 + b p.1 / √q) else (q : ℂ))]
    have h1 : ∏ p ∈ univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
        (if p.1 = p.2 then (1 + √q * b p.1) / (1 + b p.1 / √q) else (q : ℂ)) = (q : ℂ) ^ n.choose 2 := by
      rw [← cardLt]
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [if_neg (ne_of_lt (Finset.mem_filter.1 hp).2)]
    rw [h1]
    have h2 : invProdWithSqrtFactor d q (univ.val.map b) = (∏ i, (b i)⁻¹) * (if d = true then ∏ i, (1 + √q * b i) / (1 + b i / √q) else 1) := by
      unfold invProdWithSqrtFactor
      rw [Multiset.map_map]
      change ∏ i, _ = _
      simp only [Function.comp]
      rw [Finset.prod_mul_distrib]
      cases d <;> simp
    rw [h2]
    simp only [if_true]
    ring

end GeneralLinearForms.Proofs₂.SphericalRootProduct
