import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalSphericalIntegrals.OneRoot.ValueAtOne

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ENNReal Matrix.Norms.Operator Topology symmDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.OneRootIntegration
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.SpinorGroup GeneralLinearForms.LocalSphericalIntegrals

theorem alg_long (Z Q P A : ℂ) (hQ : Q ≠ 0) (hP : 1 - P ≠ 0) :
    Z * (A + A * (1 - Q⁻¹) * (P / (1 - P))) = Z * ((1 - P / Q) / (1 - P)) * A := by
  field_simp
  ring

theorem alg_short (s b A B : ℂ) (hs : s ≠ 0) (hP : 1 - b * b ≠ 0) (hB : B * (b * b) = s * b * A) :
    A + B * (1 - (s ^ 2)⁻¹) * (b * b / (1 - b * b)) = (1 + s * b) * (1 - b / s) / (1 - b ^ 2) * A := by
  have e : B * (1 - (s ^ 2)⁻¹) * (b * b / (1 - b * b)) = (B * (b * b)) * ((1 - (s ^ 2)⁻¹) / (1 - b * b)) := by ring
  have hP' : 1 - b ^ 2 ≠ 0 := by rwa [sq]
  rw [e, hB, sq b]
  field_simp
  ring

theorem main : NumberFieldPlaces.St_q1 → TwistsAndConjugates.UniformiserAndDetCompatibility → SpinorGroup.AllLeviEmbeddingProperties → SpinorGroup.St_nn → SpinorGroup.St_act → SpinorGroup.St_cont → SpinorGroup.St_rot → SpinorGroup.St_comm → SpinorGroup.St_wall → LocalHaarMeasureProperties →
    St_geo → LocalSphericalDataStatement → St_sec → St_step := by
  intro hq1 hpl hmt hnn _ hcont hrot hcomm hwall hmu hgeo hkv hsec k _ _ v n d θ ε χ b α F hθ hε hχ hC hb hb1 hbn
  have hN := hnn (kv v) n d
  have hq : (2 : ℝ) ≤ q v := (hq1 k).1 v
  have hqc : (q v : ℂ) ≠ 0 := by exact_mod_cast (by linarith : q v ≠ 0)
  have eY : (q v : ℂ) * (χ α.1.1 * χ α.1.2 / ε ^ 2) = b α.1.1 * b α.1.2 := by
    rw [← mul_div_assoc, ← mul_assoc, hb, mul_div_cancel_left₀ _ (pow_ne_zero 2 hε)]
  have hY : ‖(q v : ℂ) * (χ α.1.1 * χ α.1.2 / ε ^ 2)‖ < 1 := by rw [eY]; exact hbn
  have h1P : 1 - b α.1.1 * b α.1.2 ≠ 0 := by
    intro h
    have h' : b α.1.1 * b α.1.2 = 1 := by linear_combination -h
    rw [h'] at hbn
    simp at hbn
  refine ⟨fun g hg => integ hN hq1 hmu hgeo hcont hkv hsec hrot hwall hχ hC hY g hg,
    Ch_wall_succ_integral_nb_single hN hq1 hmt hmu hrot hwall hcomm hC, ?_⟩
  by_cases hS : α.1.1 = α.1.2 ∧ θ = 1
  · obtain ⟨hα, rfl⟩ := hS
    have hcard : ({α.1.1, α.1.2} : Finset (Fin n)).card = 1 := by rw [← hα]; simp
    rw [value hN hq1 hmu hgeo hkv hrot hwall hχ hC hY 0 1 (by rw [order_units_one_of_haar hmu]; simp) (by rw [hcard]; norm_num)
      (by rw [hcard]; norm_num), eY]
    have hB := zpow_mul_apply_rootWeylElement_one hN hmt hmu hpl hkv hC hα
    rw [zpow_one, zpow_one] at hB
    have hs := hb1 hα
    have hs2 : ((√(q v) : ℝ) : ℂ) ^ 2 = (q v : ℂ) := by
      rw [← ofReal_pow, Real.sq_sqrt (by linarith)]
    have hs0 : ((√(q v) : ℝ) : ℂ) ≠ 0 := by
      intro h; rw [h] at hs2; exact hqc (by rw [← hs2]; simp)
    have hBb : F (mm α 1) * (b α.1.1 * b α.1.1) = ((√(q v) : ℝ) : ℂ) * b α.1.1 * F 1 :=
      mul_left_cancel₀ (hχ α.1.1) (by linear_combination (b α.1.1 * b α.1.1) * hB - (b α.1.1 * F 1) * hs)
    unfold fac
    rw [if_pos ⟨hα, rfl⟩, zpow_zero, one_mul, ← hα, ← hs2]
    rw [← hα] at h1P
    exact alg_short _ _ _ _ hs0 h1P hBb
  · have hcard : θ * (({α.1.1, α.1.2} : Finset (Fin n)).card : ℤ) = 2 * θ := by
      by_cases hα : α.1.1 = α.1.2
      · have h0 : θ = 0 := by
          rcases hθ with h | h
          · exact h
          · exact absurd ⟨hα, h⟩ hS
        rw [h0]; simp
      · rw [Finset.card_pair hα]; push_cast; ring
    obtain ⟨y₀, h0⟩ := exists_order_eq₂ (v := v) hmu hpl (-θ)
    rw [value hN hq1 hmu hgeo hkv hrot hwall hχ hC hY θ y₀ h0 (by rw [hcard]) (by rw [hcard]; linarith),
      apply_rootWeylElement_eq_apply_one hN hq1 hmu hkv hC y₀ (by rw [h0, hcard]; ring), eY]
    unfold fac
    rw [if_neg hS]
    exact alg_long _ _ _ _ hqc h1P

end GeneralLinearForms.Proofs₂.OneRootIntegration
