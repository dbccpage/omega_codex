import Gln.ArtinConjecture.AllFieldsProofs.Analysis.CoefficientValues.UniversalSymmetry.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.AnalyticCoefficientValues.SymU_Core
open ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc

variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K]

theorem orth_best {r : ℕ} (e : Fin r → ℂ_[p]) (z : ℂ_[p]) :
    ∃ b : Fin r → ℂ_[p], (∀ i, b i ∈ CritCl.NormalClosureCoefficientField K) ∧
      ∀ d : Fin r → ℂ_[p], (∀ i, d i ∈ CritCl.NormalClosureCoefficientField K) → ‖z - ∑ i, b i * e i‖ ≤ ‖z - ∑ i, d i * e i‖ := by
  let Ls : Submodule ℚ_[p] ℂ_[p] :=
    (IntermediateField.normalClosure ℚ_[p] K (PadicAlgCl p)).toSubalgebra.toSubmodule.map
      (IsScalarTower.toAlgHom ℚ_[p] (PadicAlgCl p) ℂ_[p]).toLinearMap
  have hn : FiniteDimensional ℚ_[p]
      ↥(IntermediateField.normalClosure ℚ_[p] K (PadicAlgCl p)).toSubalgebra.toSubmodule :=
    (inferInstance : FiniteDimensional ℚ_[p] ↥(IntermediateField.normalClosure ℚ_[p] K (PadicAlgCl p)))
  have mem {x : ℂ_[p]} : x ∈ CritCl.NormalClosureCoefficientField K ↔ x ∈ Ls := Iff.rfl
  let Φ : (Fin r → Ls) →ₗ[ℚ_[p]] ℂ_[p] :=
    ∑ i, (LinearMap.mulRight ℚ_[p] (e i)).comp (Ls.subtype.comp (LinearMap.proj i))
  have hΦ (x : Fin r → Ls) : Φ x = ∑ i, (x i : ℂ_[p]) * e i := by simp [Φ]
  have := FiniteDimensional.proper ℚ_[p] (LinearMap.range Φ)
  have hc : Continuous (fun w : LinearMap.range Φ => ‖z - (w : ℂ_[p])‖) := by fun_prop
  obtain ⟨w, hw, hmin⟩ := (isCompact_closedBall (0 : LinearMap.range Φ) ‖z‖).exists_isMinOn
    ⟨0, by simp⟩ hc.continuousOn
  obtain ⟨x, hx⟩ := w.2
  refine ⟨fun i => x i, fun i => mem.2 (x i).2, fun d hd => ?_⟩
  rw [← hΦ x, hx]
  let u : LinearMap.range Φ := ⟨_, fun i => ⟨d i, mem.1 (hd i)⟩, rfl⟩
  have hu : (u : ℂ_[p]) = ∑ i, d i * e i := hΦ _
  rw [← hu]
  by_cases h : ‖u‖ ≤ ‖z‖
  · exact hmin (mem_closedBall_zero_iff.2 h)
  · have h0 : ‖z - (w : ℂ_[p])‖ ≤ ‖z - ((0 : LinearMap.range Φ) : ℂ_[p])‖ := hmin (by simp)
    have h1 : ‖(u : ℂ_[p])‖ ≤ max ‖z‖ ‖(u : ℂ_[p]) - z‖ := by
      simpa using IsUltrametricDist.norm_add_le_max z ((u : ℂ_[p]) - z)
    simp only [ZeroMemClass.coe_zero, sub_zero] at h0
    rw [norm_sub_rev z (u : ℂ_[p])]
    have h2 : ‖z‖ < ‖(u : ℂ_[p])‖ := not_le.1 h
    rcases le_max_iff.1 h1 with h3 | h3 <;> linarith

omit [FiniteDimensional ℚ_[p] K] in
theorem orth_scale {z : ℂ_[p]} (hz : z ≠ 0) :
    ∃ q : ℂ_[p], q ∈ CritCl.NormalClosureCoefficientField K ∧ q ≠ 0 ∧ (p : ℝ)⁻¹ ≤ ‖q * z‖ ∧ ‖q * z‖ ≤ 1 := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have p0 : (0 : ℝ) < p := zero_lt_one.trans hp
  obtain ⟨n, h1, h2⟩ := exists_mem_Ico_zpow (norm_pos_iff.2 hz) hp
  have pc : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have np : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]) p, norm_algebraMap', Padic.norm_p]
  refine ⟨(p : ℂ_[p]) ^ (n + 1), zpow_mem (natCast_mem (CritCl.NormalClosureCoefficientField K) p) _, zpow_ne_zero _ pc, ?_, ?_⟩
  · rw [norm_mul, norm_zpow, np, inv_zpow, ← div_eq_inv_mul, le_div_iff₀ (zpow_pos p0 _), zpow_add_one₀ p0.ne']
    calc (p : ℝ)⁻¹ * ((p : ℝ) ^ n * p) = (p : ℝ) ^ n := by field_simp
      _ ≤ ‖z‖ := h1
  · rw [norm_mul, norm_zpow, np, inv_zpow, ← div_eq_inv_mul, div_le_one (zpow_pos p0 _)]
    exact h2.le

end ArtinAllFieldsProofs.AnalyticCoefficientValues.SymU_Core
