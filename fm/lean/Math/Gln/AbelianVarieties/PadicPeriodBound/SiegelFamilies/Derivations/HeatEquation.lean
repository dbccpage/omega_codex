import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Endomorphisms.FourTermRelation
import Gln.AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.TorsionRepresentations.Restriction

open Complex Matrix Filter Topology
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing
namespace Q
variable {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g} {Z : Lin n g} {c : Fin g → ℕ}

theorem leg (h : Φ.Fam l) {τ} (hτ : τ ∈ Φ.T) (x y) :
    (Φ.η τ *ᵥ y) ⬝ᵥ (Φ.P τ *ᵥ x) - (Φ.η τ *ᵥ x) ⬝ᵥ (Φ.P τ *ᵥ y) = 2 * Real.pi * I * IntMatrixBilinearForm Φ.E x y := by
  obtain ⟨Θ, -, hE, hP, hη, -⟩ := h.klein τ hτ
  rw [← hE, ← hP, ← hη, Θ.leg]
theorem onto (h : Φ.Fam l) {τ} (hτ : τ ∈ Φ.T) (z) : ∃ x, Φ.P τ *ᵥ rc x = z := by
  obtain ⟨Θ, -, hE, hP, hη, -⟩ := h.klein τ hτ
  rw [← hP]; exact Θ.onto z
theorem function_is_analytic (h : Φ.Fam l) {τ} (hτ : τ ∈ Φ.T) (i z) : AnalyticAt ℂ (Φ.θ i τ) z := by
  obtain ⟨Θ, -, -, -, -, hθ⟩ := h.klein τ hτ
  rw [← congrFun hθ i]; exact Θ.an i z trivial
theorem exp_half_symplecticForm_eq (x y : Vr g) : ee (RealAlternatingForm x y / 2) = exp (2 * Real.pi * I * IntMatrixBilinearForm (StandardAlternatingMatrix₂ ℤ g) (rc x) (rc y) / 2) := by
  unfold ee
  congr 1
  rw [RealAlternatingForm, ← symplecticForm_map_intCast (S := ℝ)]
  simp only [IntMatrixBilinearForm, dotProduct, mulVec, Finset.mul_sum, mul_assoc, map_apply, rc]
  push_cast
  simp only [← Finset.mul_sum]
  ring
theorem rc_add (x y : Vr g) : rc (x + y) = rc x + rc y := by funext i; simp [rc]

theorem transl (hS : Std Φ Z c) (h : Φ.Fam l) : ∃ (o : Φ.ι) (b : Φ.ι → Fin (g + g) → ℂ), ∀ τ ∈ Φ.T, ∀ i x,
    Φ.Ψ i x τ = exp (2 * Real.pi * I * IntMatrixBilinearForm Φ.E (b i) x / 2) • Φ.Ψ o (x + b i) τ := by
  obtain ⟨β, hβ⟩ := hS.th
  refine ⟨β.symm 0, fun i => rc (ch (β i)), fun τ hτ i x => funext fun z => ?_⟩
  obtain ⟨ν, -, hν⟩ := hβ τ hτ
  obtain ⟨x', hx⟩ := onto h hτ (Φ.P τ *ᵥ x + z)
  have e1 := hν i x'
  have e2 := hν (β.symm 0) (x' + ch (β i))
  rw [Equiv.apply_symm_apply, B.thetaChar_zero_eq_theta, rc_add] at e2
  rw [X0, tr, mul_left_comm, ← e2, exp_half_symplecticForm_eq, ← hS.E_eq, ← leg h hτ] at e1
  rw [← leg h hτ]
  simp only [Raw.Ψ, mulVec_add, hx, add_zero, Pi.smul_apply, smul_eq_mul] at e1 ⊢
  rw [exp_neg, inv_mul_eq_iff_eq_mul₀ (exp_ne_zero _)] at e1
  rw [e1, add_right_comm (Φ.P τ *ᵥ x) z]
  simp only [← mul_assoc, ← exp_add]
  congr 2
  simp only [add_dotProduct, dotProduct_add, smul_add, dotProduct_smul, smul_eq_mul]
  ring

theorem partialDeriv_const_smul (k : Fin g) (a : ℂ) (f : (Fin g → ℂ) → ℂ) : pd k (a • f) = a • pd k f := by
  funext z
  simp [pd, fderiv_const_smul_field]

theorem exists_heat_equation_coefficients (hS : Std Φ Z c) (h : Φ.Fam l) (ν) : ∃ (α : Fin g × Fin g → Φ.Reg) (c : Φ.Reg), ∀ y ∈ Φ.T, ∀ i x,
    partialDerivAt ν (fun ξ => Φ.Ψ i x (Φ.sec y ξ) 0) 0 = c.1 y * Φ.Ψ i x y 0 + ∑ s, (α s).1 y * pd s.1 (pd s.2 (Φ.Ψ i x y)) 0 := by
  obtain ⟨o, b, e⟩ := transl hS h
  obtain ⟨α, c, hc⟩ := h.heat ν o
  refine ⟨α, c, fun y hy i x => ?_⟩
  obtain ⟨s1, s2, -⟩ := h.chart.2 y hy
  have ev : (fun ξ => Φ.Ψ i x (Φ.sec y ξ) 0) =ᶠ[𝓝 0]
      exp (2 * Real.pi * I * IntMatrixBilinearForm Φ.E (b i) x / 2) • fun ξ => Φ.Ψ o (x + b i) (Φ.sec y ξ) 0 := by
    filter_upwards [s1.continuousAt.eventually (h.dom.1.mem_nhds (by rwa [s2]))] with ξ hξ
    rw [e _ hξ i x]; rfl
  have := hc y hy (x + b i)
  rw [partialDerivAt] at this ⊢
  rw [ev.fderiv_eq, fderiv_const_smul_field, e y hy i x]
  simp only [partialDeriv_const_smul, Pi.smul_apply, smul_eq_mul, ContinuousLinearMap.smul_apply, this, mul_add, Finset.mul_sum, mul_left_comm]
end Q
open Q

theorem heatRow_of (hK : Stk) : HeatRow := by
  intro K₀ n g Φ Z c l _ hS h
  refine ⟨fun τ hτ i => ⟨fun z => (function_is_analytic h hτ i z).differentiableAt, fun m v => ?_⟩, fun ν => ?_⟩
  · obtain ⟨β, hβ⟩ := hS.th
    obtain ⟨ν, -, hν⟩ := hβ τ hτ
    obtain ⟨x, rfl⟩ := onto h hτ v
    have e := hν i (x + zr (4 • m))
    have e4 : rc (zr (4 • m)) = zc (4 • m) := by funext j; simp [rc, zr, zc]
    have e2 : zc (2 • m) = (1 / 2 : ℂ) • zc (4 • m) := by funext j; simp [zc]; ring
    rw [B.per4 (hK.facts g).toFacts (hS.sieg τ hτ).1, mul_left_comm, ← hν, exp_half_symplecticForm_eq, ← hS.E_eq, ← leg h hτ, rc_add, e4] at e
    simp only [Raw.Ψ, mulVec_add, add_zero] at e
    rw [exp_neg, inv_mul_eq_iff_eq_mul₀ (exp_ne_zero _)] at e
    rw [e, e2]
    simp only [← mul_assoc, ← exp_add]
    congr 2
    simp only [add_dotProduct, dotProduct_add, smul_add, dotProduct_smul, smul_eq_mul, mulVec_smul]
    push_cast
    ring
  · obtain ⟨α, c, hc⟩ := exists_heat_equation_coefficients hS h ν
    exact ⟨α, c.1, hc⟩

end MumfordTateTateForms.LG.LevelRing
