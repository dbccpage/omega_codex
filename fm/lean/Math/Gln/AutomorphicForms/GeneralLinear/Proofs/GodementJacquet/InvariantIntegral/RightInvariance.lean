import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.InvariantIntegral.Unfolding

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.TriangularInvariantIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet
open GeneralLinearForms.GodementJacquet.BorelIntegrationFormula GeneralLinearForms.GodementJacquet.MatrixIwasawaIntegration

variable {K : Type} [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K] {n : ℕ}
  {μ : Measure K} {Kp : ∀ n, Subgroup (GL (Fin n) K)} {Ts : ∀ n, Set (Mx n K → ℂ)}

def Q (μ : Measure K) (φ : GL (Fin n) K → ℝ≥0∞) (x : GL (Fin n) K) : ℝ≥0∞ :=
  ∫⁻ b, W b * φ (bb b * x) ∂(Measure.pi fun _ : Tri n => μ)

theorem UT_uni_mul_dg (y : GL (Fin n) K) (t : Fin n → Kˣ) (hy : Uni y) : IsUpperTriangularMatrix₂ (y * dg t).val := fun _ _ h => u_low y t hy h

theorem Q_const (hlin : St_lin) (hL : Lc μ Kp Ts) (φ : GL (Fin n) K → ℝ≥0∞) (hφ : Measurable φ)
    (hK : ∀ x, ∀ κ ∈ Kp n, φ (x * κ) = φ x) (x : GL (Fin n) K) : Q μ φ x = Q μ φ 1 := by
  obtain ⟨y, t, κ, hy, hκ, hx, -⟩ := hL.iw n x _ (BorelZetaIntegralFormula.bn_sz_self x)
  have h1 : Q μ φ x = ∫⁻ b, W b * φ (bb b * (y * dg t)) ∂(Measure.pi fun _ : Tri n => μ) := by
    unfold Q
    refine lintegral_congr fun b => ?_
    rw [hx, ← mul_assoc, hK _ κ hκ]
  rw [h1, rinv hlin hL _ (UT_uni_mul_dg y t hy) φ hφ]
  unfold Q
  simp only [mul_one]

theorem key (hlin : St_lin) (hL : Lc μ Kp Ts) {ν : Measure (GL (Fin n) K)} (hν : IsHaarProbabilityOn (Kp n) ν) (c : ℝ)
    (hc : (((Measure.pi fun _ : Tri n => μ).withDensity fun b =>
      ENNReal.ofReal (∏ i : Fin n, ‖b (dgT i)‖ ^ i.val)).prod ν).map (fun x => of.symm (tri x.1 * x.2.val)) =
        ENNReal.ofReal c • muM μ n n)
    (F φ : GL (Fin n) K → ℝ≥0∞) (hFm : Measurable F) (hφ : Measurable φ)
    (hF : ∀ (y : GL (Fin n) K) (t : Fin n → Kˣ) (g : GL (Fin n) K), Uni y → F (y * dg t * g) = ENNReal.ofReal (dh t ^ 2) * F g)
    (hK : ∀ x, ∀ κ ∈ Kp n, φ (x * κ) = φ x) (g : GL (Fin n) K) :
    Q μ φ 1 * ∫⁻ κ, F (κ * g) ∂ν = Q μ φ 1 * ∫⁻ κ, F κ ∂ν := by
  have hU : ∀ᵐ x ∂muM μ n n, IsUnit (of x) := ((hlin K μ Kp Ts hL).2 n n).1
  have hR : (G (muM μ n n)).map (· * g) = G (muM μ n n) := by
    rw [right _ hU g _ (((hlin K μ Kp Ts hL).2 n n).2.2.2 g)]
    have : MatrixIwasawaIntegration.dn g * ENNReal.ofReal (‖g.val.det‖⁻¹ ^ n) = 1 := dn_δ g
    rw [this, one_smul]
  have hFg : Measurable fun h : GL (Fin n) K => F (h * g) := hFm.comp (measurable_mul_const g)
  have hφg : Measurable fun h : GL (Fin n) K => φ (h * g⁻¹) := hφ.comp (measurable_mul_const g⁻¹)
  have e1 := lintegral_unfold_iwasawa hL hν c hc hU (fun h => F (h * g)) φ hFg hφ (fun y t x hy => by
    show F (y * dg t * x * g) = _ * F (x * g)
    rw [mul_assoc, hF y t _ hy])
  have e2 := lintegral_unfold_iwasawa hL hν c hc hU F (fun h => φ (h * g⁻¹)) hFm hφg hF
  have e3 : ∫⁻ h, F (h * g) * φ h ∂(G (muM μ n n)) = ∫⁻ h, F h * φ (h * g⁻¹) ∂(G (muM μ n n)) := by
    conv_rhs => rw [← hR]
    have hm : Measurable fun h : GL (Fin n) K => F h * φ (h * g⁻¹) := hFm.mul hφg
    rw [lintegral_map hm (measurable_mul_const g)]
    refine lintegral_congr fun h => ?_
    rw [mul_inv_cancel_right]
  rw [e3, e2] at e1
  have r1 : ∫⁻ κ, F κ * ∫⁻ b, W b * φ (bb b * κ * g⁻¹) ∂(Measure.pi fun _ : Tri n => μ) ∂ν = Q μ φ 1 * ∫⁻ κ, F κ ∂ν := by
    rw [← lintegral_const_mul _ hFm]
    refine lintegral_congr fun κ => ?_
    rw [← Q_const hlin hL φ hφ hK (κ * g⁻¹), mul_comm]
    unfold Q
    simp only [mul_assoc]
  have r2 : ∫⁻ κ, F (κ * g) * ∫⁻ b, W b * φ (bb b * κ) ∂(Measure.pi fun _ : Tri n => μ) ∂ν =
      Q μ φ 1 * ∫⁻ κ, F (κ * g) ∂ν := by
    rw [← lintegral_const_mul _ hFg]
    refine lintegral_congr fun κ => ?_
    rw [← Q_const hlin hL φ hφ hK κ, mul_comm]
    rfl
  rw [← r1, ← r2]
  exact e1.symm

end GeneralLinearForms.GodementJacquet.TriangularInvariantIntegral
