import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.BorelZetaIntegral.FactorBound

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.BorelZetaIntegralFormula
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

section
variable {K : Type} [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K] {n : ℕ}
  {μ : Measure K} {Kp : ∀ n, Subgroup (GL (Fin n) K)} {Ts : ∀ n, Set (Mx n K → ℂ)}

theorem ent_le (b : Tri n → K) (p : Tri n) (x : Mx n K) (hx : x = tri b) : ‖b p‖ ≤ ‖x‖ := by
  have h : b p = x p.1.1 p.1.2 := by rw [hx]; simp [tri, p.2]
  rw [h]; exact (norm_le_pi_norm _ _).trans (norm_le_pi_norm _ _)

theorem integrable_borelZetaIntegrand (hL : Lc μ Kp Ts) {χ : ℕ → Kˣ → ℂ} (hχ : IsModerateCharacterFamily χ) (c : ℕ) (hc : ∀ i t, ‖χ i t‖ ≤ max ‖t.val‖ ‖t.val‖⁻¹ ^ c)
    (s : ℂ) (hs : 1 + c ≤ s.re) (Ψ : Mx n K → ℂ) (hΨ : Continuous Ψ) (hd : ∀ N : ℕ, ∃ C, ∀ x, ‖Ψ x‖ * (1 + ‖x‖) ^ N ≤ C) :
    Integrable (borelZetaIntegrand χ Ψ s) (Measure.pi fun _ : Tri n => μ) := by
  haveI := hL.haar
  obtain ⟨N₀, hN₀⟩ := hL.int
  set A := ⌈s.re - 1 + c⌉₊
  have hA : s.re - 1 + c ≤ A := Nat.le_ceil _
  set M := Fintype.card (Tri n)
  obtain ⟨C, hC⟩ := hd (n * A + N₀ * M)
  refine Integrable.mono' ((Integrable.fintype_prod (f := fun _ (t : K) => ((1 + ‖t‖) ^ N₀)⁻¹) fun _ => hN₀).const_mul C)
    (measurable_borelZetaIntegrand hχ Ψ hΨ s).aestronglyMeasurable (ae_of_all _ fun b => ?_)
  set x : Mx n K := tri b with hxdef
  have hx0 : 0 < 1 + ‖x‖ := by positivity
  have h1 : ‖borelZetaIntegrand χ Ψ s b‖ ≤ ‖Ψ x‖ * (1 + ‖x‖) ^ (n * A) := by
    unfold borelZetaIntegrand
    rw [norm_mul, norm_prod]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    calc _ ≤ ∏ _i : Fin n, (1 + ‖x‖) ^ A := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ =>
          (fac_bd (χ i) c (hc i) s hs A hA _).trans (pow_le_pow_left₀ (by positivity) (by linarith [ent_le b (dgT i) x hxdef]) A)
      _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]
  have h2 : ∏ p : Tri n, (1 + ‖b p‖) ^ N₀ ≤ (1 + ‖x‖) ^ (N₀ * M) := by
    calc _ ≤ ∏ _p : Tri n, (1 + ‖x‖) ^ N₀ := Finset.prod_le_prod₀ (fun _ _ => by positivity) fun p _ =>
          pow_le_pow_left₀ (by positivity) (by linarith [ent_le b p x hxdef]) N₀
      _ = _ := by rw [Finset.prod_const, Finset.card_univ, ← pow_mul]
  have hP : 0 < ∏ p : Tri n, (1 + ‖b p‖) ^ N₀ := Finset.prod_pos fun _ _ => by positivity
  have h3 : ‖Ψ x‖ * (1 + ‖x‖) ^ (n * A) ≤ C / (1 + ‖x‖) ^ (N₀ * M) := by
    rw [le_div_iff₀ (by positivity), mul_assoc, ← pow_add]; exact hC x
  have hC0 : 0 ≤ C := le_trans (by positivity) (hC x)
  calc _ ≤ _ := h1
    _ ≤ _ := h3
    _ ≤ C / ∏ p : Tri n, (1 + ‖b p‖) ^ N₀ := div_le_div_of_nonneg_left hC0 hP h2
    _ = _ := by rw [div_eq_mul_inv, ← Finset.prod_inv_distrib]
end

end GeneralLinearForms.GodementJacquet.BorelZetaIntegralFormula
