import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.InductiveStep.ScalarAction

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.GammaInductiveStep
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.IwahoriForms GeneralLinearForms.GammaMultiplicativity
open GeneralLinearForms.Proofs₂.SupportCuttingStep GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

theorem core (hb : St_bas) (hcm : St_cmp) (hm : St_mat) (hf : TruncatedOperatorFiniteSum) (hst : TruncatedZetaOperatorStability) (hcj : St_conj) (hball : St_ball) (hser : St_ser) (hrow : St_row)
    (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] {ρ : ℝ} (hχ : Chr (fun x : v.adicCompletion k => psi (ev v x)) ρ) {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ)
    {i l : ℕ} (h : i + (l + 1) = n) (h' : i + 1 + l = n) {F : GL (Fin n) (v.adicCompletion k) → ℂ}
    {α : List ℂ} {z : ℂ} (hz : α.getD i 1 = z) (z0 : z ≠ 0)
    (ty : ∀ y g, Uni y → F (y * g) = psi (ev v (sup (i + 1) y)) * F g)
    (tor : ∀ (t : Fin n → (v.adicCompletion k)ˣ) g, (∀ j, i + 1 ≤ j.val → t j = 1) → F (dg t * g) = (∏ j : Fin n, chU v α j (t j) * ((‖(t j).val‖ ^ (((n : ℝ) - 1) / 2 - j.val) : ℝ) : ℂ)) * F g)
    {t₀ : v.adicCompletion k} (t00 : t₀ ≠ 0) (hF : HasLevelAlong v (MonoidHom.id _) t₀ F) (c : ℤ → ℂ)
    (ser : ∀ g, ∀ᶠ R : ℝ in atTop, ∀ (e : ℤ) x, LocalMatrixIntegral μ (MonoidHom.id _) (restrictToDetValuation e (TruncatedTraceCharacter₂ v (l + 1) R)) (NormalizedBlockRestriction v h F g) x = c e * NormalizedBlockRestriction v h F g x) (ne : ∃ g, F g ≠ 0) :
    ∃ c' : ℤ → ℂ, (∃ e₀ : ℤ, ∀ e < e₀, c' e = 0) ∧
      (∃ (C : ℂ) (a : ℤ), C ≠ 0 ∧ ls (fun e => ((q v ^ ((e : ℝ) * ((l + 1 : ℕ) + 1) / 2) : ℝ) : ℂ) * c e) =
        HahnSeries.single a C * invGammaLaurentSeries (q v) z * ls fun e => ((q v ^ ((e : ℝ) * (l + 1) / 2) : ℝ) : ℂ) * c' e) ∧
      ∀ g, ∀ᶠ R : ℝ in atTop, ∀ (e : ℤ) x, LocalMatrixIntegral μ (MonoidHom.id _) (restrictToDetValuation e (TruncatedTraceCharacter₂ v l R)) (NormalizedBlockRestriction v h' F g) x = c' e * NormalizedBlockRestriction v h' F g x := by
  have p0 : psi (ev v (0 : v.adicCompletion k)) = 1 := hχ.one 0 (by rw [norm_zero]; exact hχ.pos.le)
  obtain ⟨g₀, hg₀⟩ := ne
  obtain ⟨s, s0, s1, ls1, ls2⟩ := lv hb hϖ h h' t00 hF g₀
  have n4 : 0 < ‖s‖ := norm_pos_iff.2 s0
  obtain ⟨R₀, ⟨C, a, C0, hR⟩, q2, hge⟩ := ((rowShellIntegral_series_identity hrow hm μ h h' hz z0 p0 ty tor c s0 s1).and ((ser g₀).and (eventually_ge_atTop (ρ / ‖s‖)))).exists
  have hR₀ : ρ ≤ ‖s‖ * R₀ := by rw [mul_comm]; exact (div_le_iff₀ n4).1 hge
  have R0 := rpos hχ.pos (norm_nonneg _) hR₀
  refine ⟨fun e => RowShellIntegral μ h' F R₀ g₀ e / F g₀, ?_, ⟨C, a, C0, ?_⟩, fun g => ?_⟩
  · obtain ⟨e₀, he₀⟩ := shellIntegral_eq_zero_of_lt hser hball μ hχ R0 l
    exact ⟨e₀, fun e he => by
      show RowShellIntegral μ h' F R₀ g₀ e / F g₀ = 0
      rw [show RowShellIntegral μ h' F R₀ g₀ e = 0 from he₀ e he _ _, zero_div]⟩
  · have E := hR g₀ ls1 (fun e => q2 e 1)
    have e1 : (fun e : ℤ => ((q v ^ ((e : ℝ) * (l + 1) / 2) : ℝ) : ℂ) * (RowShellIntegral μ h' F R₀ g₀ e / F g₀)) = fun e : ℤ => ((q v ^ ((e : ℝ) * (l + 1) / 2) : ℝ) : ℂ) * ((F g₀)⁻¹ * RowShellIntegral μ h' F R₀ g₀ e) := by
      funext e; congr 1; exact div_eq_inv_mul _ _
    rw [e1, ls_mul_const_mul, laurentSeries_mul_smul_comm, ← E, inv_smul_smul₀ hg₀]
  · obtain ⟨u, u0, u1, -, lu2⟩ := lv hb hϖ h h' t00 hF g
    have n5 : 0 < ‖u‖ := norm_pos_iff.2 u0
    filter_upwards [eventually_ge_atTop (ρ / ‖u‖)] with R hge' e x
    have r1 : ρ ≤ ‖u‖ * R := by rw [mul_comm]; exact (div_le_iff₀ n5).1 hge'
    obtain ⟨R₁, hR₁⟩ := cj hf hst hcj hball (hb k) (hcm k l) μ hχ hϖ u0 u1 lu2 x
    obtain ⟨R', k1, k2, k3⟩ := ((shellIntegral_scalar_action hb hcm hm hf hst hcj hball hser hrow μ hχ hϖ h h' hz z0 ty tor t00 hF c ser hg₀ s0 s1 ls1 ls2 hR₀ (lo h' x * g)).and ((eventually_ge_atTop R₁).and (eventually_ge_atTop R))).exists
    have r2 : ρ ≤ ‖u‖ * R' := r1.trans (mul_le_mul_of_nonneg_left k3 n5.le)
    rw [stab hf hst hball (hb k) (hcm k l) μ hχ u0 u1 lu2 r1 r2 e x]
    have t1 := hR₁ R' k2 e 1
    rw [one_mul] at t1
    rw [← t1]
    have e1 : (fun y => NormalizedBlockRestriction v h' F g (y * x)) = fun y => ((nd x ^ (((i + 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) * NormalizedBlockRestriction v h' F (lo h' x * g) y := funext fun y => La_mul_eq_nd_rpow_mul_La h' F g x y
    have e2 := La_mul_eq_nd_rpow_mul_La h' F g x 1
    rw [one_mul, La_apply_one] at e2
    have k1' := k1 e
    rw [RowShellIntegral] at k1'
    rw [e1, localIntegral_const_mul, k1', e2]
    ring

end GeneralLinearForms.Proofs₂.GammaInductiveStep
