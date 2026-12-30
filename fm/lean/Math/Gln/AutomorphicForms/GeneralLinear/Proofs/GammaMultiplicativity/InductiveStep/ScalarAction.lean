import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.InductiveStep.RowSeriesIdentity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.GammaInductiveStep
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.IwahoriForms GeneralLinearForms.GammaMultiplicativity
open GeneralLinearForms.Proofs₂.SupportCuttingStep GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

theorem lv (hb : St_bas) {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ) {i l : ℕ} (h : i + (l + 1) = n) (h' : i + 1 + l = n) {F : GL (Fin n) (v.adicCompletion k) → ℂ}
    {t₀ : v.adicCompletion k} (t00 : t₀ ≠ 0) (hF : HasLevelAlong v (MonoidHom.id _) t₀ F) (g : GL (Fin n) (v.adicCompletion k)) :
    ∃ t : v.adicCompletion k, t ≠ 0 ∧ ‖t‖ < 1 ∧ HasLevelAlong v (MonoidHom.id _) t (NormalizedBlockRestriction v h F g) ∧ HasLevelAlong v (MonoidHom.id _) t (NormalizedBlockRestriction v h' F g) := by
  obtain ⟨a, a0, a1, ha⟩ := exists_level_restriction hb hϖ h t00 hF g
  obtain ⟨b, b0, b1, hb'⟩ := exists_level_restriction hb hϖ h' t00 hF g
  refine ⟨a * b, mul_ne_zero a0 b0, ?_, localLevel_mono₂ ha ?_, localLevel_mono₂ hb' ?_⟩
  · rw [norm_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) a1 b1.le
  · rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) b1.le
  · rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) a1.le

theorem laurentSeries_mul_smul_comm (x y : LaurentSeries ℂ) (a : ℂ) : x * (a • y) = a • (x * y) := by
  rw [← HahnSeries.C_mul_eq_smul, ← HahnSeries.C_mul_eq_smul]; ring

theorem residueCard_rpow_ne_zero (v : Pl k) (x : ℝ) : ((q v ^ x : ℝ) : ℂ) ≠ 0 :=
  ofReal_ne_zero.2 (Real.rpow_pos_of_pos (zero_lt_one.trans (GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_loc.q_gt v)) _).ne'

theorem shellIntegral_scalar_action (hb : St_bas) (hcm : St_cmp) (hm : St_mat) (hf : TruncatedOperatorFiniteSum) (hst : TruncatedZetaOperatorStability) (hcj : St_conj) (hball : St_ball) (hser : St_ser) (hrow : St_row)
    (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] {ρ : ℝ} (hχ : Chr (fun x : v.adicCompletion k => psi (ev v x)) ρ) {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ)
    {i l : ℕ} (h : i + (l + 1) = n) (h' : i + 1 + l = n) {F : GL (Fin n) (v.adicCompletion k) → ℂ}
    {α : List ℂ} {z : ℂ} (hz : α.getD i 1 = z) (z0 : z ≠ 0)
    (ty : ∀ y g, Uni y → F (y * g) = psi (ev v (sup (i + 1) y)) * F g)
    (tor : ∀ (t : Fin n → (v.adicCompletion k)ˣ) g, (∀ j, i + 1 ≤ j.val → t j = 1) → F (dg t * g) = (∏ j : Fin n, chU v α j (t j) * ((‖(t j).val‖ ^ (((n : ℝ) - 1) / 2 - j.val) : ℝ) : ℂ)) * F g)
    {t₀ : v.adicCompletion k} (t00 : t₀ ≠ 0) (hF : HasLevelAlong v (MonoidHom.id _) t₀ F) (c : ℤ → ℂ)
    (ser : ∀ g, ∀ᶠ R : ℝ in atTop, ∀ (e : ℤ) x, LocalMatrixIntegral μ (MonoidHom.id _) (restrictToDetValuation e (TruncatedTraceCharacter₂ v (l + 1) R)) (NormalizedBlockRestriction v h F g) x = c e * NormalizedBlockRestriction v h F g x)
    {g₀ : GL (Fin n) (v.adicCompletion k)} (hg₀ : F g₀ ≠ 0) {s : v.adicCompletion k} (s0 : s ≠ 0) (s1 : ‖s‖ < 1) (ls1 : HasLevelAlong v (MonoidHom.id _) s (NormalizedBlockRestriction v h F g₀))
    (ls2 : HasLevelAlong v (MonoidHom.id _) s (NormalizedBlockRestriction v h' F g₀)) {R₀ : ℝ} (hR₀ : ρ ≤ ‖s‖ * R₀) (g : GL (Fin n) (v.adicCompletion k)) :
    ∀ᶠ R : ℝ in atTop, ∀ e : ℤ, RowShellIntegral μ h' F R g e = RowShellIntegral μ h' F R₀ g₀ e / F g₀ * F g := by
  have p0 : psi (ev v (0 : v.adicCompletion k)) = 1 := hχ.one 0 (by rw [norm_zero]; exact hχ.pos.le)
  obtain ⟨u, u0, u1, lu1, -⟩ := lv hb hϖ h h' t00 hF g
  have n1 : ‖s * u‖ ≤ ‖s‖ := by rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) u1.le
  have n2 : ‖s * u‖ ≤ ‖u‖ := by rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) s1.le
  have n3 : ‖s * u‖ < 1 := n1.trans_lt s1
  have n4 : 0 < ‖s * u‖ := norm_pos_iff.2 (mul_ne_zero s0 u0)
  filter_upwards [rowShellIntegral_series_identity hrow hm μ h h' hz z0 p0 ty tor c (mul_ne_zero s0 u0) n3, ser g, ser g₀, eventually_ge_atTop (ρ / ‖s * u‖)] with R ⟨C, a, C0, hR⟩ q1 q2 hge
  intro e
  have r1 : ρ ≤ ‖s * u‖ * R := by rw [mul_comm]; exact (div_le_iff₀ n4).1 hge
  have R0 := rpos hχ.pos (norm_nonneg _) r1
  have r2 : ρ ≤ ‖s‖ * R := r1.trans (mul_le_mul_of_nonneg_right n1 R0.le)
  have E1 := hR g (localLevel_mono₂ lu1 n2) (fun e => q1 e 1)
  have E2 := hR g₀ (localLevel_mono₂ ls1 n1) (fun e => q2 e 1)
  have S0 : HahnSeries.single a C * invGammaLaurentSeries (q v) z ≠ 0 := mul_ne_zero (HahnSeries.single_ne_zero C0) (invGammaLaurentSeries_ne_zero _ _)
  have E3 : HahnSeries.single a C * invGammaLaurentSeries (q v) z * (F g₀ • ls fun e => ((q v ^ ((e : ℝ) * (l + 1) / 2) : ℝ) : ℂ) * RowShellIntegral μ h' F R g e) =
      HahnSeries.single a C * invGammaLaurentSeries (q v) z * (F g • ls fun e => ((q v ^ ((e : ℝ) * (l + 1) / 2) : ℝ) : ℂ) * RowShellIntegral μ h' F R g₀ e) := by
    rw [laurentSeries_mul_smul_comm, laurentSeries_mul_smul_comm, ← E1, ← E2, smul_comm]
  have E4 := congrArg (fun x : LaurentSeries ℂ => x.coeff e) (mul_left_cancel₀ S0 E3)
  obtain ⟨e₀, he₀⟩ := shellIntegral_eq_zero_of_lt hser hball μ hχ R0 l
  simp only [HahnSeries.coeff_smul, smul_eq_mul] at E4
  rw [laurentSeries_coeff_of_vanishing (e₀ := e₀) (fun e he => by rw [RowShellIntegral, he₀ e he, mul_zero]), laurentSeries_coeff_of_vanishing (e₀ := e₀) (fun e he => by rw [RowShellIntegral, he₀ e he, mul_zero])] at E4
  have E5 : RowShellIntegral μ h' F R g₀ e = RowShellIntegral μ h' F R₀ g₀ e := stab hf hst hball (hb k) (hcm k l) μ hχ s0 s1 ls2 r2 hR₀ e 1
  rw [E5] at E4
  have w0 := residueCard_rpow_ne_zero v ((e : ℝ) * (l + 1) / 2)
  field_simp
  apply mul_left_cancel₀ w0
  linear_combination E4

end GeneralLinearForms.Proofs₂.GammaInductiveStep
