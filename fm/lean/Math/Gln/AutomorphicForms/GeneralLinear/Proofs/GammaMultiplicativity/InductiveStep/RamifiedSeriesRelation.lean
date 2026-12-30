import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.InductiveStep.SeriesRelation
import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.RamifiedExponentRemoval

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.InductiveStepRamified
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.IwahoriForms GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LabelledPrincipalSeries
open GeneralLinearForms.Proofs₂.SupportCuttingStep GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS GeneralLinearForms.Proofs₂.GammaInductiveStep

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

def RowSeriesRelation (μ : Measure (v.adicCompletion k)) {i l : ℕ} (h : i + (l + 1) = n) (h' : i + 1 + l = n) (G : GL (Fin n) (v.adicCompletion k) → ℂ) (c : ℤ → ℂ) (Fac : LaurentSeries ℂ) : Prop :=
  ∀ t : v.adicCompletion k, t ≠ 0 → ‖t‖ < 1 →
    ∀ᶠ R : ℝ in atTop, ∃ (C : ℂ) (a : ℤ), C ≠ 0 ∧ ∀ g, HasLevelAlong v (MonoidHom.id _) t (NormalizedBlockRestriction v h G g) → (∀ e : ℤ, LocalMatrixIntegral μ (MonoidHom.id _) (restrictToDetValuation e (TruncatedTraceCharacter₂ v (l + 1) R)) (NormalizedBlockRestriction v h G g) 1 = c e * NormalizedBlockRestriction v h G g 1) →
      G g • ls (fun e => ((q v ^ ((e : ℝ) * ((l + 1 : ℕ) + 1) / 2) : ℝ) : ℂ) * c e) =
        HahnSeries.single a C * Fac * ls fun e => ((q v ^ ((e : ℝ) * (l + 1) / 2) : ℝ) : ℂ) * RowShellIntegral μ h' G R g e

theorem eventually_shellIntegral_eq_scalar_mul (hb : St_bas) (hcm : St_cmp) (hf : TruncatedOperatorFiniteSum) (hst : TruncatedZetaOperatorStability) (hball : St_ball) (hser : St_ser)
    (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] {ρ : ℝ} (hχ : Chr (fun x : v.adicCompletion k => psi (ev v x)) ρ) {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ)
    {i l : ℕ} (h : i + (l + 1) = n) (h' : i + 1 + l = n) {F : GL (Fin n) (v.adicCompletion k) → ℂ} {Fac : LaurentSeries ℂ} (hFac : Fac ≠ 0)
    {t₀ : v.adicCompletion k} (t00 : t₀ ≠ 0) (hF : HasLevelAlong v (MonoidHom.id _) t₀ F) (c : ℤ → ℂ) (hrow : RowSeriesRelation μ h h' F c Fac)
    (ser : ∀ g, ∀ᶠ R : ℝ in atTop, ∀ (e : ℤ) x, LocalMatrixIntegral μ (MonoidHom.id _) (restrictToDetValuation e (TruncatedTraceCharacter₂ v (l + 1) R)) (NormalizedBlockRestriction v h F g) x = c e * NormalizedBlockRestriction v h F g x)
    {g₀ : GL (Fin n) (v.adicCompletion k)} (hg₀ : F g₀ ≠ 0) {s : v.adicCompletion k} (s0 : s ≠ 0) (s1 : ‖s‖ < 1) (ls1 : HasLevelAlong v (MonoidHom.id _) s (NormalizedBlockRestriction v h F g₀))
    (ls2 : HasLevelAlong v (MonoidHom.id _) s (NormalizedBlockRestriction v h' F g₀)) {R₀ : ℝ} (hR₀ : ρ ≤ ‖s‖ * R₀) (g : GL (Fin n) (v.adicCompletion k)) :
    ∀ᶠ R : ℝ in atTop, ∀ e : ℤ, RowShellIntegral μ h' F R g e = RowShellIntegral μ h' F R₀ g₀ e / F g₀ * F g := by
  obtain ⟨u, u0, u1, lu1, -⟩ := lv hb hϖ h h' t00 hF g
  have n1 : ‖s * u‖ ≤ ‖s‖ := by rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) u1.le
  have n2 : ‖s * u‖ ≤ ‖u‖ := by rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) s1.le
  have n3 : ‖s * u‖ < 1 := n1.trans_lt s1
  have n4 : 0 < ‖s * u‖ := norm_pos_iff.2 (mul_ne_zero s0 u0)
  filter_upwards [hrow _ (mul_ne_zero s0 u0) n3, ser g, ser g₀, eventually_ge_atTop (ρ / ‖s * u‖)] with R ⟨C, a, C0, hR⟩ q1 q2 hge
  intro e
  have r1 : ρ ≤ ‖s * u‖ * R := by rw [mul_comm]; exact (div_le_iff₀ n4).1 hge
  have R0 := rpos hχ.pos (norm_nonneg _) r1
  have r2 : ρ ≤ ‖s‖ * R := r1.trans (mul_le_mul_of_nonneg_right n1 R0.le)
  have E1 := hR g (localLevel_mono₂ lu1 n2) (fun e => q1 e 1)
  have E2 := hR g₀ (localLevel_mono₂ ls1 n1) (fun e => q2 e 1)
  have S0 : HahnSeries.single a C * Fac ≠ 0 := mul_ne_zero (HahnSeries.single_ne_zero C0) hFac
  have E3 : HahnSeries.single a C * Fac * (F g₀ • ls fun e => ((q v ^ ((e : ℝ) * (l + 1) / 2) : ℝ) : ℂ) * RowShellIntegral μ h' F R g e) =
      HahnSeries.single a C * Fac * (F g • ls fun e => ((q v ^ ((e : ℝ) * (l + 1) / 2) : ℝ) : ℂ) * RowShellIntegral μ h' F R g₀ e) := by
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

theorem core (hb : St_bas) (hcm : St_cmp) (hf : TruncatedOperatorFiniteSum) (hst : TruncatedZetaOperatorStability) (hcj : St_conj) (hball : St_ball) (hser : St_ser)
    (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] {ρ : ℝ} (hχ : Chr (fun x : v.adicCompletion k => psi (ev v x)) ρ) {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ)
    {i l : ℕ} (h : i + (l + 1) = n) (h' : i + 1 + l = n) {F : GL (Fin n) (v.adicCompletion k) → ℂ} {Fac : LaurentSeries ℂ} (hFac : Fac ≠ 0)
    {t₀ : v.adicCompletion k} (t00 : t₀ ≠ 0) (hF : HasLevelAlong v (MonoidHom.id _) t₀ F) (c : ℤ → ℂ) (hrow : RowSeriesRelation μ h h' F c Fac)
    (ser : ∀ g, ∀ᶠ R : ℝ in atTop, ∀ (e : ℤ) x, LocalMatrixIntegral μ (MonoidHom.id _) (restrictToDetValuation e (TruncatedTraceCharacter₂ v (l + 1) R)) (NormalizedBlockRestriction v h F g) x = c e * NormalizedBlockRestriction v h F g x) (ne : ∃ g, F g ≠ 0) :
    ∃ c' : ℤ → ℂ, (∃ e₀ : ℤ, ∀ e < e₀, c' e = 0) ∧
      (∃ (C : ℂ) (a : ℤ), C ≠ 0 ∧ ls (fun e => ((q v ^ ((e : ℝ) * ((l + 1 : ℕ) + 1) / 2) : ℝ) : ℂ) * c e) =
        HahnSeries.single a C * Fac * ls fun e => ((q v ^ ((e : ℝ) * (l + 1) / 2) : ℝ) : ℂ) * c' e) ∧
      ∀ g, ∀ᶠ R : ℝ in atTop, ∀ (e : ℤ) x, LocalMatrixIntegral μ (MonoidHom.id _) (restrictToDetValuation e (TruncatedTraceCharacter₂ v l R)) (NormalizedBlockRestriction v h' F g) x = c' e * NormalizedBlockRestriction v h' F g x := by
  obtain ⟨g₀, hg₀⟩ := ne
  obtain ⟨s, s0, s1, ls1, ls2⟩ := lv hb hϖ h h' t00 hF g₀
  have n4 : 0 < ‖s‖ := norm_pos_iff.2 s0
  obtain ⟨R₀, ⟨C, a, C0, hR⟩, q2, hge⟩ := ((hrow s s0 s1).and ((ser g₀).and (eventually_ge_atTop (ρ / ‖s‖)))).exists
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
    obtain ⟨R', k1, k2, k3⟩ := ((eventually_shellIntegral_eq_scalar_mul hb hcm hf hst hball hser μ hχ hϖ h h' hFac t00 hF c hrow ser hg₀ s0 s1 ls1 ls2 hR₀ (lo h' x * g)).and ((eventually_ge_atTop R₁).and (eventually_ge_atTop R))).exists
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

end GeneralLinearForms.Proofs₂.InductiveStepRamified
