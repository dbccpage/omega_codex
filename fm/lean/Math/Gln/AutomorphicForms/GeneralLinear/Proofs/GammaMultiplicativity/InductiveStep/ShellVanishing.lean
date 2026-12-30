import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.InductiveStep.Truncation
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.LocalFunctionalEquation.TruncatedCharacter

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.GammaInductiveStep
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.IwahoriForms GeneralLinearForms.GammaMultiplicativity
open GeneralLinearForms.Proofs₂.SupportCuttingStep GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

open GeneralLinearForms.Proofs₂.LocalFunctionalEquationCore

theorem Io_cutD_congr (hf : TruncatedOperatorFiniteSum) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] {t : v.adicCompletion k} (ht : t ≠ 0) (e : ℤ) {Ψ : Mx n (v.adicCompletion k) → ℂ}
    (hΨ : Ψ ∈ TsF (v.adicCompletion k) n) (g : GL (Fin n) (v.adicCompletion k)) :
    ∃ S : Finset (GL (Fin n) (v.adicCompletion k)), ∀ Φ Φ' : GL (Fin n) (v.adicCompletion k) → ℂ, HasLevelAlong v (MonoidHom.id _) t Φ → HasLevelAlong v (MonoidHom.id _) t Φ' → (∀ s ∈ S, Φ' s = Φ s) →
      LocalMatrixIntegral μ (MonoidHom.id _) (restrictToDetValuation e Ψ) Φ' g = LocalMatrixIntegral μ (MonoidHom.id _) (restrictToDetValuation e Ψ) Φ g := by
  obtain ⟨m, -, hm⟩ := hf k v n μ t e ht Ψ hΨ
  refine ⟨m.support.image (g * ·), fun Φ Φ' h1 h2 h3 => ?_⟩
  rw [hm _ _ _ h1 g, hm _ _ _ h2 g]
  refine Finsupp.sum_congr fun y hy => ?_
  have := h3 (g * y) (Finset.mem_image_of_mem _ hy)
  simp only [MonoidHom.id_apply, this]

theorem rpos {ρ a R : ℝ} (h0 : 0 < ρ) (ha : 0 ≤ a) (h : ρ ≤ a * R) : 0 < R := by
  by_contra h1
  have : a * R ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha (not_lt.1 h1)
  linarith

theorem stab (hf : TruncatedOperatorFiniteSum) (hst : TruncatedZetaOperatorStability) (hball : St_ball) (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] {ρ : ℝ}
    (hχ : Chr (fun x : v.adicCompletion k => psi (ev v x)) ρ) {t : v.adicCompletion k} (ht0 : t ≠ 0) (ht1 : ‖t‖ < 1) {Φ : GL (Fin n) (v.adicCompletion k) → ℂ}
    (hΦ : HasLevelAlong v (MonoidHom.id _) t Φ) {R R' : ℝ} (hR : ρ ≤ ‖t‖ * R) (hR' : ρ ≤ ‖t‖ * R') (e : ℤ) (g : GL (Fin n) (v.adicCompletion k)) :
    LocalMatrixIntegral μ (MonoidHom.id _) (restrictToDetValuation e (TruncatedTraceCharacter₂ v n R)) Φ g = LocalMatrixIntegral μ (MonoidHom.id _) (restrictToDetValuation e (TruncatedTraceCharacter₂ v n R')) Φ g := by
  rw [ballChar_eq_indicatorChar, ballChar_eq_indicatorChar]
  obtain ⟨S1, h1⟩ := Io_cutD_congr hf μ ht0 e (hball k v n _ ρ t R hχ ht1.le (rpos hχ.pos (norm_nonneg _) hR)).1 g
  obtain ⟨S2, h2⟩ := Io_cutD_congr hf μ ht0 e (hball k v n _ ρ t R' hχ ht1.le (rpos hχ.pos (norm_nonneg _) hR')).1 g
  obtain ⟨Φ', c, l', b', a'⟩ := trunc Bs C hΦ (S1 ∪ S2)
  rw [← h1 Φ Φ' hΦ l' (fun s hs => a' s (Finset.mem_union_left _ hs)), ← h2 Φ Φ' hΦ l' (fun s hs => a' s (Finset.mem_union_right _ hs))]
  exact hst k v n μ _ _ Φ' _ ρ t c R R' hχ ht0 ht1 l' b' hR hR' e g

theorem cj (hf : TruncatedOperatorFiniteSum) (hst : TruncatedZetaOperatorStability) (hcj : St_conj) (hball : St_ball) (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] {ρ : ℝ}
    (hχ : Chr (fun x : v.adicCompletion k => psi (ev v x)) ρ) {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ) {t : v.adicCompletion k} (ht0 : t ≠ 0) (ht1 : ‖t‖ < 1)
    {Φ : GL (Fin n) (v.adicCompletion k) → ℂ} (hΦ : HasLevelAlong v (MonoidHom.id _) t Φ) (h : GL (Fin n) (v.adicCompletion k)) :
    ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ (e : ℤ) g, LocalMatrixIntegral μ (MonoidHom.id _) (restrictToDetValuation e (TruncatedTraceCharacter₂ v n R)) (fun y => Φ (y * h)) g = LocalMatrixIntegral μ (MonoidHom.id _) (restrictToDetValuation e (TruncatedTraceCharacter₂ v n R)) Φ (g * h) := by
  obtain ⟨t', t0, t1, tt, hc⟩ := conj_kl' Bs hϖ h ht0
  have tr : ∀ Φ₁ : GL (Fin n) (v.adicCompletion k) → ℂ, HasLevelAlong v (MonoidHom.id _) t Φ₁ → HasLevelAlong v (MonoidHom.id _) t' (fun y => Φ₁ (y * h)) := by
    intro Φ₁ h1 κ hκ g
    have := h1 _ (hc κ hκ) (g * h)
    simp only [MonoidHom.id_apply] at this ⊢
    rw [← this]; congr 1; group
  have n0 : 0 < ‖t'‖ := norm_pos_iff.2 t0
  refine ⟨ρ / ‖t'‖, fun R hR e g => ?_⟩
  have r1 : ρ ≤ ‖t'‖ * R := by rw [mul_comm]; exact (div_le_iff₀ n0).1 hR
  have R0 := rpos hχ.pos (norm_nonneg _) r1
  have r2 : ρ ≤ ‖t‖ * R := r1.trans (mul_le_mul_of_nonneg_right tt R0.le)
  have hT := (hball k v n _ ρ t R hχ ht1.le R0).1
  rw [ballChar_eq_indicatorChar]
  obtain ⟨S1, h1⟩ := Io_cutD_congr hf μ t0 e hT g
  obtain ⟨S2, h2⟩ := Io_cutD_congr hf μ ht0 e hT (g * h)
  obtain ⟨Φ', c, l', b', a'⟩ := trunc Bs C hΦ (S1.image (· * h) ∪ S2)
  rw [← h1 _ _ (tr Φ hΦ) (tr Φ' l') (fun s hs => a' _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hs))), ← h2 Φ Φ' hΦ l' (fun s hs => a' s (Finset.mem_union_right _ hs))]
  obtain ⟨R', q1, q2⟩ := ((hcj k v n μ _ (MonoidHom.id _) Φ' _ ρ t c h hχ ht0 l' b').and (eventually_ge_atTop R)).exists
  have r1' : ρ ≤ ‖t'‖ * R' := r1.trans (mul_le_mul_of_nonneg_left q2 n0.le)
  have r2' : ρ ≤ ‖t‖ * R' := r2.trans (mul_le_mul_of_nonneg_left q2 (norm_nonneg _))
  rw [hst k v n μ _ _ (fun y => Φ' (y * h)) _ ρ t' c R R' hχ t0 t1 (tr Φ' l') (fun y => b' _) r1 r1' e g,
    hst k v n μ _ _ Φ' _ ρ t c R R' hχ ht0 ht1 l' b' r2 r2' e (g * h)]
  exact q1 e g

theorem shellIntegral_eq_zero_of_lt (hser : St_ser) (hball : St_ball) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] {ρ : ℝ}
    (hχ : Chr (fun x : v.adicCompletion k => psi (ev v x)) ρ) {R : ℝ} (hR : 0 < R) (n : ℕ) :
    ∃ e₀ : ℤ, ∀ e < e₀, ∀ (Φ : GL (Fin n) (v.adicCompletion k) → ℂ) g, LocalMatrixIntegral μ (MonoidHom.id _) (restrictToDetValuation e (TruncatedTraceCharacter₂ v n R)) Φ g = 0 := by
  have hT := (hball k v n _ ρ 1 R hχ (by simp) hR).1
  obtain ⟨e₀, h⟩ := (hser k v n μ _ (MonoidHom.id _) (fun _ => 0) 1 0 one_ne_zero (fun _ _ _ => rfl) (fun _ => by simp) _ hT).1
  refine ⟨e₀, fun e he Φ g => ?_⟩
  rw [ballChar_eq_indicatorChar, h e he]
  simp [LocalMatrixIntegral]

end GeneralLinearForms.Proofs₂.GammaInductiveStep
