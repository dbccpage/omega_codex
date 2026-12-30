import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.GammaFactor.LinearityWithLevel

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalGammaSpanEigenrelation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.Proofs₂.LocalZetaSesquilinearForm GeneralLinearForms.Proofs₂.LocalFunctionalEquationCore GeneralLinearForms.Proofs₂.PoleOrderIdentity GeneralLinearForms.Proofs₂.LocalZetaLinearCombination

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem ioZ {v : Pl k} {H : Type} [Group H] (μ : Measure (v.adicCompletion k)) (j : GL (Fin n) (v.adicCompletion k) →* H) (Ψ : Mx n (v.adicCompletion k) → ℂ) : LocalMatrixIntegral μ j Ψ (0 : H → ℂ) = 0 := by
  funext g; simp [LocalMatrixIntegral, ex0]

theorem onJ (hcmp : AdelicAnalysis.St_cmp) (v : Pl k) (y : G k n) (hy : IsTrivialOffPlaces {v} y) : y = finitePlaceEmbedding v (gv v y) := by
  obtain ⟨j1, j2, j3⟩ := (hcmp k n).jF v (gv v y)
  refine (hcmp k n).ext _ _ (by rw [hy.1, j1]) fun w => ?_
  by_cases hw : w = v
  · subst hw; rw [j2]
  · rw [j3 w hw, hy.2 w (by simpa using hw)]

theorem exists_level_of_class (hlevj : LevelIffLocalLevel) {v : Pl k} {f : Form k} {φ : G k f.n → ℂ} (h : InCuspidalClass f φ) : ∃ t : v.adicCompletion k, t ≠ 0 ∧ HasLevelAlong v (finitePlaceEmbedding v) t φ := by
  obtain ⟨-, -, M₁, -, hLev₁⟩ := h
  exact ⟨pv v M₁.val, (M₁.isUnit.map (pv v)).ne_zero, (hlevj k v f.n M₁ φ).1 fun y g hy => hLev₁ y g ⟨hy.1, fun w hw => absurd (Set.mem_univ w) hw, hy.2.2⟩⟩

theorem eigenrelation_of_mem_span (hchr : St_chr) (hball : St_ball) (hconj : St_conj) (hfsum : TruncatedOperatorFiniteSum) (hlevj : LevelIffLocalLevel) (hcmp : AdelicAnalysis.St_cmp) (hclsp : ClassClosedUnderSpan) [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure]
    (f : Form k) (ψ : G k f.n → ℂ) (c : ℤ → ℂ) (hClψ : InCuspidalClass f ψ) (hev : ∀ᶠ R : ℝ in atTop, ∀ (e : ℤ) g, LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e (TruncatedTraceCharacter₂ v f.n R)) ψ g = c e * ψ g) :
    ∀ F ∈ spn {v} ψ, (∃ t : v.adicCompletion k, t ≠ 0 ∧ HasLevelAlong v (finitePlaceEmbedding v) t F) ∧ (∃ C : ℝ, ∀ g, ‖F g‖ ≤ C) ∧ ∀ᶠ R : ℝ in atTop, ∀ (e : ℤ) g, LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e (TruncatedTraceCharacter₂ v f.n R)) F g = c e * F g := by
  obtain ⟨ρ, hρ⟩ := hchr k v
  obtain ⟨hcf, -, -⟩ := id hClψ
  obtain ⟨Cb, hCb⟩ := hcf.bdd
  obtain ⟨tψ, htψ, hLjψ⟩ := exists_level_of_class (v := v) hlevj hClψ
  have hTs : ∀ R : ℝ, 0 < R → TruncatedTraceCharacter₂ v f.n R ∈ TsF (v.adicCompletion k) f.n := fun R hR => by
    rw [ballChar_eq_indicatorChar]; exact (hball k v f.n _ ρ 1 R hρ (by simp) hR).1
  intro F hF
  refine Submodule.span_induction (p := fun F _ => (∃ t : v.adicCompletion k, t ≠ 0 ∧ HasLevelAlong v (finitePlaceEmbedding v) t F) ∧ (∃ C : ℝ, ∀ g, ‖F g‖ ≤ C) ∧ ∀ᶠ R : ℝ in atTop, ∀ (e : ℤ) g, LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e (TruncatedTraceCharacter₂ v f.n R)) F g = c e * F g) ?_ ?_ ?_ ?_ hF
  · rintro _ ⟨y, hy, rfl⟩
    have hne : (fun g => ψ (g * y)) ≠ 0 := by
      intro h0
      apply hcf.ne
      funext g
      have := congrFun h0 (g * y⁻¹)
      simpa using this
    have hClF := hclsp k f ψ _ {v} hClψ (Submodule.subset_span ⟨y, hy, rfl⟩) hne
    refine ⟨exists_level_of_class hlevj hClF, ⟨Cb, fun g => hCb _⟩, ?_⟩
    rw [onJ hcmp v y hy]
    filter_upwards [hev, hconj k v f.n μ (G k f.n) (finitePlaceEmbedding v) ψ _ ρ tψ Cb (gv v y) hρ htψ hLjψ hCb] with R h1 h2 e g
    rw [ballChar_eq_indicatorChar, h2 e g, ← ballChar_eq_indicatorChar, h1]
  · exact ⟨⟨1, one_ne_zero, fun κ _ g => rfl⟩, ⟨0, fun g => by simp⟩, Filter.Eventually.of_forall fun R e g => by rw [ioZ]; simp⟩
  · rintro F F' - - ⟨⟨t, ht, hL⟩, ⟨C, hC⟩, h⟩ ⟨⟨t', ht', hL'⟩, ⟨C', hC'⟩, h'⟩
    have key : ∀ R : ℝ, 0 < R → ∀ e, LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e (TruncatedTraceCharacter₂ v f.n R)) (F + F') = LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e (TruncatedTraceCharacter₂ v f.n R)) F + LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e (TruncatedTraceCharacter₂ v f.n R)) F' := by
      intro R hR e
      have := integralOperator_linear_of_level hfsum μ (finitePlaceEmbedding v) _ (hTs R hR) e F F' 1 t t' ht ht' hL hL'
      simpa using this
    refine ⟨?_, ⟨C + C', fun g => (norm_add_le _ _).trans (add_le_add (hC g) (hC' g))⟩, ?_⟩
    · rcases le_total ‖t‖ ‖t'‖ with hh | hh
      · exact ⟨t, ht, fun κ hκ g => by show F _ + F' _ = F g + F' g; rw [hL κ hκ g, level_mono_of_norm_le _ hh hL' κ hκ g]⟩
      · exact ⟨t', ht', fun κ hκ g => by show F _ + F' _ = F g + F' g; rw [level_mono_of_norm_le _ hh hL κ hκ g, hL' κ hκ g]⟩
    · filter_upwards [h, h', eventually_gt_atTop (0 : ℝ)] with R h1 h2 hR e g
      rw [key R hR e]
      show _ + _ = c e * (F g + F' g)
      rw [h1, h2]; ring
  · rintro a F - ⟨⟨t, ht, hL⟩, ⟨C, hC⟩, h⟩
    refine ⟨⟨t, ht, fun κ hκ g => by show a • F _ = a • F g; rw [hL κ hκ g]⟩, ⟨‖a‖ * C, fun g => by show ‖a • F g‖ ≤ _; rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hC g) (norm_nonneg _)⟩, ?_⟩
    filter_upwards [h, eventually_gt_atTop (0 : ℝ)] with R h1 hR e g
    have := integralOperator_linear_of_level hfsum μ (finitePlaceEmbedding v) _ (hTs R hR) e F 0 a t t ht ht hL (fun κ _ g => rfl)
    rw [add_zero, ioZ, add_zero] at this
    rw [this]
    show a • _ = c e * (a • F g)
    rw [h1, smul_eq_mul, smul_eq_mul]; ring

end GeneralLinearForms.Proofs₂.LocalGammaSpanEigenrelation
