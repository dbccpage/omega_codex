import Gln.ArtinConjecture.GaloisFields.TraceFormula.TrivialSlices.HybridSupport
import Gln.ArtinConjecture.GaloisFields.TraceFormula.TrivialSlices.Assembly
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TrivialSliceTruncatedMeasures
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicHeckeAnalysis.L8

def yL {k : Fld} [NumberField k] (Lv : ℕ) (hLv : 0 < Lv) (r : ℕ) : ℝ :=
  ((∏ w ∈ (Ideal.finite_factors (I := Ideal.span {(Lv : 𝓞 k)})
    (by rw [_root_.Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact_mod_cast hLv.ne')).toFinset,
    ‖(Lv : w.adicCompletion k)‖) ^ r)⁻¹

theorem lev_mul {k : Fld} [NumberField k] [IsCMField k] {N : ℕ} (L m : ℕ) (Φ : RamanujanSelberg.G k N → ℂ) (h : Lev L Φ) :
    Lev (L * m) Φ := by
  intro u hu1 hu x
  refine h u hu1 (fun v => ⟨(hu v).1, fun i j => ((hu v).2 i j).trans ?_⟩) x
  rw [v_le_iff_norm, Nat.cast_mul, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_nat_le _ _)

theorem supp_mul {k : Fld} [NumberField k] [IsCMField k] (w : RamanujanSelberg.Pl k) (L m : ℕ) (x : w.adicCompletion k)
    (h : Valued.v ((m : w.adicCompletion k) * x) ≤ 1) : Valued.v (((L * m : ℕ) : w.adicCompletion k) * x) ≤ 1 := by
  apply Valued.toNormedField.norm_le_one_iff.1
  have h' := Valued.toNormedField.norm_le_one_iff.2 h
  rw [Nat.cast_mul, mul_assoc, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (norm_nat_le _ _)).trans h'

theorem xMix_main : ArtinGalois.AutomorphicHeckeAnalysis.L10.StandardSystemMixSizeOfConjugation := by
  intro hC k _ _ k' L K _ _ hS T gc hBF g R
  refine ⟨0, fun n hn' O => ⟨0, fun M₀ hM₀ => ⟨0, fun κ hκ Tw hN S M hW hM0 hM2 r hr => ?_⟩⟩⟩
  intro i μ i' μ' hμ hμ' P
  obtain ⟨L₁, hL₁, hlev⟩ := mix_lev g hC S hW i i' μ μ' hμ hμ' P
  obtain ⟨L₂, hL₂, hsupp⟩ := mix_supp g hC S hW i i' μ μ' hμ hμ' P
  obtain ⟨B, hB1, hsup⟩ := mix_sup g hC S hW i i' μ μ' hμ hμ' P
  have hLv : 0 < L₁ * L₂ := Nat.mul_pos hL₁ hL₂
  have hsuppL : ∀ s, g.InAdelicSymmetricSpace s → (FiniteLocalData.mix P (ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i' μ') (ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i μ)).Φ s ≠ 0 →
      ∃ z : (RamanujanSelberg.Ad k)ˣ, z.val * g.c z.val = 1 ∧ ∀ (w : RamanujanSelberg.Pl k) (a b : Fin (2 * n + 1)),
        Valued.v (((L₁ * L₂ : ℕ) : w.adicCompletion k) * (cpt w (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z * s)).val a b) ≤ 1 := by
    intro s hs hne
    obtain ⟨z, hz, hzs⟩ := hsupp s hs hne
    exact ⟨z, hz, fun w a b => supp_mul w L₁ L₂ _ (hzs w a b)⟩
  refine ⟨B, L₁ * L₂, yL (k := k) (L₁ * L₂) hLv, hB1, ⟨hLv, hsup, fun s hs => lev_mul L₁ L₂ _ (hlev s hs), hsuppL, ?_⟩⟩
  intro s hs hne r' hr' _ _ _ T' hT hLT
  obtain ⟨z, hz, hzs⟩ := hsuppL s hs hne
  exact minor_of_supp g hC (L₁ * L₂) hLv s z hz hzs r' hr' T' hT hLT

end ArtinGaloisProofs.TrivialSliceTruncatedMeasures
