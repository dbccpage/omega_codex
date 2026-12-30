import Gln.ArtinConjecture.GaloisFields.LFunctions.WeightBound.ArchimedeanParameters
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Complex Filter Topology Set
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a12_wt
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.PW

theorem bdInf : ArtinGaloisProofs.a12_wt.BdInf := by
  intro hep hit hsp haw hsl hfc hnp hlo hco hms htf heg ht hc hb hct hcd he1 he2 has hl1 k _ _ k' L K _ _ hS T gc hk R
  refine ⟨1 / (((R * Fintype.card (InfinitePlace k) : ℕ) : ℝ) + 1), by positivity, ?_, fun Tw n hN hR => ?_⟩
  · rw [div_le_one (by positivity)]; have : (0 : ℝ) ≤ ((R * Fintype.card (InfinitePlace k) : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  rcases Nat.eq_zero_or_pos R with hR0 | hR0
  · refine ⟨0, fun π s hr _ _ => ?_⟩
    exfalso
    have : 0 < (base T).rank π := π.out.1.pos
    omega
  have hθ : (0 : ℝ) < 1 / ((R : ℝ) ^ 2 + 1) := by positivity
  have hθ1 : 1 / ((R : ℝ) ^ 2 + 1) ≤ 1 / 2 := by
    apply one_div_le_one_div_of_le (by norm_num)
    have : (1 : ℝ) ≤ R := by exact_mod_cast hR0
    nlinarith
  obtain ⟨K₁, hK⟩ := gam_final ht.stirlingBound (1 / ((R : ℝ) ^ 2 + 1)) hθ hθ1 Tw R
  refine ⟨K₁, fun π s hr hs0 hs1 => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := par_facts ht π.out.1 π.out.2 R hr
  have hs1' : s.re ≤ 1 / ((R : ℝ) ^ 2 + 1) / 2 := by
    have : th R = 1 / ((R : ℝ) ^ 2 + 1) := rfl
    linarith
  have := hK (formArchimedeanParameters π.out.1) s h1 h2 h3 h4 h5 hs0 hs1'
  rw [h6]
  exact this
end ArtinGaloisProofs.a12_wt
