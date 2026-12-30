import Gln.ArtinConjecture.GaloisFields.TraceFormula.RankOrbits.OrbitClassification
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.RankOrbits
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.Vn ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces ArtinGalois.KA ArtinGaloisProofs.LowerMinorVanishing
variable {k : Fld} [NumberField k] [IsCMField k] {N : ℕ}

theorem chi_norm (g : GlobalChoices k) (u : RamanujanSelberg.G k N) : ‖(g.Z N).χ u‖ = 1 := Circle.norm_coe _

theorem partialIntegral_union (g : GlobalChoices k) (Φ : RamanujanSelberg.G k N → ℂ) (hC : OrbitSumAbsolutelyConverges g Φ) {A B : Set (g.RationalSymmetricSpaceModCenter N)} (hd : Disjoint A B) :
    partI g Φ (A ∪ B) = partI g Φ A + partI g Φ B := by
  unfold partI
  have hfd := (g.Z N).fdU.nullMeasurableSet
  have hsum : ∀ u ∈ (g.Z N).DU, Summable fun s : g.RationalSymmetricSpaceModCenter N => Φ (g.act s.out.1.1 u.1) :=
    fun u hu => (hC.1 u hu).of_norm
  have hint : ∀ C : Set (g.RationalSymmetricSpaceModCenter N), IntegrableOn (fun u : AdelicUpperUnipotent k N =>
      (∑' s : C, Φ (g.act s.1.out.1.1 u.1)) * ((g.Z N).χ u.1)⁻¹) (g.Z N).DU (g.Z N).μU := by
    intro C
    refine Integrable.mono' hC.2.1 (hC.2.2 C) ?_
    filter_upwards [ae_restrict_mem₀ hfd] with u hu
    rw [_root_.norm_mul, norm_inv, chi_norm, inv_one, mul_one]
    set F : g.RationalSymmetricSpaceModCenter N → ℝ := fun s => ‖Φ (g.act s.out.1.1 u.1)‖ with hF
    have h1 : Summable F := hC.1 u hu
    have h2 : ∑' s : C, F s ≤ ∑' s, F s := Summable.tsum_subtype_le (γ := ℝ) F C (fun _ => norm_nonneg _) h1
    exact (norm_tsum_le_tsum_norm (h1.subtype C)).trans h2
  rw [← integral_add (hint A) (hint B)]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem₀ hfd] with u hu
  rw [← add_mul, Summable.tsum_union_disjoint hd ((hsum u hu).subtype A) ((hsum u hu).subtype B)]

end ArtinGaloisProofs.RankOrbits
