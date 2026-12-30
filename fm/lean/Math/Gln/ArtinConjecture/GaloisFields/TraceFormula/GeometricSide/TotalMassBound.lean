import Gln.ArtinConjecture.GaloisFields.TraceFormula.GeometricSide.ComplexDensityUnique
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.LFunctions.Moments.DirichletPolynomialTerms
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField Filter Topology Complex MeasureTheory
open scoped ENNReal
noncomputable section
namespace ArtinGaloisProofs.GeometricSideMeanSymmetry
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.PW ArtinGalois.AW ArtinGalois.AW.Places

variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}

lemma T_one (Tw : Tower2 k) (e : ℕ) : 1 ≤ Tw.T e := by
  unfold Tower.T
  calc (1 : ℝ) = ∏ w ∈ Tw.Sd, (1 : ℝ) := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun w _ =>
        one_le_pow₀ (by linarith [ArtinGaloisProofs.e_moments.two_le_q w])

lemma norm_le_of_total_mass_le (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (r : ℕ) (Λ : ConfigurationMeasure k) (E : ℂ)
    (hsum : HasSum (fun c : Cf (base T) r => ((c.1.val.factorial : ℂ))⁻¹ * ∫ t, Λ.d c.2.1 t ∂Λ.ν c.2.1) E) (X : ℝ)
    (hX : ∑' c : Cf (base T) r, Λ.ν c.2.1 Set.univ ≤ ENNReal.ofReal X) : ‖E‖ ≤ max X 0 := by
  have hfin : ∀ c : Cf (base T) r, IsFiniteMeasure (Λ.ν c.2.1) := fun c => (Λ.fin _ _).1
  have hb : ∀ c : Cf (base T) r, ‖((c.1.val.factorial : ℂ))⁻¹ * ∫ t, Λ.d c.2.1 t ∂Λ.ν c.2.1‖ ≤
      (Λ.ν c.2.1 Set.univ).toReal := by
    intro c
    haveI := hfin c
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have h1 : ((c.1.val.factorial : ℝ))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _))
    have h2 : ‖∫ t, Λ.d c.2.1 t ∂Λ.ν c.2.1‖ ≤ 1 * (Λ.ν c.2.1).real Set.univ :=
      norm_integral_le_of_norm_le_const (ae_of_all _ fun t => (Λ.fin _ _).2.2 t)
    rw [one_mul, measureReal_def] at h2
    calc _ ≤ 1 * (Λ.ν c.2.1 Set.univ).toReal :=
          mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  have hne : ∑' c : Cf (base T) r, Λ.ν c.2.1 Set.univ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hX
  have hs : Summable fun c : Cf (base T) r => (Λ.ν c.2.1 Set.univ).toReal := ENNReal.summable_toReal hne
  have hsn := Summable.of_nonneg_of_le (fun c => norm_nonneg _) hb hs
  rw [← hsum.tsum_eq]
  calc _ ≤ ∑' c : Cf (base T) r, ‖((c.1.val.factorial : ℂ))⁻¹ * ∫ t, Λ.d c.2.1 t ∂Λ.ν c.2.1‖ :=
        norm_tsum_le_tsum_norm hsn
    _ ≤ ∑' c : Cf (base T) r, (Λ.ν c.2.1 Set.univ).toReal := Summable.tsum_le_tsum hb hsn hs
    _ = (∑' c : Cf (base T) r, Λ.ν c.2.1 Set.univ).toReal :=
        (ENNReal.tsum_toReal_eq fun c => by haveI := hfin c; exact measure_ne_top _ _).symm
    _ ≤ (ENNReal.ofReal X).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hX
    _ = max X 0 := ENNReal.toReal_ofReal'

def EIn (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k) {κ : ℕ} {O : ℝ}
    (S : Sys T Tw n gc g κ O) (G : GeometricSideData Tw n) : Prop :=
  ∀ i r l, ∀ f ∈ (W0 T Tw n gc).LenK i l, ∃ a : ((places k).P →₀ ℕ) →₀ ℂ, (∀ μ ∈ a.support, IsSupportedOffS T Tw n gc μ) ∧
    f = a.sum (fun μ c => c • mon T Tw n gc i μ) ∧ G.E i r f = a.sum (fun μ c => c * GeometricRankTerm g _ r (S.Φ i μ))

end ArtinGaloisProofs.GeometricSideMeanSymmetry
