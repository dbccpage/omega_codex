import Gln.ArtinConjecture.GaloisFields.Statements.TestFunctions.LocalTestFunctions
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Matrix MeasureTheory Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TestSystemExistence
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.Sx

variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}

theorem H_smul (g : GlobalChoices k) (N : ℕ) (c : ℂ) (Φa Φf : RamanujanSelberg.G k N → ℂ) :
    g.H N 0 ((c • Φa) * Φf) ab 1 = c * g.H N 0 (Φa * Φf) ab 1 := by
  unfold GlobalChoices.H
  rw [mul_left_comm]
  congr 1
  rw [← integral_const_mul]
  congr 1
  funext b
  dsimp only
  simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem fOf_zero (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (i : ArtinGalois.PW.Fam Tw)
    (v : (places k).V) : fOf T Tw n gc i 0 v = fun _ => 1 := by
  funext y; simp [fOf]

theorem localWhittakerFactor_eq_one {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {Tw : Tower2 k} {n : ℕ} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} {g : GlobalChoices k} {O₁ O₂ : ℕ}
    {Lf : LocFam Tw n g} (hok : IsGoodLocalFamily T Tw n gc g O₁ O₂ Lf) (i : ArtinGalois.PW.Fam Tw) (v : (places k).V) :
    localWhittakerValue Lf i v = 1 := by
  have h0 : IsSupportedOffS T Tw n gc 0 := fun p hp => by simp at hp
  unfold localWhittakerValue
  split_ifs with h
  · have hcl : ClS T Tw n gc g i v h (fOf T Tw n gc i 0 v) (Lf.Φs i 0 v h) := by
      by_cases hv : v ∈ (W0 T Tw n gc).S
      · exact hok.1.cl i 0 v h hv
      · exact hok.2.clS i 0 h0 v h hv
    obtain ⟨ω, E, -, -, -, hbr⟩ := hcl
    have hf : ∀ o, E.f o = 1 := by
      intro o
      split_ifs at hbr with hv
      · exact (hbr o).1
      · obtain ⟨p, -, -, hp⟩ := hbr
        rw [(hp o).1, fOf_zero]
    have := E.prob
    rw [E.mean 1 1]
    simp [hf, (E.one _).1, (E.one _).2]
  · obtain ⟨ω, E, -, -, p, -, -, hp⟩ := hok.2.clI i 0 h0 v h
    have := E.prob
    rw [E.mean 1]
    simp [(hp _).1, fOf_zero, E.one]

theorem gNormP (hF : GFactP) (hCI : ConjugationOnAdelicComponents) : GNormP := by
  intro hC hPs k _ _ k' L K _ _ hS T gc hB g n O₁ O₂ Tw Lf κ Φa hn hN hok har haw
  obtain ⟨c₀, hc0, hf⟩ := hF hC hCI hPs k k' L K hS T gc hB g n O₁ O₂ Tw Lf κ Φa hn hN hok har haw
  refine ⟨c₀⁻¹, fun i => ?_⟩
  have h1 : ∏ᶠ v, localWhittakerValue Lf i v = 1 := by
    rw [finprod_congr (fun v => localWhittakerFactor_eq_one hok i v)]; exact finprod_one
  rw [H_smul, hf i, h1, mul_one, inv_mul_cancel₀ hc0]

end ArtinGaloisProofs.TestSystemExistence
