import Gln.ArtinConjecture.GaloisFields.Statements.ThetaSystems.LevelAndConductorCount
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField IsDedekindDomain Filter Topology Complex MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_l4n
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AutomorphicHeckeAnalysis.L4
variable {k : Fld} [NumberField k] [IsCMField k]
def SpectralDataWeight {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K} (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS)
    (Sg : Finset (RamanujanSelberg.Pl k)) (r : ℕ) (s : ℝ) (x : ArtinGalois.Pair.Dat k) : ENNReal :=
  ∑' c : Cf (base T) r, ∑' t : LiftSummationSet Sg c.2.1 x,
    (Nat.card {e : Equiv.Perm (Fin c.1) // c.2.1 ∘ e = c.2.1 ∧ t.1 ∘ e = t.1} : ENNReal) * ENNReal.ofReal (Cc c.2.1 t.1 ^ s)
def Trans : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (k' L K : Fld) [NumberField K] [NumberField L]
  (hS : Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (r : ℕ) (s : ℝ) (Λ : ConfigurationMeasure k)
  (Sg : ValuationSlice k → Finset (RamanujanSelberg.Pl k)) (ν : ValuationSlice k → Measure (ArtinGalois.Pair.Dat k)) (d : ValuationSlice k → ArtinGalois.Pair.Dat k → ℂ),
  (∀ (m : ℕ) (π : Fin m → Form k), ∑ a, (π a).out.1.n = r → ∀ F : (Fin m → ℝ) → ℂ, Measurable F → (∃ B, ∀ t, ‖F t‖ ≤ B) →
    HasSum (fun t => ∫ x, lift (Sg t) π F x * d t x ∂ν t) (∫ t, F t * Λ.d π t ∂Λ.ν π)) →
  ∑' c : Cf (base T) r, ∫⁻ t, ENNReal.ofReal (Cc c.2.1 t ^ s * ‖Λ.d c.2.1 t‖) ∂Λ.ν c.2.1 ≤
    ∑' t, ∫⁻ x, SpectralDataWeight T (Sg t) r s x * ‖d t x‖₊ ∂ν t
def Core : Prop := ∀ (_ : Tree) (_ : ArtinGalois.BaseChangeIntermediate.NearPar) (_ : TrMeas) (_ : SliceN') (_ : SMa') (_ : SMb') (_ : SMc'),
  ForallTwistData fun k _ _ _ _ _ _ _ _ T gc => ∀ (g : GlobalChoices k) (R : ℕ), ∃ η > (0 : ℝ), ∃ C : ℝ, ∀ n O, R ≤ n → ∃ O' M₁ : ℝ, ∀ M₀ ≥ M₁,
  ∃ κ₀, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 → ∀ (S : Sys T Tw n gc g κ O) M, M₀ < M → M < 2 * M₀ → ∃ K₁ : ℝ, ∀ i,
    ∀ r ∈ Finset.Icc 1 R, ∀ (Sg : ValuationSlice k → Finset (RamanujanSelberg.Pl k)) (ν : ValuationSlice k → Measure (ArtinGalois.Pair.Dat k)) (d : ValuationSlice k → ArtinGalois.Pair.Dat k → ℂ),
      (∀ t, (g.Z r).Unr (Sg t) ∧ (g.Z r).InPoincareClosure (Sg t) ((g.Z r).P (slice g _ r (S.Φ i 0) M t)) ∧
        (g.Z r).IsWhittakerSpectralMeasure (Sg t) ((g.Z r).P (slice g _ r (S.Φ i 0) M t)) (ν t) (d t)) →
      ∑' t, ∫⁻ x, SpectralDataWeight T (Sg t) r (η * M) x * ‖d t x‖₊ ∂ν t ≤
        ENNReal.ofReal (K₁ * Tw.X i.1 ^ (O' - r * M) * Tw.T i.1 ^ (C * M))
theorem assemble (hT : ArtinGaloisProofs.a12_l4n.Trans) (hC : ArtinGaloisProofs.a12_l4n.Core) : ArtinGalois.BaseChangeLemmaOfInputs.LevelConductorOfSlices := by
  unfold ArtinGalois.BaseChangeLemmaOfInputs.LevelConductorOfSlices
  intro htree hnp htr hsl ha hb hc
  unfold L4N ForallTwistData
  intro k _ _ k' L K _ _ hS T gc hB g R
  obtain ⟨η, hη, C, h⟩ := hC htree hnp htr hsl ha hb hc k k' L K hS T gc hB g R
  refine ⟨η, hη, C, fun n O hn => ?_⟩
  obtain ⟨O', M₁, h⟩ := h n O hn
  refine ⟨O', M₁, fun M₀ hM₀ => ?_⟩
  obtain ⟨κ₀, h⟩ := h M₀ hM₀
  refine ⟨κ₀, fun κ hκ Tw hN S M h1 h2 => ?_⟩
  obtain ⟨K₁, h⟩ := h κ hκ Tw hN S M h1 h2
  refine ⟨K₁, fun i r hr Λ hΛ => ?_⟩
  obtain ⟨Sg, ν, d, hdat, -, hsum⟩ := hΛ
  exact (hT k k' L K hS T r (η * M) Λ Sg ν d hsum).trans (h i r hr Sg ν d hdat)
end ArtinGaloisProofs.a12_l4n
