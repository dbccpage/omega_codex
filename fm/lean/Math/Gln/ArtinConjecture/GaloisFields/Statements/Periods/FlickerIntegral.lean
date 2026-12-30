import Gln.ArtinConjecture.GaloisFields.Statements.Periods.FlickerGlobalIdentity
import Gln.ArtinConjecture.GaloisFields.Statements.MassFormula.NormalizedMassChain
import Gln.ArtinConjecture.GaloisFields.LFunctions.AsaiGrowth.QuotientForm
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section

namespace ArtinGalois.AutomorphicHeckeAnalysis.FlickerPeriodIntegral
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt ArtinGalois.AutomorphicHeckeAnalysis.L9 ArtinGalois.AutomorphicHeckeAnalysis.Mz
variable {k : Fld} [NumberField k] [IsCMField k]

def flickerLocalIntegral (g : GlobalChoices k) {n : ℕ} (v : (places k).V) (Wf : ∀ w : RamanujanSelberg.Pl k, GL (Fin (2 * n + 1)) (w.adicCompletion k) → ℂ)
    (m : ℕ) (s : ℂ) : ℂ :=
  if h : (places k).split v then (g.Qs v h).flickerIntegral (Wf (g.Qs v h).w) (ConjugateWhittakerFunction (g.Qs v h).w Wf) (ArtinGalois.AutomorphicHeckeAnalysis.FlickerPeriodIntegral₂.lastRowCongruenceIndicator (g.Qs v h).y m) s
  else (g.Qi v h).flickerIntegral (Wf (g.Qi v h).w) (ArtinGalois.AutomorphicHeckeAnalysis.FlickerPeriodIntegral₂.lastRowCongruenceIndicator (g.Qi v h).y m) s
end ArtinGalois.AutomorphicHeckeAnalysis.FlickerPeriodIntegral

namespace ArtinGalois.AutomorphicHeckeAnalysis.FlickerPeriodIntegral
open AutomorphicRepresentationsGL RankinSelbergTheory CMBaseChange CyclicBaseChange.A.AsaiGlobalIdentity RankinSelbergTheory.C2 RankinSelbergTheory.EqualRankIntegral RankinSelbergTheory.D RankinSelbergTheory.Main CMBaseChange.AsaiHolomorphy
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt ArtinGalois.AutomorphicHeckeAnalysis.L9 ArtinGalois.AutomorphicHeckeAnalysis.Mz

def psiArch {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] (E : CMBaseChange.Emb K L) {n : ℕ}
    (ν : Measure (RankinSelbergTheory.ArchimedeanGL₃ K (n + 1))) (w : RankinSelbergTheory.ArchimedeanGL₃ L (n + 1) → ℂ) (Φi : ArchimedeanRowVector K (Fin (n + 1)) → ℂ) (s : ℂ) : ℂ :=
  ∫ h, w (E.κI h) * Φi (inf (RankinSelbergTheory.lr ((h, 1) : RankinSelbergTheory.G K (n + 1)))) * (RankinSelbergTheory.adI h : ℂ) ^ s ∂ν

def pInt {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] (E : CMBaseChange.Emb K L) {n : ℕ}
    (μ : Measure (RankinSelbergTheory.G K (n + 1))) (DP : Set (RankinSelbergTheory.G K (n + 1))) (φ : RankinSelbergTheory.G L (n + 1) → ℂ) (Φi : ArchimedeanRowVector K (Fin (n + 1)) → ℂ)
    (Φ : ∀ v : RankinSelbergTheory.Pl K, (Fin (n + 1) → AdelicSymplecticBasics.Fv K v) → ℂ) (s : ℂ) : ℂ :=
  ∫ g in DP, φ (E.ι g * (E.D _)⁻¹) * RankinSelbergTheory.pureTensor₃ Φi (pf Φ) (RankinSelbergTheory.lr g) * (RankinSelbergTheory.ad g : ℂ) ^ s ∂μ

def FlickerUnfoldingEulerProduct : Prop := CMBaseChange.ForAllEmbeddingData fun K L _ _ _ _ _ E => ∀ (n : ℕ)
  (μ : Measure (RankinSelbergTheory.G K (n + 1))) (DP : Set (RankinSelbergTheory.G K (n + 1))) (ν : Measure (RankinSelbergTheory.ArchimedeanGL₃ K (n + 1))),
    μ.IsHaarMeasure → RankinSelbergTheory.IsRationalFundamentalDomain n μ DP → RankinSelbergTheory.IsSec ν → ∃ e : ℂ, e ≠ 0 ∧
  ∀ (π : AutomorphicRepresentationsGL.Cusp L (Fin (n + 1))), π.Unitary → ∀ (φ : RankinSelbergTheory.G L (n + 1) → ℂ) (w : RankinSelbergTheory.ArchimedeanGL₃ L (n + 1) → ℂ)
    (W : ∀ u : RankinSelbergTheory.Pl L, AutomorphicComparison.GLv (Fin (n + 1)) u → ℂ)
    (Φi : ArchimedeanRowVector K (Fin (n + 1)) → ℂ) (Φ : ∀ v : RankinSelbergTheory.Pl K, (Fin (n + 1) → AdelicSymplecticBasics.Fv K v) → ℂ),
    φ ∈ π.1 → RankinSelbergTheory.IsSmoothBoundedCuspidal φ → (∀ N : ℕ, ∃ B : ℝ, ∀ g, ‖φ g‖ ≤ B * CMBaseChange.m1 g ^ N) → RankinSelbergTheory.Adm true π W →
    RankinSelbergTheory.PartialWhittakerCoefficient (RankinSelbergTheory.χb L true) 1 φ = RankinSelbergTheory.pW w W → RankinSelbergTheory.AdmΦ Φ → RankinSelbergTheory.RapidDecayWithFourier (RankinSelbergTheory.pureTensor₃ Φi (pf Φ)) →
    ∃ x₀ : ℝ, ∀ s : ℂ, x₀ < s.re → ∃ a : ℂ, HasProd (fun v => AutomorphicRepresentationsGL.intN (E.Fl W (Φ v) s)) a ∧
      pInt E μ DP φ Φi Φ s = e * psiArch E ν w Φi s * a

def FlickerLocalHolomorphic : Prop := Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∀ κ (Tw : Tower2 k), Tw.N = 2 * n + 1 →
  ∀ S : Sys T Tw n gc g κ O, ArtinGalois.AutomorphicHeckeAnalysis.L12.IsMassFormulaSystem S → ∃ ε : ℝ, 0 < ε ∧ ∀ i (τ : ArtinGalois.PW.Mem Tw i)
    (Wf : ∀ w : RamanujanSelberg.Pl k, GL (Fin (2 * n + 1)) (w.adicCompletion k) → ℂ),
    InMod g (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) τ Wf → ∀ v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S, ∃ m₀ : ℕ, ∀ m ≥ m₀,
      DifferentiableOn ℂ (flickerLocalIntegral g v Wf m) {s | 1 - ε < s.re}

def FlickerModelComparison : Prop := Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∀ κ (Tw : Tower2 k), Tw.N = 2 * n + 1 →
  ∀ S : Sys T Tw n gc g κ O, ArtinGalois.AutomorphicHeckeAnalysis.L12.IsMassFormulaSystem S → ∀ d : UnfoldingMeasureData g (2 * n + 1), d.IsAdmissibleMeasureData →
  ∃ (E : CMBaseChange.Emb (maximalRealSubfield k) k) (μ : Measure (RankinSelbergTheory.G (maximalRealSubfield k) (2 * n + 1)))
    (DP : Set (RankinSelbergTheory.G (maximalRealSubfield k) (2 * n + 1))) (ν : Measure (RankinSelbergTheory.ArchimedeanGL₃ (maximalRealSubfield k) (2 * n + 1)))
    (μ₁ : Measure (AutomorphicRepresentationsGL.G1 (maximalRealSubfield k) (Fin (2 * n + 1)))) (D₁ : Set (AutomorphicRepresentationsGL.G1 (maximalRealSubfield k) (Fin (2 * n + 1))))
    (Φi : ArchimedeanRowVector (maximalRealSubfield k) (Fin (2 * n + 1)) → ℂ) (Ψ : ArF k (2 * n + 1) → ℂ → ℂ)
    (κP κA : ℂ) (κv κh : (places k).V → ℂ) (x₁ ε : ℝ) (L₀ : ℕ),
    μ.IsHaarMeasure ∧ RankinSelbergTheory.IsRationalFundamentalDomain (2 * n) μ DP ∧ RankinSelbergTheory.IsSec ν ∧ μ₁.IsHaarMeasure ∧
    SymplecticTransfer.IsSubgroupFundamentalDomain (AutomorphicRepresentationsGL.Γ1 (maximalRealSubfield k) (Fin (2 * n + 1))) D₁ μ₁ ∧ 0 < ε ∧ 0 < L₀ ∧
    κP ≠ 0 ∧ κA ≠ 0 ∧ (∀ v, κv v ≠ 0 ∧ κh v ≠ 0) ∧
    ∀ i (τ : ArtinGalois.PW.Mem Tw i) (π : Form k) φ Wi Wf, Match T gc Tw n i τ π → IsVectorOfMember τ φ → TrK τ φ → WhittakerFactorsOverFinitePlaces g φ Wi Wf →
      InMod g (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) τ Wf →
      ∃ (πL : AutomorphicRepresentationsGL.Cusp k (Fin (2 * n + 1))) (φL : RankinSelbergTheory.G k (2 * n + 1) → ℂ) (w : RankinSelbergTheory.ArchimedeanGL₃ k (2 * n + 1) → ℂ)
        (W : ∀ u : RankinSelbergTheory.Pl k, AutomorphicComparison.GLv (Fin (2 * n + 1)) u → ℂ) (Lc : ℂ → ℂ),
        πL.Unitary ∧ φL ∈ πL.1 ∧ RankinSelbergTheory.IsSmoothBoundedCuspidal φL ∧ (∀ N : ℕ, ∃ B : ℝ, ∀ g, ‖φL g‖ ≤ B * CMBaseChange.m1 g ^ N) ∧
        RankinSelbergTheory.Adm true πL W ∧ RankinSelbergTheory.PartialWhittakerCoefficient (RankinSelbergTheory.χb k true) 1 φL = RankinSelbergTheory.pW w W ∧
        (∀ (t : ℝ) (x : RankinSelbergTheory.G (maximalRealSubfield k) (2 * n + 1)),
          φL (E.ι (scA (aI t) * x) * (E.D _)⁻¹) = φL (E.ι x * (E.D _)⁻¹)) ∧
        Continuous (fun x : RankinSelbergTheory.G (maximalRealSubfield k) (2 * n + 1) => φL (E.ι x * (E.D _)⁻¹)) ∧
        (∀ γ (x : RankinSelbergTheory.G (maximalRealSubfield k) (2 * n + 1)),
          φL (E.ι (rationalToAdelicGL₄ (maximalRealSubfield k) _ γ * x) * (E.D _)⁻¹) = φL (E.ι x * (E.D _)⁻¹)) ∧
        (∀ j : ℕ, ∃ β : ℝ, ∀ x : RankinSelbergTheory.G (maximalRealSubfield k) (2 * n + 1),
          ‖φL (E.ι x * (E.D _)⁻¹)‖ ≤ β * CMBaseChange.m1 x ^ j) ∧
        (∀ s : ℂ, x₁ < s.re → psiArch E ν w Φi s = Ψ Wi s) ∧
        globalPeriod d φ = κP * ∫ h in D₁, φL (E.ι h.1 * (E.D _)⁻¹) ∂μ₁ ∧
        DifferentiableOn ℂ Lc {s | 1 - ε < s.re} ∧ Lc 1 = κA * PartialAsaiContinuation (base T) (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) 1 π 0 ∧
        ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ Φ : ∀ v : RankinSelbergTheory.Pl (maximalRealSubfield k), (Fin (2 * n + 1) → AdelicSymplecticBasics.Fv (maximalRealSubfield k) v) → ℂ,
          RankinSelbergTheory.AdmΦ Φ ∧ RankinSelbergTheory.RapidDecayWithFourier (RankinSelbergTheory.pureTensor₃ Φi (pf Φ)) ∧ Continuous (RankinSelbergTheory.pureTensor₃ Φi (pf Φ)) ∧ RankinSelbergTheory.pureTensor₃ Φi (pf Φ) 0 = 0 ∧
          (∀ j : ℕ, ∃ α : ℝ, Bd L₀ j α (RankinSelbergTheory.pureTensor₃ Φi (pf Φ)) ∧ Bd L₀ j α (RankinSelbergTheory.FT (RankinSelbergTheory.pureTensor₃ Φi (pf Φ)))) ∧
          RankinSelbergTheory.FT (RankinSelbergTheory.pureTensor₃ Φi (pf Φ)) 0 = (∏ v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S, κh v * ArtinGalois.AutomorphicHeckeAnalysis.FlickerPeriodIntegral₂.lastRowCongruenceVolumeAt g n v m) ∧
          ∀ s : ℂ, x₁ < s.re → HasProd (fun v => AutomorphicRepresentationsGL.intN (E.Fl W (Φ v) s))
            ((∏ v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S, κv v * flickerLocalIntegral g v Wf m s) * Lc s / (s - 1))

def FlickerGoodVectors : Prop := Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∀ κ (Tw : Tower2 k), Tw.N = 2 * n + 1 →
  ∀ S : Sys T Tw n gc g κ O, ArtinGalois.AutomorphicHeckeAnalysis.L12.IsMassFormulaSystem S →
  ∀ i (τ : ArtinGalois.PW.Mem Tw i) (π : Form k) φ Wi Wf, Match T gc Tw n i τ π → IsVectorOfMember τ φ → TrK τ φ → WhittakerFactorsOverFinitePlaces g φ Wi Wf →
    InMod g (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) τ Wf → PartialAsaiContinuation (base T) (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) 1 π 0 ≠ 0 ∧
    ∃ (φ' : RamanujanSelberg.G k (2 * n + 1) → ℂ) (Wf' : ∀ w : RamanujanSelberg.Pl k, GL (Fin (2 * n + 1)) (w.adicCompletion k) → ℂ),
      IsVectorOfMember τ φ' ∧ TrK τ φ' ∧ WhittakerFactorsOverFinitePlaces g φ' Wi Wf' ∧ InMod g (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) τ Wf' ∧
      ∀ v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S, locPer g v Wf' ≠ 0

end ArtinGalois.AutomorphicHeckeAnalysis.FlickerPeriodIntegral
