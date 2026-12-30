import Gln.ArtinConjecture.GaloisFields.Statements.ConverseTheorem.FamilyCount
import Gln.ArtinConjecture.GaloisFields.Statements.Slices.UniformOrderCentralCharacter
import Gln.ArtinConjecture.GaloisFields.Statements.AdelicMeasures.Unimodularity
import Gln.ArtinConjecture.GaloisFields.Statements.ThetaSystems.StandardConjugation
import Gln.ArtinConjecture.GaloisFields.Statements.SpectralTheory.SpectralComparison
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField IsDedekindDomain Filter Topology Complex MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.L4
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places
variable {k : Fld} [NumberField k] [IsCMField k]
def LiftSummationSet {m : ℕ} (Sg : Finset (RamanujanSelberg.Pl k)) (π : Fin m → Form k) (x : ArtinGalois.Pair.Dat k) : Set (Fin m → ℝ) :=
  {t : Fin m → ℝ | ∀ v ∉ Sg, (∀ a, ArtinGalois.Aut.Unr v (π a).out.1.φ) ∧ ∀ j, 0 < j → x v j =
      ∑ a, ((RamanujanSelberg.q v : ℝ) : ℂ) ^ (-(t a * I * j)) * ArtinGalois.Pair.ps (roots (π a).out.1 v) j}
def WXw {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K} (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS)
    (Sg : Finset (RamanujanSelberg.Pl k)) (r : ℕ) (wt : ∀ c : Cf (base T) r, (Fin c.1 → ℝ) → ℝ) (x : ArtinGalois.Pair.Dat k) : ENNReal :=
  ∑' c : Cf (base T) r, ∑' t : LiftSummationSet Sg c.2.1 x,
    (Nat.card {e : Equiv.Perm (Fin c.1) // c.2.1 ∘ e = c.2.1 ∧ t.1 ∘ e = t.1} : ENNReal) * ENNReal.ofReal (wt c t.1)
def finiteConductor (f : RamanujanSelberg.Form k) : ℝ := ∏ᶠ v, RamanujanSelberg.q v ^ aExp f v
def archimedeanConductor (f : RamanujanSelberg.Form k) : ℝ := ∏ τ, ((formInfinitesimalCharacter f τ).map fun z => 1 + ‖z‖).prod
def CcF {m : ℕ} (π : Fin m → Form k) : ℝ := ∏ a, finiteConductor (π a).out.1
def CcI {m : ℕ} (π : Fin m → Form k) (t : Fin m → ℝ) : ℝ := ∏ a, archimedeanConductor (π a).out.1 * (1 + |t a|)
def capEig (S : RamanujanSelberg.RealIsobaricSum k) (p : InfinitePlace k) (cj : Bool) (u : ℂ) : ℂ :=
  ∏ i, ((formInfinitesimalCharacter (S.f i) (if cj then ComplexEmbedding.conjugate p.embedding else p.embedding)).map (u - ·)).prod
def capelliEigenvalueProduct (S : RamanujanSelberg.RealIsobaricSum k) (l : List (InfinitePlace k × Bool × ℂ)) : ℂ := (l.map fun q => capEig S q.1 q.2.1 q.2.2).prod
def isobaricArchimedeanConductor (S : RamanujanSelberg.RealIsobaricSum k) : ℝ := ∏ i, ∏ τ, ((formInfinitesimalCharacter (S.f i) τ).map fun z => 1 + ‖z‖).prod
def RefLev : Prop := ∀ (_ : Tree) (_ : ArtinGalois.BaseChangeIntermediate.NearPar) (_ : TrMeas) (_ : SliceN') (_ : SMa') (_ : SMb') (_ : SMc'),
  ForallTwistData fun k _ _ _ _ _ _ _ _ T gc => ∀ (g : GlobalChoices k) (R : ℕ), ∃ c₁ c₂ : ℝ, ∀ n O, R ≤ n → ∃ κ₀, ∀ κ ≥ κ₀,
  ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 → ∀ (S : Sys T Tw n gc g κ O) (M : ℝ), ∃ K : ℝ, ∀ i, ∀ r ∈ Finset.Icc 1 R, ∀ t : ValuationSlice k,
    ∃ Lr : ℕ, 0 < Lr ∧ (Lr : ℝ) ≤ K * Tw.T i.1 ^ c₁ * max 1 (t.Q * Tw.T i.1 ^ (-(r * (2 * n + 1 - r) : ℝ))) ^ c₂ ∧
      Lev Lr ((g.Z r).P (slice g _ r (S.Φ i 0) M t))
def CondCar : Prop := ∀ (_ : Tree) (_ : TrMeas) (_ : SMb'), ∀ (k : Fld) [NumberField k] [IsCMField k] (r : ℕ) (Z : Fix k r),
  0 < r → ∃ (j : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (w : RamanujanSelberg.G k r → ℂ) (L : ℕ) (B : ℝ)
    (ν : Measure (ArtinGalois.Pair.Dat k)) (d : ArtinGalois.Pair.Dat k → ℂ), Z.Unr Sg → Z.InPoincareClosure Sg w → 0 < L → Lev L w → Z.Sob j B w →
    Z.IsWhittakerSpectralMeasure Sg w ν d → ∀ᵐ x ∂ν, d x ≠ 0 → ∀ S, IsDatumOfIsobaricSum Sg r S x → ∏ a, finiteConductor (S.f a) ≤ (L : ℝ) ^ C
def ConfCnt : Prop := Tree → ∀ (k : Fld) [NumberField k] [IsCMField k] (k' L K : Fld) [NumberField K] [NumberField L]
  (hS : Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (r : ℕ) (Sg : Finset (RamanujanSelberg.Pl k)) (x : ArtinGalois.Pair.Dat k)
  (S : RamanujanSelberg.RealIsobaricSum k) (s : ℝ), IsDatumOfIsobaricSum Sg r S x →
    WXw T Sg r (fun c _ => CcF c.2.1 ^ s) x ≤ ENNReal.ofReal ((r.factorial : ℝ) ^ 2 * (∏ a, finiteConductor (S.f a)) ^ s)
def ArchW : Prop := ∀ (_ : Tree) (_ : ArtinGalois.BaseChangeIntermediate.NearPar) (_ : TrMeas) (_ : SliceN') (_ : SMa') (_ : SMb') (_ : SMc'),
  ForallTwistData fun k _ _ _ _ _ _ _ _ T gc => ∀ (g : GlobalChoices k) (R : ℕ), ∃ η > (0 : ℝ), ∃ C : ℝ, ∀ n O, R ≤ n → ∃ O' M₁ : ℝ, ∀ M₀ ≥ M₁,
  ∃ κ₀, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 → ∀ (S : Sys T Tw n gc g κ O) M, M₀ < M → M < 2 * M₀ → ∃ K : ℝ, ∀ i,
    ∀ r ∈ Finset.Icc 1 R, ∀ (t : ValuationSlice k) (Sg : Finset (RamanujanSelberg.Pl k)) (ν : Measure (ArtinGalois.Pair.Dat k)) (d : ArtinGalois.Pair.Dat k → ℂ),
      (g.Z r).Unr Sg → (g.Z r).InPoincareClosure Sg ((g.Z r).P (slice g _ r (S.Φ i 0) M t)) →
      (g.Z r).IsWhittakerSpectralMeasure Sg ((g.Z r).P (slice g _ r (S.Φ i 0) M t)) ν d →
      ∃ f : ArtinGalois.Pair.Dat k → ENNReal, Measurable f ∧ (∀ᵐ x ∂ν, WXw T Sg r (fun c u => CcI c.2.1 u ^ (η * M)) x ≤ f x) ∧
      ∫⁻ x, f x * ‖d x‖₊ ∂ν ≤ ENNReal.ofReal (K * Tw.T i.1 ^ (C * M) *
        Tw.X i.1 ^ O' * max 1 t.Q ^ O' * t.Q ^ (-(M / 2)) * Tw.T i.1 ^ (-(r * (2 * n + 1 - r) : ℝ) * (M / 2)))
def ArchCap : Prop := ∀ (_ : Tree) (_ : SMa') (_ : SMc'), ∀ (k : Fld) [NumberField k] [IsCMField k] (r : ℕ) (Z : Fix k r),
  0 < r → ∃ (j d₀ : ℕ) (C : ℝ), ∀ l : List (InfinitePlace k × Bool × ℂ), ∃ Cl : ℝ,
    ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (w : RamanujanSelberg.G k r → ℂ) (L : ℕ) (B : ℝ) (ν : Measure (ArtinGalois.Pair.Dat k)) (d : ArtinGalois.Pair.Dat k → ℂ),
    Z.Unr Sg → Z.InPoincareClosure Sg w → 0 < L → Lev L w → 0 ≤ B → Z.Sob (j + d₀ * l.length) B w → Z.IsWhittakerSpectralMeasure Sg w ν d →
    ∃ f : ArtinGalois.Pair.Dat k → ENNReal, Measurable f ∧
      (∀ᵐ x ∂ν, d x ≠ 0 → ∀ S, IsDatumOfIsobaricSum Sg r S x → ENNReal.ofReal ‖capelliEigenvalueProduct S l‖ ≤ f x) ∧
      ∫⁻ x, f x * ‖d x‖₊ ∂ν ≤ ENNReal.ofReal (Cl * (L : ℝ) ^ C * B)
def ArchPoly : Prop := Tree → ∀ (k : Fld) [NumberField k] [IsCMField k] (r : ℕ), ∃ (Kx : ℕ) (C : ℝ)
  (ls : List (List (InfinitePlace k × Bool × ℂ))),
  (∀ (k' L K : Fld) [NumberField K] [NumberField L] (hS : Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS)
    (Sg : Finset (RamanujanSelberg.Pl k)) (x : ArtinGalois.Pair.Dat k) (S : RamanujanSelberg.RealIsobaricSum k) (s : ℝ), IsDatumOfIsobaricSum Sg r S x → 0 ≤ s →
    WXw T Sg r (fun c u => CcI c.2.1 u ^ s) x ≤ ENNReal.ofReal (C ^ (s + 1) * isobaricArchimedeanConductor S ^ (Kx * s))) ∧
  ∀ S : RamanujanSelberg.RealIsobaricSum k, S.rank = r → isobaricArchimedeanConductor S ≤ C * (ls.map fun l => ‖capelliEigenvalueProduct S l‖).sum
def ReferenceLevelOfUnimodular : Prop := ArtinGalois.BaseChangeLemmaOfInputs.ConjStd → ArtinGalois.AdelicMeasuresSpectralDensities.Unimod → ArtinGalois.AdelicMeasuresSpectralDensities.PsiLoc → RefLev
def ConductorBoundOfArtinConductor : Prop := ArtinGalois.BaseChangeLemmaOfInputs.IsArtinConductorExponent → WeilDeligneDictionary.Conductors → CondCar
def ConfigurationCountOfArtinConductor : Prop := ArtinGalois.BaseChangeLemmaOfInputs.IsArtinConductorExponent → ArtinGalois.BaseChangeLemmaOfInputs.FormOps → ConfCnt
def XArchCap : Prop := ArchCap
def XArchPoly : Prop := ArchPoly
def J : Prop := RefLev → CondCar → ConfCnt → ArchCap → ArchPoly → ArtinGalois.BaseChangeLemmaOfInputs.LevelConductorOfSlices
end ArtinGalois.AutomorphicHeckeAnalysis.L4
