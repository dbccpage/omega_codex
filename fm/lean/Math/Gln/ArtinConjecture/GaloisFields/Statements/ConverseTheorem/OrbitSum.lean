import Gln.ArtinConjecture.GaloisFields.Statements.ConverseTheorem.FamilyCount
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers
variable {k : Fld} [NumberField k] [IsCMField k]
def representativeRationalMatrix (g : GlobalChoices k) {N : ℕ} (s : g.RationalSymmetricSpaceModCenter N) : Matrix (Fin N) (Fin N) k :=
  (MonoidHom.mem_range.mp s.out.1.2).choose.val
def conjMatrix₂ {m m' : Type} (M : Matrix m m' k) : Matrix m m' k := M.map (IsCMField.complexConj k)
def InOne {N : ℕ} (M : Matrix (Fin N) (Fin N) k) : Prop := ∃ (u v : Matrix (Fin N) (Fin N) k) (z : k),
  ArtinGalois.KA.IsUpperUnitriangular₆ u ∧ v * u = 1 ∧ z * IsCMField.complexConj k z = 1 ∧ v * M * conjMatrix₂ u = z • 1
def InR {N : ℕ} (r : ℕ) (M : Matrix (Fin N) (Fin N) k) : Prop := ∃ h : 2 * r < N, 1 ≤ r ∧
  ArtinGalois.KA.lowMinor M r (by omega) ≠ 0 ∧ ∀ r' (_ : r < r') (h' : 2 * r' < N), ArtinGalois.KA.lowMinor M r' (by omega) = 0
def part0 (g : GlobalChoices k) (N : ℕ) : Set (g.RationalSymmetricSpaceModCenter N) := {s | InOne (representativeRationalMatrix g s)}
def rankOrbitPart (g : GlobalChoices k) (N r : ℕ) : Set (g.RationalSymmetricSpaceModCenter N) := {s | ¬ InOne (representativeRationalMatrix g s) ∧ InR r (representativeRationalMatrix g s)}
def partBad (g : GlobalChoices k) (N n : ℕ) : Set (g.RationalSymmetricSpaceModCenter N) := {s | ¬ InOne (representativeRationalMatrix g s) ∧ ∀ r ∈ Finset.Icc 1 n, ¬ InR r (representativeRationalMatrix g s)}
def partI (g : GlobalChoices k) {N : ℕ} (Φ : RamanujanSelberg.G k N → ℂ) (A : Set (g.RationalSymmetricSpaceModCenter N)) : ℂ :=
  ∫ u in (g.Z N).DU, (∑' s : A, Φ (g.act s.1.out.1.1 u.1)) * ((g.Z N).χ u.1)⁻¹ ∂(g.Z N).μU
def OrbitSumAbsolutelyConverges (g : GlobalChoices k) {N : ℕ} (Φ : RamanujanSelberg.G k N → ℂ) : Prop :=
  (∀ u ∈ (g.Z N).DU, Summable fun s : g.RationalSymmetricSpaceModCenter N => ‖Φ (g.act s.out.1.1 u.1)‖) ∧
  IntegrableOn (fun u : AdelicUpperUnipotent k N => ∑' s : g.RationalSymmetricSpaceModCenter N, ‖Φ (g.act s.out.1.1 u.1)‖) (g.Z N).DU (g.Z N).μU ∧
  ∀ A : Set (g.RationalSymmetricSpaceModCenter N), AEStronglyMeasurable (fun u : AdelicUpperUnipotent k N => (∑' s : A, Φ (g.act s.1.out.1.1 u.1)) * ((g.Z N).χ u.1)⁻¹)
    ((g.Z N).μU.restrict (g.Z N).DU)
def Conv : Prop := ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∃ κ₀, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 →
  ∀ (S : Sys T Tw n gc g κ O) i μ, IsSupportedOffS T Tw n gc μ → OrbitSumAbsolutelyConverges g (S.Φ i μ)
def Split : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (n : ℕ) (Φ : RamanujanSelberg.G k (2 * n + 1) → ℂ), OrbitSumAbsolutelyConverges g Φ →
  (g.Z _).WhittakerCoefficientAt (g.θ Φ) 1 = partI g Φ (part0 g _) + ∑ r ∈ Finset.Icc 1 n, partI g Φ (rankOrbitPart g _ r) + partI g Φ (partBad g _ n)
def Bad : Prop := ArtinGalois.KA.RelevantOrbitClassification → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∃ κ₀, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 →
  ∀ (S : Sys T Tw n gc g κ O) i μ, IsSupportedOffS T Tw n gc μ → partI g (S.Φ i μ) (partBad g _ n) = 0
def One : Prop := ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∃ κ₀, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 →
  ∀ (S : Sys T Tw n gc g κ O) i μ, IsSupportedOffS T Tw n gc μ → partI g (S.Φ i μ) (part0 g _) = g.H _ 0 (S.Φ i μ) ab 1
def RankOrbitContribution : Prop := ArtinGalois.KA.RelevantOrbitClassification → ArtinGalois.KA.RelevantOrbitMinorIndex → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∃ κ₀, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k,
  Tw.N = 2 * n + 1 → ∀ (S : Sys T Tw n gc g κ O) i μ, IsSupportedOffS T Tw n gc μ → ∀ r ∈ Finset.Icc 1 n,
    partI g (S.Φ i μ) (rankOrbitPart g _ r) = GeometricRankTerm g _ r (S.Φ i μ)
def Loc : Prop := ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∃ κ₀, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 →
  ∀ (S : Sys T Tw n gc g κ O) i μ, IsSupportedOffS T Tw n gc μ →
    g.H _ 0 (S.Φ i μ) ab 1 = ∫ x, mon T Tw n gc i μ x ∂(W0 T Tw n gc).μK
def OrbitSumConvergenceInput : Prop := Conv
def XRk : Prop := Conv → RankOrbitContribution
def LocalOrbitPartOfConvergence : Prop := Conv → Loc
def BadOrbitPartOfConvergence : Prop := Conv → Bad
def J : Prop := OrbitSumConvergenceInput → XRk → LocalOrbitPartOfConvergence → BadOrbitPartOfConvergence → ArtinGalois.BaseChangeLemmaOfInputs.OrbitSumOfRelevantOrbits
end ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces
