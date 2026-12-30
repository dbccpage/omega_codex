import Gln.ArtinConjecture.GaloisFields.Statements.RankinSelberg.GlobalIntegral
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TwistConjugateDual.FieldAutomorphism
import Gln.Functoriality.SmallRank.RealGroups.UnitaryExponents.Main
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Filter Topology
open NumberField.InfinitePlace.Completion
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.RankinSelbergResidueModel
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt ArtinGalois.AutomorphicHeckeAnalysis.L9 ArtinGalois.AutomorphicHeckeAnalysis.Mz ArtinGalois.AutomorphicHeckeAnalysis.LocalRankinSelbergPieces ArtinGalois.AutomorphicHeckeAnalysis.LocalZetaIntegralPieces ArtinGalois.AutomorphicHeckeAnalysis.GlobalRankinSelbergIntegral

section defs
variable {k : Type} [Field k] [NumberField k] {N : ℕ}
def tr (φ : RamanujanSelberg.G k N → ℂ) : RankinSelbergTheory.G k N → ℂ := fun x => φ (RamanujanSelberg.AdelicModelIsomorphism.e.symm x)
def trc (φ : RamanujanSelberg.G k N → ℂ) : RankinSelbergTheory.G k N → ℂ := fun x => conj (φ (RamanujanSelberg.AdelicModelIsomorphism.e.symm x))
def vA (x : RamanujanSelberg.Ad k) : LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct k :=
  ((fun w => ringEquivRealOfIsReal w.2 (RamanujanSelberg.evI w.1 x), fun w => ringEquivComplexOfIsComplex w.2 (RamanujanSelberg.evI w.1 x)), x.2)
end defs

def B1 : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (N : ℕ), 0 < N →
  ∃ (μ : Measure (RankinSelbergTheory.G k N)) (DP : Set (RankinSelbergTheory.G k N)) (μ₁ : Measure (AutomorphicRepresentationsGL.G1 k (Fin N))) (D₁ : Set (AutomorphicRepresentationsGL.G1 k (Fin N))),
    μ.IsHaarMeasure ∧ RankinSelbergTheory.IsRationalFundamentalDomain (N - 1) μ DP ∧ μ₁.IsHaarMeasure ∧ SymplecticTransfer.IsSubgroupFundamentalDomain (AutomorphicRepresentationsGL.Γ1 k (Fin N)) D₁ μ₁

def B2 : Prop := Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∀ (Tw : Tower2 k), Tw.N = 2 * n + 1 →
  ∀ i (τ : ArtinGalois.PW.Mem Tw i) (π : Form k), Match T gc Tw n i τ π →
    (∀ φ : RamanujanSelberg.G k (2 * n + 1) → ℂ, IsVectorOfMember τ φ → TrK τ φ → RankinSelbergTheory.IsSmoothBoundedCuspidal (tr φ) ∧ RankinSelbergTheory.IsSmoothBoundedCuspidal (trc φ)) ∧
    ∀ φ φ' : RamanujanSelberg.G k (2 * n + 1) → ℂ, IsVectorOfMember τ φ → IsVectorOfMember τ φ' → TrK τ φ → TrK τ φ' → ∀ (t : ℝ) (x : RankinSelbergTheory.G k (2 * n + 1)),
      tr φ (AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI t) * x) * trc φ' (AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI t) * x) = tr φ x * trc φ' x

def B4 : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (N : ℕ) (μ₁ : Measure (AutomorphicRepresentationsGL.G1 k (Fin N)))
    (D₁ : Set (AutomorphicRepresentationsGL.G1 k (Fin N))), 0 < N → μ₁.IsHaarMeasure → SymplecticTransfer.IsSubgroupFundamentalDomain (AutomorphicRepresentationsGL.Γ1 k (Fin N)) D₁ μ₁ →
  ∃ c₂ : ℂ, c₂ ≠ 0 ∧ ∀ φ φ' : RamanujanSelberg.G k N → ℂ, RankinSelbergTheory.IsSmoothBoundedCuspidal (tr φ) → RankinSelbergTheory.IsSmoothBoundedCuspidal (trc φ') →
    (∀ (t : ℝ) (x : RankinSelbergTheory.G k N), tr φ (AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI t) * x) * trc φ' (AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI t) * x) = tr φ x * trc φ' x) →
    peterssonProduct g φ φ' = c₂ * RankinSelbergTheory.RealPlaceExponents₃.pr μ₁ D₁ (tr φ) (trc φ')

def ModelComparison : Prop := B1 ∧ B2 ∧ B4

def B3 : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (N : ℕ) (μ : Measure (RankinSelbergTheory.G k N))
    (DP : Set (RankinSelbergTheory.G k N)), 0 < N → μ.IsHaarMeasure → RankinSelbergTheory.IsRationalFundamentalDomain (N - 1) μ DP →
  ∃ c₁ : ℂ, c₁ ≠ 0 ∧ ∀ (Φ : (Fin N → RamanujanSelberg.Ad k) → ℂ) (Φ' : RankinSelbergTheory.AdelicRowVector k (Fin N) → ℂ) (φ φ' : RamanujanSelberg.G k N → ℂ),
    (∀ x, Φ' (fun j => vA (x j)) = Φ x) → RankinSelbergTheory.RapidDecayWithFourier Φ' → RankinSelbergTheory.IsSmoothBoundedCuspidal (tr φ) → RankinSelbergTheory.IsSmoothBoundedCuspidal (trc φ') →
    ∀ s : ℝ, 1 < s → Fint g Φ φ φ' s = c₁ * RankinSelbergTheory.EqualRankIntegral₂ μ DP (tr φ) (trc φ') Φ' (s : ℂ)

def B5 : Prop := ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∀ κ (Tw : Tower2 k), Tw.N = 2 * n + 1 →
  ∀ S : Sys T Tw n gc g κ O, ArtinGalois.AutomorphicHeckeAnalysis.L12.IsMassFormulaSystem S → ∃ Φi : (Fin (2 * n + 1) → InfiniteAdeleRing k) → ℂ, IsRapidlyDecreasingArch Φi ∧
    ∃ c₃ : ℂ, c₃ ≠ 0 ∧ ∀ L : ℕ, ∃ Φ' : RankinSelbergTheory.AdelicRowVector k (Fin (2 * n + 1)) → ℂ,
      (∀ x, Φ' (fun j => vA (x j)) = LevelSchwartzFunction g n (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) L Φi x) ∧ RankinSelbergTheory.RapidDecayWithFourier Φ' ∧
      (∃ M : ℕ, 0 < M ∧ ∀ j : ℕ, ∃ A : ℝ, RankinSelbergTheory.Bd M (j : ℝ) A Φ' ∧ RankinSelbergTheory.Bd M (j : ℝ) A (RankinSelbergTheory.FT Φ')) ∧
      RankinSelbergTheory.FT Φ' 0 = c₃ * ∏ v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S, locVolD g n v L

def GlobalResidueOfComparison : Prop := ModelComparison → B3 → B5 → GlobalRankinSelbergResidue

end ArtinGalois.AutomorphicHeckeAnalysis.RankinSelbergResidueModel
