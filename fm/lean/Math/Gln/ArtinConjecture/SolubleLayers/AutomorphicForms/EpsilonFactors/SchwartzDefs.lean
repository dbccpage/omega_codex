import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.SobolevRegularity
noncomputable section
namespace ArtinSoluble.X.L7
open NumberField MeasureTheory Filter Topology
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicHeckeAnalysis.L8
open scoped Classical

open ArtinGalois.AutomorphicHeckeAnalysis.Sv
structure IsSchwartzSlice {k : Fld} [NumberField k] [IsCMField k] {r : ℕ} (K : ℝ) (j : ℕ) (Sg : Finset (RamanujanSelberg.Pl k)) (F : RamanujanSelberg.G k r → ℂ) : Prop where
  sm : ∀ d : List (LieAlgebraBasisIndex k r), d.length ≤ j → Continuous (der d F) ∧ (d.length < j → ∀ (a : LieAlgebraBasisIndex k r) (x : RamanujanSelberg.G k r),
    DifferentiableAt ℝ (fun s : ℝ => der d F (x * complexPlaceInclusion₂ a.1 (Matrix.isUnit_exp ((s : ℂ) • a.X)).unit)) 0)
  dec : ∃ C : ℝ, ∀ d : List (LieAlgebraBasisIndex k r), d.length ≤ j → ∀ a, ‖der d F a‖ ≤ C * SliceArchWeight K a
  supp : ∃ R : ℕ, 0 < R ∧ ∀ a, F a ≠ 0 → a ∈ SliceBoundedDenominatorSet R
  lev : ∃ L : ℕ, 0 < L ∧ ArtinGalois.AdelicMeasuresSpectralDensities.Lev L F
  sph : ∀ v ∉ Sg, ∀ x ∈ RamanujanSelberg.KO v r, ∀ a, F (a * RamanujanSelberg.finitePlaceEmbedding v x) = F a
  unit : ∀ v ∉ Sg, ∀ a, F a ≠ 0 → cpt v a ∈ RamanujanSelberg.KO v r
end ArtinSoluble.X.L7
