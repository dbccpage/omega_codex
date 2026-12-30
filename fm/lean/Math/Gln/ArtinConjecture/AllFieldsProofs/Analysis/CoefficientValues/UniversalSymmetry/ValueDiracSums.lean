import Gln.ArtinConjecture.AllFieldsProofs.Analysis.CoefficientValues.UniversalSymmetry.DiracDefs
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.CoefficientValues.UniversalSymmetry.DiracValueUniformLimit
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Polynomial
namespace ArtinAllFieldsProofs.AnalyticCoefficientValues.SymU_Core
open ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
open ArtinSoluble.C.Rec (Pole)
open _root_.ArtinAllFields.EF.Op (mu HasAdicSumModPowers)

variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] {F : Model 𝔈 K}
  {G Λ A : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {S : Vec.Site K E}
  [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ] [PComplete p Λ] [Algebra (Z2 p) Λ]
  [NormedCommRing A] [NormedAlgebra ℂ_[p] A]
  [CompleteSpace A] [IsUltrametricDist A] {ι : Λ →+* A} [HasQuad K]
  [Algebra (NormalClosureIntegers K)[X] Λ] [IsScalarTower (Z2 p) (NormalClosureIntegers K)[X] Λ] [IsAddTorsionFree Λ] {P : Par N}

theorem val_dirac (hS : S.IsUniv) {h a : ℕ} (H : P.Holds F h a) :
    ∀ᶠ y in farOn ℂ_[p] 𝔈 S P.s P.big, ∀ α β, ∃ d : ℕ → (GL (Fin N) K × GL (Fin N) K →₀ ℂ_[p]),
      (∀ ε > (0 : ℝ), ∃ n₀, ∀ n ≥ n₀, ∀ Ω : GL (Fin N) K × GL (Fin N) K → NormalClosureIntegers K, IsHolder F h a Ω →
        ‖((d n).sum fun k z => z * algebraMap _ ℂ_[p] (Ω k)) -
          E.val (algebraMap (NormalClosureIntegers K) ℂ_[p]) (mu₂ F S P.s (algebraMap _ (E.𝔸 (NormalClosureIntegers K)) ∘ Ω) α β) y.2‖ ≤ ε) ∧
      ∃ C : ℝ, ∀ n, ∀ Ω : GL (Fin N) K × GL (Fin N) K → NormalClosureIntegers K, IsHolder F h a Ω →
        ‖(d n).sum fun k z => z * algebraMap _ ℂ_[p] (Ω k)‖ ≤ C :=
  ValDirac.exists_dirac F S P.s P.big hS h a

end ArtinAllFieldsProofs.AnalyticCoefficientValues.SymU_Core
