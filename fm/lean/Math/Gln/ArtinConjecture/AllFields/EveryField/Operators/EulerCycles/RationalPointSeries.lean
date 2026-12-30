import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.LocallyAlgebraicSpan
import Gln.ArtinConjecture.AllFields.EveryField.Operators.ThetaDefs
import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.GaussianSeries.Main
noncomputable section
open scoped Classical PowerSeries
open Matrix Filter Topology Function IsLocalRing
namespace ArtinAllFields.EF.Op.EulerCycleRatio
open Ch ArtinAllFields.Cx
open ArtinSoluble.L.Loc (Curve Model Z2 Weight IsCc ext0 algHom)
open ArtinSoluble.L.Op (Quad Idx AllEmbeddings)
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} {K : IntermediateField ℚ ArtinSoluble.Qb} [NumberField K] [Algebra k K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → ArtinSoluble.L.PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} {N : ℕ} (𝔰 : Stage Q K F)
  [NeZero N] {S : Set (Pl K)} {𝒱 : Weight N} {w : AllEmbeddings 𝒦 → ℤ}

theorem exists_series (hS : 𝔰.IsModulus S) (lop : IsCriticalRigidDominant 𝒱 w 𝔰.s) : ∃ G β : List (MatrixSiteVertex k K N) → (Mat K N N → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p],
    IsCo S (alg 𝔰 S 𝒱 w) (fun _ => G) ∧ IsCo S (alg 𝔰 S 𝒱 w) (fun _ => β) ∧ (∀ r, ∀ h ∈ alg 𝔰 S 𝒱 w, cob (G · h) r = 0) ∧
      ∀ r, IsSeries S (wild (p * 𝔰.j) K) (alg 𝔰 S 𝒱 w) Q.ι (G r) ∧ IsVal 𝔰 S 𝒱 w r (G r + cob β r) := GaussianSeries₂.main hS lop

end ArtinAllFields.EF.Op.EulerCycleRatio
