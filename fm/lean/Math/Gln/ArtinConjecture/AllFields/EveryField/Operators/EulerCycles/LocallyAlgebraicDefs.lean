import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.Defs
import Gln.ArtinConjecture.AllFields.EveryField.Operators.MatrixCocycleDefs
noncomputable section
open scoped Classical PowerSeries
open Matrix Filter Topology Function IsLocalRing
namespace ArtinAllFields.EF.Op.EulerCycleRatio
open Ch ArtinAllFields.Cx
open ArtinSoluble.L.Loc (Curve Model Z2 Weight IsCc ext0 algHom)
open ArtinSoluble.L.Op (Quad Idx AllEmbeddings)
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} {K : IntermediateField ℚ ArtinSoluble.Qb} [NumberField K] [Algebra k K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → ArtinSoluble.L.PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} {N : ℕ} (𝔰 : Stage Q K F)
  {R : Type} [CommRing R] (S : Set (Pl K)) (𝒱 : Weight N) (w : AllEmbeddings 𝒦 → ℤ)

def mc (v : P) (C : 𝒱.End (𝒦 v) ℂ_[p]) (g : GL (Fin N) (𝒦 v)) : ℂ_[p] := (C * 𝒱.loc (algHom (w ⟨v, ·⟩)) g⁻¹).trace

def wildPlacesProduct (f : ∀ v, GL (Fin N) (𝒦 v) → R) (y : Mat K N N) : R := ∏ v, ext0 (f v) (y.map (𝔰.X.π v))

def auxiliaryInstance : Set (Mat K N N → ℂ_[p]) := .range fun C : ∀ v, 𝒱.End (𝒦 v) ℂ_[p] => wildPlacesProduct 𝔰 fun v => mc 𝒱 w v (C v)

abbrev alg : Submodule ℂ_[p] (Mat K N N → ℂ_[p]) := locs S (auxiliaryInstance 𝔰 𝒱 w)

def sliceTimesWildFunctions (Y : Set (Mat K N N)) (f : ∀ v, GL (Fin N) (𝒦 v) → R) : Mat K N N → R := {y | idem (wild p K)ᶜ • (y - 1) + 1 ∈ Y}.indicator (wildPlacesProduct 𝔰 f)

def IsVal (r : List (MatrixSiteVertex k K N)) (T : (Mat K N N → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]) : Prop :=
  ∀ Y, Kron.IsTest (invOn N S) Y → ∀ Φ : ∀ v, GL (Fin N) (𝒦 v) → 𝒱.End (𝒦 v) ℂ_[p], (∀ v, IsCc (Φ v)) →
    HasSum (fun α => (𝔰.J N r Y α : ℂ_[p]) * ∏ v, ArtinSoluble.L.Vec.tf (F v) 𝒱 𝔰.s (algHom (w ⟨v, ·⟩)) (Φ v) (poleAt v α))
      (T (sliceTimesWildFunctions 𝔰 Y fun v g => mc 𝒱 w v (Φ v g) g))

structure IsCriticalRigidDominant (s : Bool) : Prop where
  crit : ∀ σ i, 1 ≤ 𝒱.wt i + w σ ↔ ArtinSoluble.L.side σ.2 = s
  big : ∀ σ σ' i i', ArtinSoluble.L.side σ.2 = s → 10 * N ^ 2 * (1 - (𝒱.wt i' + w σ')) ≤ 𝒱.wt i + w σ

end ArtinAllFields.EF.Op.EulerCycleRatio
