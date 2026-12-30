import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZero.OpenSubgroupDefs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.SectionStatements

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

structure Base where
  H0 : Subgroup (padicInertiaSubgroup p)
  F : Type
  [iG : Group F]
  [iT : TopologicalSpace F]
  [iTG : IsTopologicalGroup F]
  [iC : CompactSpace F]
  [iH : T2Space F]
  [iD : TotallyDisconnectedSpace F]
  ρ : H0 →* MulAut F
  g : ℕ
  α : Fin g → (⊤ : Subgroup F)
  β : Fin g → (⊤ : Subgroup F)
  hyp : GalHypS p H0 F ρ ∧ SurfSys p ⊤ g α β ∧ AbsoluteGrothendieck.InertiaProjectiveLifting.ActsOnFormByCyclotomicChar p ρ α β
  w01 : OnlyWeightsZeroOne p ρ

attribute [instance] Base.iG Base.iT Base.iTG Base.iC Base.iH Base.iD

variable {p}
abbrev Base.n (_ : Base p) : ℕ := 0
def Base.x (X : Base p) : Fin X.n → X.F := Fin.elim0

structure Arith (X : Base p) where
  G1 : Subgroup (padicAbsGaloisGroup p)
  G1_open : IsOpen (G1 : Set (padicAbsGaloisGroup p))
  ρ1 : G1 →* MulAut X.F
  cont : Continuous fun q : G1 × X.F => ρ1 q.1 q.2
  mem : ∀ τ : padicInertiaSubgroup p, τ ∈ X.H0 ↔ (τ : padicAbsGaloisGroup p) ∈ G1
  res : ∀ (τ : X.H0) (σ : G1), (σ : padicAbsGaloisGroup p) = ((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) → ρ1 σ = X.ρ τ
  marked : ∀ (σ : G1) (l l' : X.F → ℤ_[p]), IsHom p ⊤ l → IsHom p ⊤ l' →
    AbsoluteGrothendieck.SecondMomentModules.om p X.α X.β (fun z => l (ρ1 σ z)) (fun z => l' (ρ1 σ z)) =
      ((padicCyclotomicChar (σ : padicAbsGaloisGroup p) : ℤ_[p]ˣ) : ℤ_[p]) * AbsoluteGrothendieck.SecondMomentModules.om p X.α X.β l l'
  ht : AbsoluteGrothendieck.L0.HasHodgeTateHomology ρ1

end
end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0
