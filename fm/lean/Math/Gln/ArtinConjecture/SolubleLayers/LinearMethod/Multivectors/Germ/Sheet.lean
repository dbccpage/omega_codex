import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Germ.Jet
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Germ.AbstractRings
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Germ.CentralCharacter
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Germ.Reading
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Germ.ThetaOverconvergent
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Germ.LevelLowering
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Germ.CauchyEstimate
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Germ.OverconvergenceDescent
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Germ.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Construction.Main
noncomputable section
namespace ArtinSoluble.L.Multivectors.Germ
open Filter Topology Loc IsLocalRing Ultra
open Fam hiding Generic decompositionEmbedding₂
variable {p : ℕ} [Fact p.Prime] {B : Base p} [IsIso B] {W : Basic} {L : LimitField p} [B.Over L.toSubgroup] {T T' Λ Λ' R A : Type}
  [CommRing Λ] [IsLocalRing Λ] [IsDomain Λ] [CommRing T] [IsLocalRing T] [IsNoetherianRing T] [PComplete p T] [IsAdicComplete (maximalIdeal T) T]
  [CommRing Λ'] [IsLocalRing Λ'] [IsNoetherianRing Λ'] [PComplete p Λ']
  [NormedCommRing A] [NormedAlgebra (PadicAlgCl p) A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A] [NormedAlgebra (Ultra ℂ_[p]) A]
  [FiniteDimensional (Ultra ℂ_[p]) A] [IsLocalRing A] [NormedAlgebra ℂ_[p] A] [IsScalarTower ℂ_[p] (Ultra ℂ_[p]) A]
  [NormedAlgebra (PadicAlgCl p) (Ultra ℂ_[p])] [IsScalarTower (PadicAlgCl p) ℂ_[p] (Ultra ℂ_[p])] [IsScalarTower (PadicAlgCl p) (Ultra ℂ_[p]) A]
  [NormedCommRing R] [NormedAlgebra (PadicAlgCl p) R] [NormedAlgebra ℂ_[p] R] [IsScalarTower (PadicAlgCl p) ℂ_[p] R]
  [NormOneClass R] [IsUltrametricDist R] [CompleteSpace R] [FiniteDimensional ℂ_[p] R] [IsLocalRing R] [Algebra R A] [IsScalarTower ℂ_[p] R A]
  [Module.Free R A]

variable (W) in
structure IsSheet (X : Z.Family B.toZ L Λ) (P : Set (Λ →+* Ultra ℂ_[p])) (ι : Λ →+* A) (α : B.PrimesAboveP L → Fin W.N → Rˣ) : Prop where
  sub : P ⊆ X.pts
  lims : ∀ x ∈ X.pts, ∃ y : Pt p Λ, y.x = x ∧ IsLim B W L (X.π x) X.S₀ y.C
  patched : ∀ F : Forms B W L Λ, F.pts ⊆ X.pts → F.π = X.π → F.Patched X.S₀
  cover : ∃ (C : Coef p) (r : ℕ) (wt : MvPowerSeries (Fin r) C.WW →+* Λ), IsCover wt P ∧ (∀ w, ι (wt (.C w)) = algebraMap _ A w.1) ∧ ∀ i, IsNilpotent (ι (wt (.X i)))
  unr : ∀ x ∈ X.pts, ∀ᶠ m in NatHyperfilter, ∀ v : QPlace, v.char = p → (X.π x m).Unr v
  euler : ∀ e : B.PrimesAboveP L → ℕ → GQ, IsEmbSeq e → ∀ v i, ∃ (n : ℕ) (a : Λ), n ≠ 0 ∧ ι a = n * algebraMap R A ((∏ j, (1 - Polynomial.C (α v j).1 * .X)).coeff i) ∧
    ∀ x ∈ X.pts, HasLim (fun m => n * ((X.π x m).H B.ι ((e v m)⁻¹ • B.v₀)).coeff i) (x a)

end ArtinSoluble.L.Multivectors.Germ
