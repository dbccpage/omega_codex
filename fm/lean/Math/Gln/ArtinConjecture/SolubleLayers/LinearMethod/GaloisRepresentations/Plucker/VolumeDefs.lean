import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Plucker.Vector
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.GaloisNumbers.Defs
noncomputable section
namespace ArtinSoluble.L.Rep
open Matrix Point
variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {A R R' ν κ : Type} [CommRing A] [CommRing R] [CommRing R'] [Algebra A R]
  [Fintype ν] [DecidableEq ν] [Fintype κ] [DecidableEq κ] {T Z : Set (Place p)}

def GModel.detAt {W : MatRep K.toSubgroup ν R} (M : GModel A W T Z κ) (f : R →+* R') (c : κ → Chain K R' ν) : R' :=
  (fromRows (M.B.map f) (.of fun k => (c k).sum fun g a => a ᵥ* (M.u (M.z, g • M.z)).map f)).det

def IsVolume (W : MatRep K.toSubgroup ν A) (c : κ → Chain K R ν) : Prop :=
  ∀ (O : Type) [CommRing O] [IsLocalRing O] [Algebra A O], HasNoResidualInvariantsAboveP A (W.base O) → ∃ e : κ → Chain K O ν, Indep A (W.base O) e ∧
    ∀ (k : Type) [CommRing k] [Algebra A k] (f : O →ₐ[A] k) (x : R →ₐ[A] k), ∃ a : Matrix κ κ k, a.det = 1 ∧
      ∀ T, ∀ h ∈ (W.base k).cocycles A T, ∀ i, ev ((c i).map x.toRingHom) h = ∑ j, a i j * ev ((e j).map f.toRingHom) h

end ArtinSoluble.L.Rep
