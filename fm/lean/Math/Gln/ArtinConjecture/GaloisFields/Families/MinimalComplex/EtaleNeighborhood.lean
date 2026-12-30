import Gln.ArtinConjecture.GaloisFields.Families.MinimalComplex.HomotopyIdempotent
set_option autoImplicit false
open Matrix
noncomputable section
namespace ArtinGaloisProofs.EigenspaceDimensionSpreading
open ArtinGalois.Fam

structure PointedEtaleNeighborhood {A : Type} [CommRing A] {K : Type} [Field K] (ρ0 : A →+* K) where
  T : Type
  [cr : CommRing T]
  [alg : Algebra A T]
  [et : Algebra.Etale A T]
  ρ : T →+* K
  hρ : ρ.comp (algebraMap A T) = ρ0
attribute [instance] PointedEtaleNeighborhood.cr PointedEtaleNeighborhood.alg PointedEtaleNeighborhood.et

variable {A : Type} [CommRing A] {K : Type} [Field K] {ρ0 : A →+* K}

def PointedEtaleNeighborhood.comp (N : PointedEtaleNeighborhood ρ0) (M : PointedEtaleNeighborhood N.ρ) : PointedEtaleNeighborhood ρ0 :=
  letI ia : Algebra A M.T := ((algebraMap N.T M.T).comp (algebraMap A N.T)).toAlgebra
  haveI : IsScalarTower A N.T M.T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  { T := M.T, alg := ia, et := Algebra.Etale.comp A N.T M.T, ρ := M.ρ,
    hρ := by
      show M.ρ.comp ((algebraMap N.T M.T).comp (algebraMap A N.T)) = ρ0
      rw [← RingHom.comp_assoc, M.hρ, N.hρ] }

theorem PointedEtaleNeighborhood.comp_alg (N : PointedEtaleNeighborhood ρ0) (M : PointedEtaleNeighborhood N.ρ) :
    algebraMap A (N.comp M).T = (algebraMap N.T M.T).comp (algebraMap A N.T) := rfl

def PointedEtaleNeighborhood.away (u : A) (hu : ρ0 u ≠ 0) : PointedEtaleNeighborhood ρ0 where
  T := Localization.Away u
  ρ := IsLocalization.Away.lift u (g := ρ0) (isUnit_iff_ne_zero.mpr hu)
  hρ := IsLocalization.Away.lift_comp u _

theorem PointedEtaleNeighborhood.away_unit (u : A) (hu : ρ0 u ≠ 0) : IsUnit (algebraMap A (PointedEtaleNeighborhood.away u hu).T u) :=
  IsLocalization.Away.algebraMap_isUnit (S := Localization.Away u) u

theorem PointedEtaleNeighborhood.ofEx {P : ∀ (A' : Type) [CommRing A'] [Algebra A A'], (A' →+* K) → Prop}
    (h : ∃ (A' : Type) (_ : CommRing A') (_ : Algebra A A') (_ : Algebra.Etale A A') (ρ : A' →+* K),
      ρ.comp (algebraMap A A') = ρ0 ∧ P A' ρ) : ∃ N : PointedEtaleNeighborhood ρ0, P N.T N.ρ := by
  obtain ⟨A', i1, i2, i3, ρ, h1, h2⟩ := h
  exact ⟨{ T := A', ρ := ρ, hρ := h1 }, h2⟩

end ArtinGaloisProofs.EigenspaceDimensionSpreading
