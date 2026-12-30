import Gln.ArtinConjecture.GaloisFields.Statements.KTypes.TorusCharacters
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGalois.HarmonicFormComparison
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
def IsTorusProjectionOnContinuous {K : Type} [Field K] [NumberField K] {N : ℕ} (w0 : AutomorphicRepresentationsGL.CP K) (k : Fin N → ℤ)
    (P : (AutomorphicRepresentationsGL.GA K (Fin N) → ℂ) →ₗ[ℂ] (AutomorphicRepresentationsGL.GA K (Fin N) → ℂ)) : Prop :=
  ∀ M : Submodule ℂ (AutomorphicRepresentationsGL.GA K (Fin N) → ℂ), FiniteDimensional ℂ M → (∀ F ∈ M, Continuous F) →
    (∀ t, IsInDiagonalUnitaryTorus t → ∀ F ∈ M, SymplecticTransfer.rt (AutomorphicRepresentationsGL.jC w0 t) F ∈ M) →
    (∀ F ∈ M, P F ∈ M) ∧ (∀ F ∈ M, ∀ t, IsInDiagonalUnitaryTorus t → P (SymplecticTransfer.rt (AutomorphicRepresentationsGL.jC w0 t) F) = chT k t • P F) ∧
    (∀ F ∈ M, (∀ t, IsInDiagonalUnitaryTorus t → SymplecticTransfer.rt (AutomorphicRepresentationsGL.jC w0 t) F = chT k t • F) → P F = F) ∧
    ∀ F ∈ M, ∀ g : AutomorphicRepresentationsGL.GA K (Fin N), (∀ t, IsInDiagonalUnitaryTorus t → g * AutomorphicRepresentationsGL.jC w0 t = AutomorphicRepresentationsGL.jC w0 t * g) → SymplecticTransfer.rt g F ∈ M →
      P (SymplecticTransfer.rt g F) = SymplecticTransfer.rt g (P F)
def TorProjC : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (w0 : AutomorphicRepresentationsGL.CP K) (k : Fin N → ℤ),
  ∃ P, IsTorusProjectionOnContinuous w0 k P
def OnePlaceC : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (Pi : AutomorphicRepresentationsGL.Cusp K (Fin N)) (w0 : AutomorphicRepresentationsGL.CP K)
  (k : Fin N → ℤ) (u : Fin N → ℂ), Pi.Unitary → Pi.parC w0 = Finset.univ.val.map (fun a => (k a, u a)) →
  (∀ a, (u a).re = 0) → ∀ P, IsTorusProjectionOnContinuous w0 k P → ∀ M : Submodule ℂ (AutomorphicRepresentationsGL.GA K (Fin N) → ℂ), FiniteDimensional ℂ M →
  (∀ F ∈ M, F ∈ Pi.fin) → (∀ t ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin N), ∀ F ∈ M, SymplecticTransfer.rt (AutomorphicRepresentationsGL.jC w0 t) F ∈ M) → M ≠ ⊥ → ∃ F ∈ M, P F ≠ 0
def OnePlaceOfC : Prop := UnitaryGroupMaschke → PiLoc → OnePlaceC
def PiInfOfC : Prop := TorProjC → OnePlaceC → PiInf
end ArtinGalois.HarmonicFormComparison
