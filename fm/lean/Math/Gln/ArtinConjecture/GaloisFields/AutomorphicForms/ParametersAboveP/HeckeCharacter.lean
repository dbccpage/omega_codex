import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ParametersAboveP.Statement
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DescentBaseChange.InducedRepresentation
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.UnitImage.TotallyComplexComposite
import Gln.ArtinConjecture.GaloisFields.NumberFields.TotallyRealTower.AllLayers
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TwistedCMHeckeCharacter
open DworkFamily.St (Fld Qb AbsGaloisRat Gal)
open ArtinGalois.Fam
variable {B : Base} {D : Datum B} (A : F0 D)

theorem le_Mt_of_gal_subset {X : Fld} (h : ∀ g ∈ Gal A.Mt, g ∈ Gal X) : X ≤ A.Mt := by
  intro x hx
  rw [← InfiniteGalois.fixedField_fixingSubgroup A.Mt, IntermediateField.mem_fixedField_iff]
  exact fun g hg => (mem_fixingSubgroup_iff _).1 (h g hg) x hx

theorem isTotallyReal_sup_of_numberField [NumberField ↥(D.F ⊔ A.M : Fld)] : IsTotallyReal ↥(D.F ⊔ A.M : Fld) := by
  refine ArtinGaloisProofs.b1_b21.totReal_iff' _ fun c hc x hx => A.real c hc x ?_
  exact sup_le (le_Mt_of_gal_subset A fun g hg => ((A.hMt g).1 hg).1) (ArtinGaloisProofs.InertiaFiniteIndex.field_le_extendedField A) hx

theorem finiteDimensional_F_sup_M : FiniteDimensional ℚ ↥(D.F ⊔ A.M : Fld) := by
  have := ArtinGaloisProofs.InertiaFiniteIndex.fd_M A
  infer_instance

theorem le_G : (D.F ⊔ A.M : Fld) ≤ D.kF ⊔ A.M := sup_le_sup_right ArtinGaloisProofs.DescendedBaseChange.F_le_kF _

theorem finrank_G : Module.finrank ℚ ↥(D.kF ⊔ A.M : Fld) ≤ 2 * Module.finrank ℚ ↥(D.F ⊔ A.M : Fld) := by
  have e : (D.kF ⊔ A.M : Fld) = B.E ⊔ (D.F ⊔ A.M) := by
    unfold Datum.kF
    exact sup_assoc _ _ _
  rw [e]
  have h := IntermediateField.finrank_sup_le B.E (D.F ⊔ A.M : Fld)
  rwa [B.dE] at h

theorem cm_G [NumberField ↥(D.kF ⊔ A.M : Fld)] : IsCMField ↥(D.kF ⊔ A.M : Fld) := by
  have := finiteDimensional_F_sup_M A
  have : NumberField ↥(D.F ⊔ A.M : Fld) := ⟨⟩
  have := isTotallyReal_sup_of_numberField A
  have := ArtinGaloisProofs.InertiaFiniteIndex.isTotallyComplex_sup A
  let i := IntermediateField.inclusion (le_G A)
  let _ : Algebra ↥(D.F ⊔ A.M : Fld) ↥(D.kF ⊔ A.M : Fld) := i.toRingHom.toAlgebra
  have : IsScalarTower ℚ ↥(D.F ⊔ A.M : Fld) ↥(D.kF ⊔ A.M : Fld) :=
    IsScalarTower.of_algebraMap_eq fun q => (i.commutes q).symm
  have : Algebra.IsQuadraticExtension ↥(D.F ⊔ A.M : Fld) ↥(D.kF ⊔ A.M : Fld) := by
    have : Module.Free ↥(D.F ⊔ A.M : Fld) ↥(D.kF ⊔ A.M : Fld) := Module.Free.of_divisionRing _ _
    refine ⟨?_⟩
    have hm := Module.finrank_mul_finrank ℚ ↥(D.F ⊔ A.M : Fld) ↥(D.kF ⊔ A.M : Fld)
    have h2 := finrank_G A
    have hp : 0 < Module.finrank ℚ ↥(D.F ⊔ A.M : Fld) := Module.finrank_pos
    have : FiniteDimensional ↥(D.F ⊔ A.M : Fld) ↥(D.kF ⊔ A.M : Fld) := Module.Finite.of_restrictScalars_finite ℚ _ _
    have hq : 0 < Module.finrank ↥(D.F ⊔ A.M : Fld) ↥(D.kF ⊔ A.M : Fld) := Module.finrank_pos
    rcases (show Module.finrank ↥(D.F ⊔ A.M : Fld) ↥(D.kF ⊔ A.M : Fld) = 1 ∨
        Module.finrank ↥(D.F ⊔ A.M : Fld) ↥(D.kF ⊔ A.M : Fld) = 2 by
      rcases Nat.lt_or_ge 2 (Module.finrank ↥(D.F ⊔ A.M : Fld) ↥(D.kF ⊔ A.M : Fld)) with h | h
      · nlinarith
      · omega) with h | h
    · exfalso
      rw [h, mul_one] at hm
      have e : (D.F ⊔ A.M : Fld) = D.kF ⊔ A.M := IntermediateField.eq_of_le_of_finrank_eq (le_G A) hm
      let v : InfinitePlace ↥(D.kF ⊔ A.M : Fld) := Classical.arbitrary _
      have := IsTotallyReal.ofRingEquiv (F := ↥(D.F ⊔ A.M : Fld)) (IntermediateField.equivOfEq e).toRingEquiv
      exact InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex v) (IsTotallyReal.isReal v)
    · exact h
  exact IsCMField.ofCMExtension ↥(D.F ⊔ A.M : Fld) _

end ArtinGaloisProofs.TwistedCMHeckeCharacter

open ArtinGalois.Fam in
theorem ArtinGalois.Fam.DescentLocalUnramified.hkL_holds : ArtinGalois.Fam.DescentLocalUnramified.HkL := by
  intro _ _ _ hI _ hW B D A η hη _ _
  obtain ⟨k, hk1, hk2, -, -⟩ := hW B D A η hη
  have := ArtinGaloisProofs.InertiaFiniteIndex.nf_G A
  have := ArtinGaloisProofs.TwistedCMHeckeCharacter.cm_G A
  obtain ⟨χ, h, hb, -⟩ := hI.hecke.1 B (D.kF ⊔ A.M) (A.psiEta η) k
    (ArtinGaloisProofs.DescendedBaseChange.rep_psiEta A hη) hk1 hk2
  exact ⟨inferInstance, χ, h, hb⟩
