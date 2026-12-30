import Gln.ArtinConjecture.GaloisFields.Families.UnramifiedDescent.Statement
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ToralBaseChange.CuspidalChain
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.QuadraticDescent.UnramifiedDescent
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.WeakBaseChange.StrongMultiplicityOne
import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryFamilies.Recognition
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicTowerBaseChange.CyclicStep
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicTowerBaseChange.ToralExactness
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DescentBaseChange.PrimeDegreeSteps
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.all false
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.CyclicDescentUnramified
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal Ine)
open LocalCorrespondence (lf)

theorem galois_step_stable {K1 K2 : Fld} (h : K1 ≤ K2)
    (hg : letI := (IntermediateField.inclusion h).toRingHom.toAlgebra; IsGalois K1 K2) :
    ∀ g ∈ Gal K1, ∀ x ∈ K2, g x ∈ K2 := by
  letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
  haveI : IsScalarTower K1 K2 Qb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let E : IntermediateField K1 Qb := IntermediateField.extendScalars h
  haveI : Normal K1 K2 := hg.to_normal
  haveI : Normal K1 E := Normal.of_algEquiv (AlgEquiv.ofRingEquiv (f := (RingEquiv.refl _ : K2 ≃+* E)) fun _ => rfl)
  intro g hg' x hx
  let σ : Qb ≃ₐ[K1] Qb :=
    { (g : Qb ≃ₐ[ℚ] Qb) with
      commutes' := fun a => (IntermediateField.mem_fixingSubgroup_iff K1 g).1 hg' a a.2 }
  have hr := AlgHom.fieldRange_of_normal (E := E) ((σ : Qb →ₐ[K1] Qb).comp E.val)
  have : σ x ∈ ((σ : Qb →ₐ[K1] Qb).comp E.val).fieldRange := ⟨⟨x, hx⟩, rfl⟩
  rw [hr] at this
  exact this

theorem primeTower_of_cyclic_prime_pow {p : ℕ} (hp : p.Prime) : ∀ (k : ℕ) {K K' : Fld} [NumberField K], ArtinGalois.Data.CycExt (p ^ k) K K' →
    ArtinGaloisProofs.CyclicTowerPrimeRefinement.IsPrimeDegreeGaloisTower K K'
  | 0, K, K', _, hc => by
    haveI := ArtinGaloisProofs.F8T_tower.numberField_of hc.2.1
    obtain rfl := ArtinGaloisProofs.DescendedBaseChange.cyc_one (by simpa using hc)
    exact Relation.ReflTransGen.refl
  | k + 1, K, K', _, hc => by
    rw [pow_succ'] at hc
    obtain ⟨A1, h1, h2⟩ := ArtinGaloisProofs.F8T_tower.cyc_split hp.pos (pow_pos hp.pos k) hc
    haveI := ArtinGaloisProofs.F8T_tower.numberField_of h1.2.1
    have hs : ArtinGaloisProofs.CyclicTowerPrimeRefinement.IsPrimeDegreeGaloisStep₂ K A1 := by
      obtain ⟨fd, gal, fr⟩ := ArtinGaloisProofs.F8T_tower.step_gal h1
      exact ⟨h1.1, fd, gal, by rw [fr]; exact hp⟩
    exact Relation.ReflTransGen.head hs (primeTower_of_cyclic_prime_pow hp k h2)

end ArtinGaloisProofs.CyclicDescentUnramified
