import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicBaseChange.SatakeParameters
import Gln.ArtinConjecture.GaloisFields.Assembly.BaseChange.FieldTowers
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicDescent.PlacesAbove
set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField IntermediateField
noncomputable section
namespace ArtinGaloisProofs.CyclicTowerBaseChangeForm
open DworkFamily.St (Fld Qb Gal AbsGaloisRat)


theorem gal_comm {F' F'' : Fld} {e : ℕ} (hc : ArtinGalois.Data.CycExt e F' F'') :
    letI := ArtinGalois.alg hc.1
    ∀ a b : Gal(F''/F'), a * b = b * a := by
  letI := ArtinGalois.alg hc.1
  haveI : IsScalarTower F' F'' Qb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsAlgClosure F' Qb := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) F'⟩
  haveI : Normal F' Qb := IsAlgClosure.normal F' Qb
  obtain ⟨σ, -, hσ⟩ := hc.2.2.2.2
  have key : ∀ τ : Gal(F''/F'), ∃ m : ℕ, ∀ x : F'', ((τ x : F'') : Qb) = (σ ^ m) (x : Qb) := by
    intro τ
    let g : AbsGaloisRat := (τ.liftNormal Qb).restrictScalars ℚ
    have hg : g ∈ Gal F' := (mem_fixingSubgroup_iff _ _).2 fun z hz => (τ.liftNormal Qb).commutes ⟨z, hz⟩
    obtain ⟨m, hm⟩ := hσ g hg
    refine ⟨m, fun x => ?_⟩
    rw [← hm x x.2]
    exact (AlgEquiv.liftNormal_commutes τ Qb x).symm
  intro a b
  obtain ⟨ma, ha⟩ := key a
  obtain ⟨mb, hb⟩ := key b
  ext x
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, ha, hb, hb, ha, ← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply,
    ← pow_add, ← pow_add, add_comm]

theorem cyc_tower {F' F'' : Fld} [NumberField F'] [NumberField F''] {e : ℕ} (hc : ArtinGalois.Data.CycExt e F' F'') :
    letI := ArtinGalois.alg hc.1
    SolubleTowers.IsTower F' F'' := by
  letI := ArtinGalois.alg hc.1
  haveI := ArtinGaloisProofs.F8B_loc.scalarTower hc.1
  haveI : IsGalois F' F'' := ArtinGaloisProofs.F8B_loc.isGalois_of_stable hc.1 hc.2.2.2.1
  haveI : FiniteDimensional F' F'' := Module.Finite.of_restrictScalars_finite ℚ F' F''
  exact ArtinGaloisProofs.e_towers.tower (F := F') (K := F'') (L := F'')
    (Or.inr ⟨Group.isSolvable_of_comm (gal_comm hc), fun x => ⟨x, rfl⟩⟩)

end ArtinGaloisProofs.CyclicTowerBaseChangeForm
