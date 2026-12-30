import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicBaseChange.PlacesBelow
import Gln.ArtinConjecture.GaloisFields.Assembly.BaseChange.FieldTowers
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanExtensions.CentralCharacter
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
namespace ArtinGaloisProofs.F8B_loc
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal)

section
variable {K K' : Fld} [NumberField K] [NumberField K'] (h : K ≤ K')

theorem isGalois_of_stable (hc : ∀ g ∈ Gal K, ∀ x ∈ K', g x ∈ K') :
    letI := alg h
    IsGalois K K' := by
  letI := alg h
  let E : IntermediateField K Qb := IntermediateField.extendScalars h
  haveI : IsAlgClosure K Qb := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) K⟩
  haveI : Normal K Qb := IsAlgClosure.normal K Qb
  have hn : Normal K E := by
    rw [IntermediateField.normal_iff_forall_map_le]
    intro σ y hy
    obtain ⟨x, hx, rfl⟩ := hy
    have hb : Function.Bijective (σ.restrictScalars ℚ) := Algebra.IsAlgebraic.algHom_bijective σ
    let g : AbsGaloisRat := AlgEquiv.ofBijective (σ.restrictScalars ℚ) hb
    have hg : g ∈ Gal K := by
      rw [DworkFamily.St.Gal, IntermediateField.mem_fixingSubgroup_iff]
      intro z hz
      exact σ.commutes (⟨z, hz⟩ : K)
    exact hc g hg x hx
  haveI : IsGalois K E := ⟨⟩
  let e : E ≃ₐ[K] K' :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩
      invFun := fun x ↦ ⟨x.1, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }
  exact IsGalois.of_algEquiv e

theorem scalarTower :
    letI := alg h
    IsScalarTower ℚ K K' := by
  letI := alg h
  exact IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)

theorem finrank_eq {l : ℕ} (hd : Module.finrank ℚ K' = l * Module.finrank ℚ K) :
    letI := alg h
    Module.finrank K K' = l := by
  letI := alg h
  haveI := scalarTower h
  have e := Module.finrank_mul_finrank ℚ K K'
  have hp := Nat.pos_of_ne_zero (Module.finrank_pos (R := ℚ) (M := K)).ne'
  rw [hd] at e
  have : Module.finrank ℚ K * Module.finrank K K' = Module.finrank ℚ K * l := by rw [e, mul_comm]
  exact Nat.eq_of_mul_eq_mul_left hp this

theorem isTower {l : ℕ} (hl : l.Prime) (hc : ArtinGalois.Data.CycExt l K K') :
    letI := alg h
    SolubleTowers.IsTower K K' := by
  letI := alg h
  haveI := scalarTower h
  haveI : IsGalois K K' := isGalois_of_stable h hc.2.2.2.1
  haveI : FiniteDimensional K K' := Module.Finite.of_restrictScalars_finite ℚ K K'
  haveI : Fact l.Prime := ⟨hl⟩
  have hcard : Nat.card (K' ≃ₐ[K] K') = l ^ 1 := by
    rw [IsGalois.card_aut_eq_finrank, finrank_eq h hc.2.2.1, pow_one]
  have hpg : IsPGroup l (K' ≃ₐ[K] K') := IsPGroup.of_card hcard
  exact ArtinGaloisProofs.e_towers.tower (F := K) (K := K') (L := K') (Or.inl hpg.isNilpotent)

theorem c6 [IsTotallyComplex K] {l : ℕ} (hl : l.Prime) (hc : ArtinGalois.Data.CycExt l K K') :
    letI := alg h
    RamanujanSelberg.BaseChangeExists K K' := by
  letI := alg h
  exact ((CyclicBaseChange.baseChangeC K K').1 (isTower h hl hc)).2
end

end ArtinGaloisProofs.F8B_loc
