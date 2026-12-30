import Gln.ArtinConjecture.GaloisFields.Families.AxisInduction.Statements
import Gln.ArtinConjecture.GaloisFields.Families.BlockPolynomials.DegreeOnePlaces
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DihedralDescent.PlacesAndFrobenius
set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.InductionAtP
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob Rep)
open LocalCorrespondence (lf)
open ArtinGalois.Fam

theorem algebraMap_integers_tower {E1 E2 : Fld} (hle : E1 ≤ E2) (y : 𝓞 E1) :
    letI : Algebra E1 E2 := (IntermediateField.inclusion hle).toRingHom.toAlgebra
    algebraMap (𝓞 E2) Zb (algebraMap (𝓞 E1) (𝓞 E2) y) = algebraMap (𝓞 E1) Zb y :=
  RingOfIntegers.ext rfl

theorem splDeg : ArtinGalois.Fam.InductionAtP.SplDeg := by
  intro B D A E1 E2 _ _ hle hF hK z hz
  letI : Algebra E1 E2 := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  obtain ⟨P, hP, hPz⟩ := ArtinGaloisProofs.DescentsExistUnique.exists_lies z
  have hpP : (B.p : Zb) ∈ P := by
    have : (B.p : 𝓞 E2) ∈ P.under (𝓞 E2) := by rw [hPz]; exact hz
    rwa [Ideal.mem_comap, map_natCast] at this
  have hspl : DworkFamily.St.DecompositionGroupAt P ⊓ Gal E1 ≤ Gal E2 := fun g hg =>
    IntermediateField.fixingSubgroup_antitone hK
      (A.spl P ⟨hP, hpP⟩ ⟨hg.1, IntermediateField.fixingSubgroup_antitone hF hg.2⟩)
  have := hP
  haveI : IsScalarTower E1 E2 Qb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  constructor
  · rw [← hPz, WeilDeligneTheory.ram_eq, CharactersWithLocalConditions.galoisFixingSubgroupOfAlgebra_eq_gal, CharactersWithLocalConditions.galoisFixingSubgroupOfAlgebra_eq_gal]
    exact Subgroup.relIndex_eq_one.2 (le_trans (inf_le_inf_right _ fun g hg => Ideal.inertia_le_stabilizer P hg) hspl)
  · set v : RamanujanSelberg.Pl E1 := z.under (𝓞 E1) with hv
    have := z.isMaximal
    have := v.isMaximal
    haveI : z.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
    have hne : P.under (𝓞 E1) ≠ ⊥ := by
      intro h0
      have h1 : (B.p : 𝓞 E1) ∈ P.under (𝓞 E1) := by
        rw [Ideal.mem_comap, map_natCast]; exact hpP
      rw [h0, Ideal.mem_bot] at h1
      exact (Nat.cast_ne_zero.2 (B.fp.out.ne_zero)) h1
    have hsurj : Function.Surjective (algebraMap (𝓞 E1 ⧸ v.asIdeal) (𝓞 E2 ⧸ z.asIdeal)) := by
      intro t
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective t
      obtain ⟨y, hy⟩ := ArtinGaloisProofs.NebentypusDeterminant.res_exists E1 E2 P hne hspl a
      refine ⟨Ideal.Quotient.mk _ y, ?_⟩
      show Ideal.Quotient.mk z.asIdeal (algebraMap (𝓞 E1) (𝓞 E2) y) = _
      rw [eq_comm, Ideal.Quotient.eq, ← hPz, Ideal.mem_comap, map_sub, algebraMap_integers_tower hle]
      exact hy
    rw [Ideal.inertiaDeg_eq_of_isMaximal v.asIdeal z.asIdeal]
    refine le_antisymm ?_ Module.finrank_pos
    refine (finrank_le_one (1 : 𝓞 E2 ⧸ z.asIdeal) fun t => ?_)
    obtain ⟨s, hs⟩ := hsurj t
    exact ⟨s, by rw [Algebra.smul_def, mul_one, hs]⟩

end ArtinGaloisProofs.InductionAtP
