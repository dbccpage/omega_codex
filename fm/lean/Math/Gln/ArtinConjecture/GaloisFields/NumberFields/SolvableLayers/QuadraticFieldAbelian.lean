import Gln.ArtinConjecture.GaloisFields.NumberFields.SolvableLayers.SplitPrimes
import Gln.ArtinConjecture.GaloisFields.NumberFields.SolvableLayers.TotallyReal

set_option autoImplicit false
open NumberField IsDedekindDomain
open ArtinGalois.Data DworkFamily.St
noncomputable section
set_option linter.style.haveILetI false
namespace ArtinGaloisProofs.SolvableLayerTower
open ArtinGaloisProofs.DataTransportSubfield

theorem sq_spec' (a : ℚ) : ArtinGalois.Data.sq a ^ 2 = algebraMap ℚ Qb a :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (algebraMap ℚ Qb a) two_pos)

theorem map_sqrt_eq_or_eq_neg₂ (g : AbsGaloisRat) (a : ℚ) : g (ArtinGalois.Data.sq a) = ArtinGalois.Data.sq a ∨ g (ArtinGalois.Data.sq a) = -ArtinGalois.Data.sq a := by
  have h : (g (ArtinGalois.Data.sq a)) ^ 2 = (ArtinGalois.Data.sq a) ^ 2 := by
    rw [← map_pow, sq_spec', AlgEquiv.commutes]
  exact sq_eq_sq_iff_eq_or_eq_neg.1 h

theorem sq_mem' (a : ℚ) : ArtinGalois.Data.sq a ∈ sqrtF a := IntermediateField.mem_adjoin_simple_self ℚ _

theorem map_mem_sqrtField (a : ℚ) : ∀ g : AbsGaloisRat, ∀ x ∈ sqrtF a, g x ∈ sqrtF a := by
  refine map_stable (fun g => ?_)
  unfold sqrtF
  rw [IntermediateField.adjoin_map]
  refine IntermediateField.adjoin_le_iff.2 ?_
  rintro _ ⟨z, hz, rfl⟩
  rw [Set.mem_singleton_iff] at hz
  subst hz
  show g (ArtinGalois.Data.sq a) ∈ _
  rcases map_sqrt_eq_or_eq_neg₂ g a with h | h
  · rw [h]; exact sq_mem' a
  · rw [h]; exact neg_mem (sq_mem' a)

theorem fix_of_gen {σ : AbsGaloisRat} {S : Set Qb} (h : ∀ z ∈ S, σ z = z) :
    σ ∈ (IntermediateField.adjoin ℚ S).fixingSubgroup := by
  have hle : IntermediateField.adjoin ℚ S ≤ IntermediateField.fixedField (Subgroup.zpowers σ) := by
    refine IntermediateField.adjoin_le_iff.2 (fun z hz => ?_)
    rintro ⟨τ, hτ⟩
    exact (Subgroup.zpowers_le.2 (show σ ∈ MulAction.stabilizer AbsGaloisRat z from h z hz)) hτ
  exact (IntermediateField.le_iff_le _ _).1 hle (Subgroup.mem_zpowers σ)

theorem inv_map_sqrt_eq_or_eq_neg (g : AbsGaloisRat) (a : ℚ) : (g⁻¹ (ArtinGalois.Data.sq a) = ArtinGalois.Data.sq a ∧ g (ArtinGalois.Data.sq a) = ArtinGalois.Data.sq a) ∨
    (g⁻¹ (ArtinGalois.Data.sq a) = -ArtinGalois.Data.sq a ∧ g (ArtinGalois.Data.sq a) = -ArtinGalois.Data.sq a) := by
  have e : (g⁻¹ : AbsGaloisRat) (g (ArtinGalois.Data.sq a)) = ArtinGalois.Data.sq a := by
    rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
  rcases map_sqrt_eq_or_eq_neg₂ g a with h | h
  · left; refine ⟨?_, h⟩
    rwa [h] at e
  · right; refine ⟨?_, h⟩
    rw [h, map_neg] at e
    exact neg_eq_iff_eq_neg.1 e

theorem der_sqrt (a : ℚ) : derivedSeries AbsGaloisRat 1 ≤ (sqrtF a).fixingSubgroup := by
  rw [derivedSeries_succ, derivedSeries_zero, Subgroup.commutator_le]
  intro g _ h _
  refine fix_of_gen (fun z hz => ?_)
  rw [Set.mem_singleton_iff] at hz
  subst hz
  rw [commutatorElement_def]
  rcases inv_map_sqrt_eq_or_eq_neg g a with ⟨g1, g2⟩ | ⟨g1, g2⟩ <;> rcases inv_map_sqrt_eq_or_eq_neg h a with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    simp [AlgEquiv.mul_apply, map_neg, g1, g2, h1, h2]

end ArtinGaloisProofs.SolvableLayerTower
