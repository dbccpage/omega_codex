import Gln.ArtinConjecture.GaloisFields.LFunctions.TwistedNonvanishing.OftenGood
import Gln.ArtinConjecture.GaloisFields.LFunctions.InductionAdjunction.ProjectionFormula
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TowerRankinSelbergBounds
open ArtinGalois.Pair ArtinGaloisProofs.e_adj

section triv
variable {F : Type} [Field F] [NumberField F] [inst : Algebra F F]

theorem placesAbove_of_algebraMap_id (hid : ∀ x : F, algebraMap F F x = x) (v : RamanujanSelberg.Pl F) :
    (RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ (K := F) v).toFinset = {v} := by
  ext w
  rw [Set.Finite.mem_toFinset, Finset.mem_singleton]
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [← h]; ext x
    simp only [HeightOneSpectrum.under_asIdeal, Ideal.under_def, Ideal.mem_comap]
    convert Iff.rfl using 2
    first | exact RingOfIntegers.ext (hid _) | exact Subtype.ext (hid _) | (apply RingOfIntegers.ext; simp [hid])
  · subst h; ext x
    simp only [HeightOneSpectrum.under_asIdeal, Ideal.under_def, Ideal.mem_comap]
    convert Iff.rfl using 2
    first | exact (RingOfIntegers.ext (hid _)).symm | exact (Subtype.ext (hid _)).symm | (apply RingOfIntegers.ext; simp [hid])

theorem fd_triv (hid : ∀ x : F, algebraMap F F x = x) (v : RamanujanSelberg.Pl F) :
    fd F v = 1 ∧ v.asIdeal.ramificationIdx (𝓞 F) = 1 := by
  have h := sum_ramificationIdx_mul_inertiaDeg_over (F := F) (K := F) v
  rw [placesAbove_of_algebraMap_id hid, Finset.sum_singleton] at h
  obtain rfl : inst = Algebra.id F := Algebra.algebra_ext _ _ hid
  have h' : _ = 1 := h.trans (Module.finrank_self F)
  exact ⟨Nat.eq_one_of_mul_eq_one_left h', Nat.eq_one_of_mul_eq_one_right h'⟩

theorem ind_triv (hid : ∀ x : F, algebraMap F F x = x) (b : Dat F)
    (v : RamanujanSelberg.Pl F) (m : ℕ) : ind F b v m = b v m := by
  rw [ind_eq, placesOverDegreeDvd, placesAbove_of_algebraMap_id hid]
  rw [Finset.sum_filter, Finset.sum_singleton, (fd_triv hid v).1]
  simp

end triv
end ArtinGaloisProofs.TowerRankinSelbergBounds
