import Gln.Functoriality.SmallRank.AutomorphicForms.WeakLifts.SatakeParameters
import Gln.Functoriality.SmallRank.NumberFields.QuadraticCMExtensions.SplitAndUnramifiedPlaces
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.RamificationInertia.Unramified
import Gln.Functoriality.SmallRank.PadicGroups.TransportOfStructure.WhittakerModels
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.CyclicPrimeDegree
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.SplitIsomorphisms
section
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem unr_of_good (h : k ≤ k') {v : AutomorphicTensorProduct.Pl k} (hv : ((discr k' : ℤ) : 𝓞 k) ∉ v.asIdeal) : UnrIn h v := by
  let _ := (incl h).toAlgebra
  obtain ⟨p, n, -, hpv, hp, -⟩ := Ideal.exists_prime_and_absNorm_eq_pow v.asIdeal
  have hpd : ¬ (p : ℤ) ∣ discr k' := fun ⟨m, hm⟩ => hv (by
    rw [hm, Int.cast_mul, Int.cast_natCast]; exact v.asIdeal.mul_mem_right _ hpv)
  have H := (NumberField.not_dvd_discr_iff_forall_mem k' (𝓞 k') (Nat.prime_iff_prime_int.1 hp)).1 hpd
  refine (Q.ramification_inertia_unramified_place h v).2 fun q hq => ?_
  have : q.IsPrime := hq.1
  have hpq : ((p : ℤ) : 𝓞 k') ∈ q := by
    have h1 : (p : 𝓞 k) ∈ q.comap (algebraMap (𝓞 k) (𝓞 k')) := by
      have e := hq.2.over; rw [Ideal.under] at e; rw [← e]; exact hpv
    rw [Ideal.mem_comap, map_natCast] at h1
    simpa using h1
  have : Algebra.IsUnramifiedAt ℤ q := H q inferInstance hpq
  have : Algebra.IsUnramifiedAt (𝓞 k) q := Algebra.IsUnramifiedAt.of_restrictScalars ℤ q
  exact Ideal.ramificationIdx_eq_one_of_isUnramifiedAt
theorem fdSum : FdSum := by
  intro k k' _ _ h
  have d0 : ((discr k' : ℤ) : 𝓞 k) ≠ 0 := by exact_mod_cast discr_ne_zero k'
  have fin : {v : AutomorphicTensorProduct.Pl k | ((discr k' : ℤ) : 𝓞 k) ∈ v.asIdeal}.Finite :=
    (Ideal.finite_factors (I := Ideal.span {((discr k' : ℤ) : 𝓞 k)}) (by simpa using d0)).subset fun v hv => by
      simp only [Set.mem_ofPred_eq] at hv ⊢
      rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]; exact hv
  filter_upwards [fin.eventually_cofinite_notMem] with v hv
  have u := unr_of_good h hv
  rw [UnrIn, setOf_placeUnder_eq_placesOver₂, finsum_mem_coe_finset] at u
  exact u
end BaseChangeAndInduction
end
end
section
open NumberField
namespace BaseChangeAndInduction
theorem wOps (gl : Glob) : WeakLiftFormalProperties := wOps' gl fdSum
end BaseChangeAndInduction
end
