import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergPairing.PowerSums
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeData.NewtonUniqueness
import Gln.ArtinConjecture.GaloisFields.LFunctions.InductionAdjunction.ProjectionFormula
import Gln.Functoriality.SmallRank.AutomorphicForms.PrimeRankBaseChange.SingleMember
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Polynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.goodEnlarge
open ArtinGalois.Pair

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

variable (F) in
def inducedInverseRoots (f : RamanujanSelberg.Form K) (v : RamanujanSelberg.Pl F) : Multiset ℂ :=
  ∑ w ∈ (RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ (K := K) v).toFinset, (sat f.φ w).bind (nthRoots (ArtinGaloisProofs.e_adj.fd F w))

theorem card_sat_le (f : RamanujanSelberg.Form K) (w : RamanujanSelberg.Pl K) : (sat f.φ w).card ≤ f.n := by
  by_cases h : ∃ a, RamanujanSelberg.Sat w f.φ a
  · exact (ArtinGaloisProofs.WeakTransferDataEquality.sat_spec h).1.le
  · simp [sat, h]

theorem card_bet_le (f : RamanujanSelberg.Form K) (v : RamanujanSelberg.Pl F) : (inducedInverseRoots F f v).card ≤ f.n * Module.finrank F K := by
  rw [inducedInverseRoots, Multiset.card_sum, ← ArtinGaloisProofs.e_adj.sum_ramificationIdx_mul_inertiaDeg_over v, Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [ArtinGaloisProofs.WeakTransferDataEquality.card_bind (ArtinGaloisProofs.e_adj.fd_pos w), mul_comm f.n]
  refine Nat.mul_le_mul ?_ (card_sat_le f w)
  exact Nat.le_mul_of_pos_left _ (Ideal.ramificationIdx_pos _ _)

theorem ind_eq (f : RamanujanSelberg.Form K) (v : RamanujanSelberg.Pl F) (m : ℕ) :
    ArtinGalois.Pair.ind F (cuspFormDatum f) v m = ps (inducedInverseRoots F f v) m := by
  have e : ∀ (s : Finset (RamanujanSelberg.Pl K)) (g : RamanujanSelberg.Pl K → Multiset ℂ),
      ps (∑ w ∈ s, g w) m = ∑ w ∈ s, ps (g w) m := fun s g => by
    induction s using Finset.induction_on with
    | empty => simp [ps]
    | insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx, ← ih]
      simp [ps]
  rw [inducedInverseRoots, e, ArtinGalois.Pair.ind, finsum_mem_eq_finite_toFinset_sum _ (RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ (K := K) v)]
  · refine Finset.sum_congr rfl fun w _ => ?_
    rw [ArtinGaloisProofs.WeakTransferDataEquality.ps_bind (ArtinGaloisProofs.e_adj.fd_pos w)]
    rfl

theorem norm_sq_lt_of_mem_bet (f : RamanujanSelberg.Form K) (v : RamanujanSelberg.Pl F) : ∀ z ∈ inducedInverseRoots F f v, ‖z‖ ^ 2 < RamanujanSelberg.q v := by
  intro z hz
  obtain ⟨w, hw, hz⟩ := Multiset.mem_sum.1 hz
  obtain ⟨b, hb, hz⟩ := Multiset.mem_bind.1 hz
  rw [mem_nthRoots (ArtinGaloisProofs.e_adj.fd_pos w)] at hz
  have hx : ∃ a, RamanujanSelberg.Sat w f.φ a := by
    by_contra h
    simp [sat, h] at hb
  have h1 := CyclicBaseChange.PartialLFunctionPoleOrder.sat_lt f (ArtinGaloisProofs.WeakTransferDataEquality.sat_spec hx) b hb
  have hv : w.under (𝓞 F) = v := by simpa using hw
  rw [ArtinGaloisProofs.e_adj.q_under (F := F) w, hv, ← hz, norm_pow, ← pow_mul, mul_comm, pow_mul] at h1
  exact lt_of_pow_lt_pow_left₀ _ (Nat.cast_nonneg _) h1

end ArtinGaloisProofs.goodEnlarge
