import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.WildCharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.Frobenius

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

noncomputable section
namespace PolarisedDeformation
namespace hi

theorem irr_one {A : Type} [Field A] (H : Subgroup G) (r : Rep 1 A) : Irr H r := by
  intro V _
  by_cases h : V = ⊥
  · exact .inl h
  right
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have hv1 : v 0 ≠ 0 := fun h0 => hv0 (funext fun i => by rw [Subsingleton.elim i 0]; exact h0)
  refine eq_top_iff.2 fun w _ => ?_
  have : w = (w 0 / v 0) • v := funext fun i => by
    rw [Subsingleton.elim i 0]; simp [div_mul_cancel₀ _ hv1]
  rw [this]; exact V.smul_mem _ hv

theorem prime_dvd_qq₂ {k : Fld} {P : Ideal Zb} (hP : P.IsMaximal) {p : ℕ} (hp : p.Prime) (hpP : (p : Zb) ∈ P) :
    p ∣ GaloisComparison.qq k P := by
  have := hP.isPrime
  unfold GaloisComparison.qq
  have hnt : Nontrivial (𝓞 k ⧸ P.under (𝓞 k)) :=
    Ideal.Quotient.nontrivial_iff.2 (Ideal.IsPrime.under _ P).ne_top
  have h0 : (p : 𝓞 k ⧸ P.under (𝓞 k)) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem, Ideal.under, Ideal.mem_comap,
      map_natCast]
    exact hpP
  have h1 : addOrderOf (1 : 𝓞 k ⧸ P.under (𝓞 k)) = p := by
    have h2 : p • (1 : 𝓞 k ⧸ P.under (𝓞 k)) = 0 := by rw [nsmul_one]; exact h0
    rcases hp.eq_one_or_self_of_dvd _ (addOrderOf_dvd_of_nsmul_eq_zero h2) with h | h
    · have h3 := addOrderOf_nsmul_eq_zero (1 : 𝓞 k ⧸ P.under (𝓞 k))
      rw [h, one_nsmul] at h3
      exact absurd h3 one_ne_zero
    · exact h
  rw [← h1]; exact addOrderOf_dvd_natCard _

theorem multisetSumset_add (S t t' : Multiset ℂ) : multisetSumset S (t + t') = multisetSumset S t + multisetSumset S t' := by
  simp [multisetSumset, Multiset.map_add, Multiset.bind_add]

theorem sum_multisetSumset_singleton (S : Multiset ℂ) {c : ℕ} (x : Fin c → ℂ) :
    ∑ j, multisetSumset S {x j} = multisetSumset S (Finset.univ.val.map x) := by
  let f : Multiset ℂ →+ Multiset ℂ := ⟨⟨multisetSumset S, by simp [multisetSumset]⟩, multisetSumset_add S⟩
  have : Finset.univ.val.map x = ∑ j, ({x j} : Multiset ℂ) := by
    rw [Finset.sum_eq_multiset_sum, show (fun j => ({x j} : Multiset ℂ)) = (fun a => {a}) ∘ x from rfl,
      ← Multiset.map_map, Multiset.sum_map_singleton]
  rw [this]; exact (map_sum f _ _).symm

theorem polarisation_tensor {l : ℕ} [Fact l.Prime] {a b n m : ℕ} {F L : Fld} {r : Rep n (Ol l)} {w : Rep m (Ol l)}
    (h : IsPolarisedOnTraces₂ a F L (eps l) (gen r)) (h' : IsPolarisedOnTraces₂ b F L (eps l) (gen w)) :
    IsPolarisedOnTraces₂ (a + b) F L (eps l) (gen (tn r w)) := fun s hs hn g hg => by
  have e1 := h s hs hn g hg
  have e2 := h' s hs hn g hg
  have tr : ∀ x, (gen (tn r w) x).val.trace = (gen r x).val.trace * (gen w x).val.trace := fun x => by
    rw [ka.generic_tensorRep_apply, ka.tensorRep_val₃, ka.trace_kr₂]
  rw [tr, tr, ← e1, ← e2, pow_add]; ring

end hi
end PolarisedDeformation
