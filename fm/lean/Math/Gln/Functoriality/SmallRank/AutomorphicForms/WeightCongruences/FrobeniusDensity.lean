import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.FromSplitPrimes
import Gln.Functoriality.SmallRank.AutomorphicForms.WeightCongruences.Statements
open NumberField IsDedekindDomain Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.Cg
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL UnitarySimilitudeShimura.FromSplitPrimes

lemma dense_set (hc : Chebotarev) {k : Fld} [NumberField k] (B : Finset ℕ) :
    (Gal k : Set G) ⊆ closure {g : G | ∃ P : Ideal Zb, ∃ _ : P.IsMaximal, Off B P ∧ Dec P ≤ Gal k ∧
      ∃ φ, IsFrob k P φ ∧ g = φ⁻¹} := by
  intro g hg
  rw [mem_closure_iff_nhds]
  intro t ht
  have c : ContinuousAt (fun x : G => x * g) 1 := by fun_prop
  have h1 : t ∈ nhds (1 * g) := by rwa [one_mul]
  have := c.tendsto h1
  obtain ⟨N, hN, hs⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb _).1 this
  have fk : FiniteDimensional ℚ k := inferInstance
  obtain ⟨M, c1, c2, c3, -⟩ := exists_normal' (fd_sup fk hN)
  have := c1
  obtain ⟨P, p1, p2, p2', φ, p3, p4⟩ := hc ⊥ M c1 (c3.over bot_le) g⁻¹ (AutomorphicTensorProduct.mem_Gal_bot _)
    (B.filter Nat.Prime) (by simp)
  have := p1
  have : NumberField (⊥ : Fld) := CharactersWithLocalConditions.nf ⊥
  have q := hs (Gal_anti (le_sup_right.trans c2) p4)
  simp only [Set.mem_preimage, inv_mul_cancel_right] at q
  have kM : k ≤ M := le_sup_left.trans c2
  have hφ : φ ∈ Gal k := by
    have := mul_mem (Gal_anti kM p4) hg
    have := inv_mem ((mul_mem_cancel_right (inv_mem hg)).1 (Gal_anti kM p4))
    simpa using this
  have hD : Dec P ≤ Gal k := fun g' hg' => by
    obtain ⟨j, i, hi, n, hn, rfl⟩ := CharactersWithLocalConditions.cyc M bot_le p3 (AutomorphicTensorProduct.mem_Gal_bot g') hg'
    exact mul_mem (mul_mem (pow_mem hφ j) (Gal_anti kM (p2' hi))) (Gal_anti kM hn)
  have F := ((frob_iff (k := ⊥) (k' := k) bot_le p1 fun x hx => hD hx.1).2 φ).2 p3
  exact ⟨φ⁻¹, q, P, p1, fun p a b => p2 p (by simp [a, b]), hD, φ, F, rfl⟩
end UnitarySimilitudeShimura.Cg
