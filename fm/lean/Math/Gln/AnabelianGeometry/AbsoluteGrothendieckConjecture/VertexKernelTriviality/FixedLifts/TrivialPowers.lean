import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.FixedLifts.TrivialOperators

namespace AbsoluteGrothendieck.LeglessGraphSystems.FixedLifts
open AbsoluteGrothendieck.VertexKernelTriviality
noncomputable section
section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {S : Sys F 0} {a : Act S}
  {e : a.E} {M B : OpenSubgroup F}

theorem trivial_inv_mul_pow (ok : a.Ok) (hB : (B : Subgroup F) ≤ SubgroupNormaliser (M : Subgroup F)) {y : F} (hy : y ∈ B)
    (h : a.Tr B M ((a.ι y)⁻¹ * e)) (i : ℕ) : a.Tr B M ((a.ι (y ^ i))⁻¹ * e ^ i) := by
  induction i with
  | zero => simpa using trivialOperator_one ok B M
  | succ i ih =>
    have h1 := trivialOperator_mul ok (trivialOperator_conj ok ih (inner_operator_preserves_of_mem_normalizer ok (hB hy)) (inner_operator_preserves_of_mem_normalizer ok (le_normaliser_self _ hy))) h
    convert h1 using 1
    rw [pow_succ y, map_mul]
    group
end

theorem trivialPowers_holds (p : ℕ) [Fact p.Prime] : PrimeToLPowerHasPPowerOrder p := by
  intro l _ F _ _ _ _ _ _ S a σ B A M y i b ok hs hB hA hAB hp hM hy hb
  obtain ⟨j0, h0⟩ := hs M
  obtain ⟨c, hc⟩ := hp
  obtain ⟨z, hz, e1⟩ := exists_mul_operator_pow_eq_mul_pow ok (operator_pow_preserves hB i) hy (p ^ j0)
  have h1 : a.Tr B M ((a.ι z)⁻¹ * (a.ι y * σ ^ i) ^ p ^ j0) := by
    rw [e1, inv_mul_cancel_left, ← pow_mul, mul_comm, pow_mul]
    exact trivialOperator_pow ok (trivialOperator_of_top h0 B) i
  have h2 := trivial_inv_mul_pow ok hM.1.1.2 hz h1 (p ^ c)
  rw [← pow_mul, ← pow_add] at h2
  have h3 : z ^ p ^ c ∈ A := by rw [← hc]; exact pow_relIndex_mem_of_le_normaliser hAB.2 hz
  refine ⟨⟨_, _, h3, h2⟩, j0 + c, ?_⟩
  have h4 := trivial_inv_mul_pow ok hM.1.1.2 (hAB.1 h3) h2 (l ^ b)
  have h5 : (z ^ p ^ c) ^ l ^ b ∈ M := by
    obtain ⟨r, hr⟩ := hb
    rw [hr, pow_mul]
    exact M.toSubgroup.pow_mem (pow_relIndex_mem_of_le_normaliser (hAB.1.trans hM.1.1.2) h3) r
  have h6 := trivialOperator_mul ok (trivialOperator_inclusion ok hM.1.1.2 h5) h4
  rw [mul_inv_cancel_left, ← pow_mul, mul_comm, pow_mul] at h6
  exact h6

end
end AbsoluteGrothendieck.LeglessGraphSystems.FixedLifts
