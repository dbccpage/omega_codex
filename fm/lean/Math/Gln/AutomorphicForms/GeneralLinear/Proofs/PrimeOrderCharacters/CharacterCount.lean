import Gln.AutomorphicForms.GeneralLinear.PrimeOrderCharacters.CharacterFamilies

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set Metric
open scoped ComplexConjugate Classical NNReal ENNReal Pointwise

noncomputable section
namespace GeneralLinearForms.Proofs₂.PrimeOrderCharacterFamily
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletAnalysis

lemma unit_norm {k : Type} [Field k] [NumberField k] (m : ℕ) (v : Pl k) (hv : (m : 𝓞 k) ∉ v.asIdeal) :
    IsUnit ((Ideal.absNorm v.asIdeal : ℕ) : ZMod m) := by
  rw [ZMod.isUnit_iff_coprime]
  refine Nat.coprime_of_dvd fun l hl hlN hlm => hv ?_
  have hne : Ideal.absNorm v.asIdeal ≠ 0 := fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
  have hcard : Nat.card (𝓞 k ⧸ v.asIdeal) = Ideal.absNorm v.asIdeal := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  haveI : Finite (𝓞 k ⧸ v.asIdeal) := Nat.finite_of_card_ne_zero (by rw [hcard]; exact hne)
  haveI : Fact l.Prime := ⟨hl⟩
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' (G := 𝓞 k ⧸ v.asIdeal) l (by rw [hcard]; exact hlN)
  have hl0 : ((l : 𝓞 k) : 𝓞 k ⧸ v.asIdeal) = 0 := by
    by_contra h0
    have h1 : (l : 𝓞 k ⧸ v.asIdeal) * x = 0 := by
      rw [← nsmul_eq_mul, ← hx, addOrderOf_nsmul_eq_zero]
    have hx0 : x = 0 := by
      rcases mul_eq_zero.mp h1 with h | h
      · exact absurd (by simpa using h) h0
      · exact h
    rw [hx0, addOrderOf_zero] at hx
    exact hl.one_lt.ne' hx.symm
  have hlv : (l : 𝓞 k) ∈ v.asIdeal := Ideal.Quotient.eq_zero_iff_mem.mp hl0
  obtain ⟨t, rfl⟩ := hlm
  push_cast
  exact v.asIdeal.mul_mem_right _ hlv

lemma count_le (m : ℕ) [NeZero m] (U : Subgroup (ZMod m)ˣ) :
    Nat.card {ψ : DirichletCharacter ℂ m // ∀ x ∈ U, ψ x = 1} = U.index := by
  have h := MulChar.card_subgroupOrderIsoSubgroupMulChar (M := ZMod m) (R := ℂ) (H := U)
  rw [Subgroup.index]
  rw [← h]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun ψ => (MulChar.mem_subgroupOrderIsoSubgroupMulChar_iff (M := ZMod m) (R := ℂ)).symm)

end GeneralLinearForms.Proofs₂.PrimeOrderCharacterFamily
