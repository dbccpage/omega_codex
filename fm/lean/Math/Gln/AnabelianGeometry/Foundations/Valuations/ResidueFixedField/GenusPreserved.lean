import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueFixedField.Equiv
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueFixedField.GenusAssembly
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SpecializationMap.ResidueExtensionDegree

noncomputable section

namespace PadicSections
namespace G

open B

private theorem natCast_prime_ne_zero_and_inv_mem {p l : ℕ} (hp : p.Prime) (hl : l.Prime) (hpl : p ≠ l) {k₁ : Type}
    [Field k₁] [CharP k₁ p] (O : ValuationSubring k₁) : (l : k₁) ≠ 0 ∧ (l : k₁)⁻¹ ∈ O := by
  have hres : (l : IsLocalRing.ResidueField O) ≠ 0 := by
    intro h
    have hpO : (p : O) = 0 := Subtype.ext (by simp [CharP.cast_eq_zero k₁ p])
    have hp0 : (p : IsLocalRing.ResidueField O) = 0 := by
      rw [← map_natCast (IsLocalRing.residue O), hpO, map_zero]
    have hc : Nat.Coprime p l := (Nat.coprime_primes hp hl).2 hpl
    have key := Nat.gcd_eq_gcd_ab p l
    rw [hc.gcd_eq_one] at key
    have key2 := congrArg (Int.cast : ℤ → IsLocalRing.ResidueField O) key
    push_cast at key2
    rw [hp0, h] at key2
    simp at key2
  have hu : IsUnit (l : O) := by
    by_contra hn
    apply hres
    rw [← map_natCast (IsLocalRing.residue O)]
    exact (IsLocalRing.residue_eq_zero_iff _).2 hn
  obtain ⟨u, hu⟩ := hu
  have hl0 : (l : k₁) ≠ 0 := by
    intro h0
    have : ((u : O) : k₁) = 0 := by rw [hu]; exact (map_natCast O.subtype l).trans h0
    exact u.ne_zero (Subtype.ext this)
  refine ⟨hl0, ?_⟩
  have e : (((u⁻¹ : Oˣ) : O) : k₁) = (l : k₁)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    have h1 := congrArg Subtype.val u.inv_mul
    rw [hu] at h1
    exact_mod_cast h1
  rw [← e]
  exact ((u⁻¹ : Oˣ) : O).2

theorem natCast_prime_pow_inv_mem_and_ne_zero {p l : ℕ} (hp : p.Prime) (hl : l.Prime) (hpl : p ≠ l)
    {k₁ L A : Type} [Field k₁] [CharP k₁ p] [Field L] [Algebra k₁ L] [Field A] [Algebra L A] {n : ℕ}
    {S : Fin n → HPlace k₁ L} (O : ValuationSubring k₁) (W : ValuationSubring (twT k₁ L A l (Set.range S)))
    (hW : TowerValuationLiesOver O W) (c a : ℕ) (hca : ∃ m, m ≤ a ∧ c = l ^ m) :
    ((c : twT k₁ L A l (Set.range S)))⁻¹ ∈ W ∧ (c : twT k₁ L A l (Set.range S)) ≠ 0 := by
  obtain ⟨m, -, rfl⟩ := hca
  obtain ⟨hl0, hlO⟩ := natCast_prime_ne_zero_and_inv_mem hp hl hpl O
  have hlW : ((l : twT k₁ L A l (Set.range S)))⁻¹ ∈ W := by
    have := (hW ((l : k₁)⁻¹)).2 hlO
    simpa [map_inv₀, map_natCast] using this
  have hlT : (l : twT k₁ L A l (Set.range S)) ≠ 0 := by
    have : algebraMap L (twT k₁ L A l (Set.range S)) (algebraMap k₁ L (l : k₁)) ≠ 0 := by
      rw [map_ne_zero, map_ne_zero]; exact hl0
    simpa using this
  rw [Nat.cast_pow, ← inv_pow]
  exact ⟨pow_mem hlW m, pow_ne_zero _ hlT⟩

theorem GrdOne2T1GenRes_holds : FixedFieldResidueField := by
  intro hTr hP p l n g hp hl hpl k₁ L A _ _ _ _ _ _ _ hfin S hC hG O hO hIn W hW hSt N hN φ hφ U h
  letI : Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) :=
    (constantResidueToBaseResidue hW).toAlgebra
  letI : Algebra (IsLocalRing.ResidueField (towerRingComapBase W))
      (AlgebraicClosure (IsLocalRing.ResidueField W)) := (baseResidueToAlgebraicClosure W).toAlgebra
  have hT := layer_residue_extension_galois_and_degree_prime_pow hTr hP p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn
    W hW hSt N hN
  have ha0 := hT.2.2
  haveI : FiniteDimensional L N := hN.1
  classical
  haveI : Fintype U := Fintype.ofFinite U
  obtain ⟨a, ha⟩ := ha0
  haveI : IsGalois L N := hN.2
  have hdvd : Fintype.card U ∣ l ^ a := by
    rw [← ha, ← IsGalois.card_aut_eq_finrank, ← Nat.card_eq_fintype_card]
    exact Subgroup.card_subgroup_dvd_card U
  have hc := natCast_prime_pow_inv_mem_and_ne_zero hp hl hpl O W hW _ a ((Nat.dvd_prime_pow hl).1 hdvd)
  exact grdOne2T1GenCoreD_equiv O W hW hSt N U hc.1 hc.2 φ hφ h

theorem GrdOne2T1Gen_holds : ResidueCompatibleIsoPreservesGenera := grdOne2T1Gen_of GrdOne2T1GenRes_holds

end G
end PadicSections
