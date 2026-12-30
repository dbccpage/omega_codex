import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionUniqueness.UnitCombination
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionUniqueness.NormalisedCombination

noncomputable section
namespace PadicSections
namespace G
open PadicSections.B PadicSections.V

theorem res_sum_eq_sum_residue_mul {A F L : Type} [Field A] [Field F] [Algebra A F] [Field L] [Algebra L F]
    {O : ValuationSubring A} [Algebra (IsLocalRing.ResidueField O) L] (G : GoodRed A O F L)
    (hL : ∀ a : L, ∃ h : algebraMap L F a ∈ G.A, G.res ⟨_, h⟩ = a)
    {ι : Type} (b : ι → L) (s : Finset ι) (d : ι → O)
    (hp : (∑ i ∈ s, algebraMap A F (d i : A) * algebraMap L F (b i)) ∈ G.A) :
    G.res ⟨_, hp⟩ = ∑ i ∈ s, algebraMap (IsLocalRing.ResidueField O) L
      (IsLocalRing.residue O (d i)) * b i := by
  classical
  have hmem : ∀ i, algebraMap A F (d i : A) * algebraMap L F (b i) ∈ G.A := fun i =>
    G.A.mul_mem _ _ ((G.int_iff _).2 (d i).2) (hL (b i)).1
  have hsum : (⟨_, hp⟩ : G.A) = ∑ i ∈ s, (⟨_, hmem i⟩ : G.A) := by
    apply Subtype.ext
    simp
  rw [hsum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e1 : (⟨_, hmem i⟩ : G.A) = ⟨algebraMap A F (d i : A), (G.int_iff _).2 (d i).2⟩ *
      ⟨algebraMap L F (b i), (hL (b i)).1⟩ := rfl
  rw [e1, map_mul, G.res_const _ (d i).2, (hL (b i)).2]

theorem valuation_eq_one_of_res_ne_zero₂ {A F L : Type} [Field A] [Field F] [Algebra A F] [Field L]
    {O : ValuationSubring A} [Algebra (IsLocalRing.ResidueField O) L] (G : GoodRed A O F L)
    {u : F} (hu : u ∈ G.A) (hr : G.res ⟨u, hu⟩ ≠ 0) : G.A.valuation u = 1 := by
  have h1 : G.A.valuation u ≤ 1 := (G.A.valuation_le_one_iff _).2 hu
  have h2 : ¬ G.A.valuation u < 1 := fun h => hr ((G.res_eq_zero ⟨u, hu⟩).2 h)
  exact le_antisymm h1 (not_lt.1 h2)

theorem goodRed_common_decomposition {k A F L : Type} [Field k] [Field A] [Algebra k A] [Field F] [Algebra A F]
    [Field L] [Algebra k L] [Algebra L F] {O : ValuationSubring A}
    [Algebra (IsLocalRing.ResidueField O) L]
    (hkc : ∀ c : k, algebraMap A F (algebraMap k A c) = algebraMap L F (algebraMap k L c))
    (hres : ∀ b : IsLocalRing.ResidueField O, ∃ c : k, ∃ h : algebraMap k A c ∈ O,
      IsLocalRing.residue O ⟨_, h⟩ = b)
    (hc : ∀ (c : k) (h : algebraMap k A c ∈ O),
      algebraMap (IsLocalRing.ResidueField O) L (IsLocalRing.residue O ⟨_, h⟩) = algebraMap k L c)
    (G G' : GoodRed A O F L)
    (hL : ∀ a : L, ∃ h : algebraMap L F a ∈ G.A, G.res ⟨_, h⟩ = a)
    (hL' : ∀ a : L, ∃ h : algebraMap L F a ∈ G'.A, G'.res ⟨_, h⟩ = a)
    (p : F) (hp : p ∈ Algebra.adjoin A (Set.range (algebraMap L F))) (hp0 : p ≠ 0) :
    ∃ (a0 : A) (u : F), a0 ≠ 0 ∧ p = algebraMap A F a0 * u ∧
      ∃ (hu : u ∈ G.A) (hu' : u ∈ G'.A), G.res ⟨u, hu⟩ ≠ 0 ∧ G.res ⟨u, hu⟩ = G'.res ⟨u, hu'⟩ := by
  obtain ⟨c, rfl⟩ := exists_basis_combination_of_mem_adjoin hkc p hp
  obtain ⟨a0, s, d, i0, ha0, hi0, hd1, heq⟩ := exists_const_mul_normalised_combination O _ c hp0
  obtain ⟨hu, hne⟩ := combination_unit_of_coeff_eq_one G hL hres hc _ (Module.Basis.ofVectorSpace k L).linearIndependent
    s d i0 hi0 hd1
  obtain ⟨hu', -⟩ := combination_unit_of_coeff_eq_one G' hL' hres hc _ (Module.Basis.ofVectorSpace k L).linearIndependent
    s d i0 hi0 hd1
  refine ⟨a0, _, ha0, heq, hu, hu', hne, ?_⟩
  rw [res_sum_eq_sum_residue_mul G hL, res_sum_eq_sum_residue_mul G' hL']

end G
end PadicSections
