import Mathlib
import Gln.AnabelianGeometry.Foundations.NumberFields.GoodPlaces.ResidueMatchingWeak
import Gln.AnabelianGeometry.Foundations.NumberFields.GoodPlaces.Frobenius

noncomputable section

namespace PadicSections
namespace G

open GenusZeroSpecialisation HR

namespace ResidueFieldAlgebraicPrime

variable {K : Type} [Field K]

theorem frIter (p N : ℕ) (g : HE.GK K) (u : ValuationSubring (HE.Cl K))
    (hst : ∀ a : HE.Cl K, g a ∈ u ↔ a ∈ u)
    (hfr : ∀ a : HE.Cl K, a ∈ u → u.valuation (g a - a ^ (p ^ N)) < 1) :
    ∀ k : ℕ, ∀ (y : HE.Cl K) (hy : y ∈ u), ∃ h : (g ^ k) y ∈ u,
      IsLocalRing.residue u ⟨(g ^ k) y, h⟩ = IsLocalRing.residue u ⟨y, hy⟩ ^ ((p ^ N) ^ k) := by
  intro k
  induction k with
  | zero => intro y hy; exact ⟨by simpa using hy, by simp⟩
  | succ k ih =>
    intro y hy
    obtain ⟨h, e⟩ := ih y hy
    have hz : (g ^ (k + 1)) y = g ((g ^ k) y) := by
      rw [pow_succ', AlgEquiv.mul_apply]
    have hgz : g ((g ^ k) y) ∈ u := (hst _).2 h
    refine ⟨hz ▸ hgz, ?_⟩
    have e1 : IsLocalRing.residue u ⟨(g ^ (k + 1)) y, hz ▸ hgz⟩ =
        IsLocalRing.residue u ⟨g ((g ^ k) y), hgz⟩ := by
      congr 1; exact Subtype.ext hz
    have e2 : IsLocalRing.residue u ⟨g ((g ^ k) y), hgz⟩ =
        IsLocalRing.residue u ⟨((g ^ k) y) ^ (p ^ N), pow_mem h _⟩ :=
      ResidueValuationLemmas.resEq u _ _ hgz (pow_mem h _) (hfr _ h)
    have e3 : IsLocalRing.residue u ⟨((g ^ k) y) ^ (p ^ N), pow_mem h _⟩ =
        IsLocalRing.residue u ⟨(g ^ k) y, h⟩ ^ (p ^ N) := by
      rw [show (⟨((g ^ k) y) ^ (p ^ N), pow_mem h _⟩ : u) = (⟨(g ^ k) y, h⟩ : u) ^ (p ^ N) from
        Subtype.ext (by simp), map_pow]
    rw [e1, e2, e3, e, ← pow_mul, pow_succ]

end ResidueFieldAlgebraicPrime

theorem residueFieldAlgebraicOverPrime_holds : ResidueFieldAlgebraicOverPrime := by
  intro K _ _ p u hu hp hch x
  obtain ⟨g, N, hN, hst, hfr⟩ := frobeniusAtResidueChar_holds K p u hu hp hch
  obtain ⟨⟨a, ha⟩, rfl⟩ := IsLocalRing.residue_surjective x
  classical
  have hint : IsIntegral K a := Algebra.IsIntegral.isIntegral a
  have hm0 : minpoly K a ≠ 0 := minpoly.ne_zero hint
  let f : ℕ → (minpoly K a).rootSet (HE.Cl K) := fun i => ⟨(g ^ i) a, by
    rw [Polynomial.mem_rootSet]
    refine ⟨hm0, ?_⟩
    rw [Polynomial.aeval_algEquiv, AlgHom.comp_apply, minpoly.aeval, map_zero]⟩
  have : Finite ((minpoly K a).rootSet (HE.Cl K)) := (Polynomial.rootSet_finite _ _).to_subtype
  obtain ⟨i, j, hij, hfij⟩ := Finite.exists_ne_map_eq_of_infinite f
  have key : ∀ i j : ℕ, i < j → (g ^ i) a = (g ^ j) a → ∃ r, 1 ≤ r ∧ (g ^ r) a = a := by
    intro i j hlt he
    refine ⟨j - i, by omega, ?_⟩
    have : g ^ j = g ^ i * g ^ (j - i) := by rw [← pow_add]; congr 1; omega
    rw [this, AlgEquiv.mul_apply] at he
    exact ((g ^ i).injective he).symm
  have hfij' : (g ^ i) a = (g ^ j) a := congrArg Subtype.val hfij
  obtain ⟨r, hr, hra⟩ : ∃ r, 1 ≤ r ∧ (g ^ r) a = a := by
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · exact key i j h hfij'
    · exact key j i h hfij'.symm
  refine ⟨N * r, Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
  obtain ⟨h, e⟩ := ResidueFieldAlgebraicPrime.frIter p N g u hst hfr r a ha
  have e1 : IsLocalRing.residue u ⟨(g ^ r) a, h⟩ = IsLocalRing.residue u ⟨a, ha⟩ := by
    congr 1; exact Subtype.ext hra
  rw [e1, ← pow_mul] at e
  exact e.symm

end G
end PadicSections
