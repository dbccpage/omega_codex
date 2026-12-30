import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OpenSubgroupField.AlgebraicClosure
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.OrdinaryPlaces.Statements

noncomputable section

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

theorem exists_card_residueField_eq_prime_pow₂ {C : Type} [Field C] (p : ℕ) (hp : p.Prime) (hC : ((p : ℕ) : C) = 0)
    (s : ValuationSubring C) (h : Nat.card (IsLocalRing.ResidueField s) ≠ 0) :
    ∃ n : ℕ, 1 ≤ n ∧ Nat.card (IsLocalRing.ResidueField s) = p ^ n := by
  have : Finite (IsLocalRing.ResidueField s) := Nat.finite_of_card_ne_zero h
  letI := Fintype.ofFinite (IsLocalRing.ResidueField s)
  have hs : ((p : ℕ) : s) = 0 := Subtype.ext (by push_cast; exact hC)
  have h0 : ((p : ℕ) : IsLocalRing.ResidueField s) = 0 := by
    rw [← map_natCast (IsLocalRing.residue s), hs, map_zero]
  have : CharP (IsLocalRing.ResidueField s) p := (CharP.charP_iff_prime_eq_zero hp).2 h0
  obtain ⟨n, -, hn⟩ := FiniteField.card (IsLocalRing.ResidueField s) p
  exact ⟨n, n.pos, by rw [Nat.card_eq_fintype_card, hn]⟩

theorem natCast_eq_zero_of_charP_closure {C : Type} [Field C] (p : ℕ) [CharP (HE.Cl C) p] : ((p : ℕ) : C) = 0 := by
  apply (algebraMap C (HE.Cl C)).injective
  rw [map_natCast, map_zero]
  exact CharP.cast_eq_zero _ p

theorem exists_frobenius_degree_of_frobAt {C : Type} [Field C] (p : ℕ) (hp : p.Prime) [CharP (HE.Cl C) p] (g : HE.GK C)
    (w : ValuationSubring (HE.Cl C)) (hg : HE.FrobAt g w) : ∃ D : ℕ, HE.Fr p g w D ∧ FunctionFieldLFunctionRoots.qw w = p ^ D := by
  have hN : Nat.card (IsLocalRing.ResidueField (HE.below w)) ≠ 0 := by
    intro h0
    have := hg.2 0 w.zero_mem
    rw [h0, pow_zero, map_zero, zero_sub, Valuation.map_neg, Valuation.map_one] at this
    exact lt_irrefl _ this
  obtain ⟨n, hn1, hn⟩ := exists_card_residueField_eq_prime_pow₂ p hp (natCast_eq_zero_of_charP_closure (C := C) p) (HE.below w) hN
  refine ⟨n, ⟨hn1, hg.1, fun a ha => ?_⟩, hn⟩
  have := hg.2 a ha
  rwa [hn] at this

theorem degree_dvd_frobenius_degree {K : Type} [Field K] (p : ℕ) (hp : p.Prime) (g : HE.GK K)
    (u : ValuationSubring (HE.Cl K)) (D d : ℕ) (hFr : HE.Fr p g u D) (hd : HE.DegIs p u d) : d ∣ D := by
  have hc : Nat.card (IsLocalRing.ResidueField (HE.below u)) ≠ 0 := by
    rw [hd]; exact pow_ne_zero _ hp.ne_zero
  have : Finite (IsLocalRing.ResidueField (HE.below u)) := Nat.finite_of_card_ne_zero hc
  letI := Fintype.ofFinite (IsLocalRing.ResidueField (HE.below u))
  have key : ∀ a : HE.below u,
      (IsLocalRing.residue _ a) ^ (p ^ D) = IsLocalRing.residue (HE.below u) a := by
    intro a
    rw [← map_pow, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
      ValuationSubring.valuation_lt_one_iff]
    have e : (((a ^ (p ^ D) - a : HE.below u)) : K) = (a : K) ^ (p ^ D) - a := by push_cast; ring
    rw [e]
    unfold HE.below
    rw [comap_valuation_lt_one_iff₁₇, map_sub, map_pow]
    have ha : algebraMap K (HE.Cl K) a ∈ u := a.2
    have h := hFr.2.2 _ ha
    rw [AlgEquiv.commutes] at h
    rwa [Valuation.map_sub_swap]
  have hu : ∀ x : (IsLocalRing.ResidueField (HE.below u))ˣ, x ^ (p ^ D - 1) = 1 := by
    intro x
    obtain ⟨a, ha⟩ := IsLocalRing.residue_surjective (x : IsLocalRing.ResidueField (HE.below u))
    have h1 : (x : IsLocalRing.ResidueField (HE.below u)) ^ (p ^ D) = x := by rw [← ha]; exact key a
    have hpos : 1 ≤ p ^ D := Nat.one_le_pow _ _ hp.pos
    apply Units.ext
    have h2 : (x : IsLocalRing.ResidueField (HE.below u)) ^ (p ^ D - 1) * x = 1 * x := by
      rw [← pow_succ, Nat.sub_add_cancel hpos, one_mul, h1]
    simpa using mul_right_cancel₀ x.ne_zero h2
  have hdv := (FiniteField.forall_pow_eq_one_iff (IsLocalRing.ResidueField (HE.below u)) (p ^ D - 1)).1 hu
  rw [← Nat.card_eq_fintype_card, hd] at hdv
  have hg := Nat.pow_sub_one_gcd_pow_sub_one p d D
  rw [Nat.gcd_eq_left hdv] at hg
  have h1 : 1 ≤ p ^ d := Nat.one_le_pow _ _ hp.pos
  have h2 : 1 ≤ p ^ Nat.gcd d D := Nat.one_le_pow _ _ hp.pos
  have h3 : p ^ d = p ^ Nat.gcd d D := by omega
  have h4 := Nat.pow_right_injective hp.two_le h3
  exact Nat.gcd_eq_left_iff_dvd.1 h4.symm

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
