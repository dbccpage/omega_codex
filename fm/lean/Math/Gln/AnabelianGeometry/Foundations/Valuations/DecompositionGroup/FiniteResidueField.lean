import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.DecompositionGroup.ResidueAlgebraic

noncomputable section

namespace PadicSections
namespace G
namespace FamCut

open Polynomial IsLocalRing

variable {K : Type} [Field K] {p : ℕ}

theorem exists_const_congr_of_finite_residueField [Fact p.Prime] [CharP (HE.Cl K) p] (u : ValuationSubring (HE.Cl K)) {d : ℕ}
    (hd : HE.DegIs p u d) {x : HE.Cl K} (hx : x ∈ u) :
    ∃ c ∈ HE.kSet (K := K) p, u.valuation (x - c) < 1 := by
  classical
  have hp : p.Prime := Fact.out
  obtain ⟨P, hP0, hP⟩ := residue_algebraic_over_residueField_below u hx
  have hfin : Finite (ResidueField (HE.below u)) :=
    Nat.finite_of_card_ne_zero (by
      have : Nat.card (ResidueField (HE.below u)) = p ^ d := hd
      rw [this]; exact pow_ne_zero _ hp.ne_zero)
  let _ : Algebra (ResidueField (HE.below u)) (ResidueField u) :=
    (ResidueField.map (BelowInclusion u)).toAlgebra
  set xb := residue u ⟨x, hx⟩
  have hxa : IsAlgebraic (ResidueField (HE.below u)) xb := ⟨P, hP0, by rw [aeval_def]; exact hP⟩
  set L := IntermediateField.adjoin (ResidueField (HE.below u)) {xb}
  have : FiniteDimensional (ResidueField (HE.below u)) L :=
    IntermediateField.adjoin.finiteDimensional hxa.isIntegral
  have : Finite L := Module.finite_of_finite (ResidueField (HE.below u))
  let : Fintype L := Fintype.ofFinite _
  have hpu : ((p : u) : HE.Cl K) = 0 := by push_cast; exact CharP.cast_eq_zero _ p
  have hcu : CharP (ResidueField u) p := by
    rw [CharP.charP_iff_prime_eq_zero hp, ← map_natCast (residue u)]
    rw [show (p : u) = 0 from Subtype.ext hpu, map_zero]
  have hcL : CharP L p := by
    rw [CharP.charP_iff_prime_eq_zero hp]
    have := hcu
    apply Subtype.ext
    simp
  obtain ⟨n, -, hn⟩ := FiniteField.card L p
  have h := FiniteField.pow_card (⟨xb, IntermediateField.mem_adjoin_simple_self _ xb⟩ : L)
  rw [hn] at h
  have hxb : xb ^ (p ^ (n : ℕ)) = xb := congrArg Subtype.val h
  have hres : residue u ((⟨x, hx⟩ : u) ^ (p ^ (n : ℕ)) - ⟨x, hx⟩) = 0 := by
    rw [map_sub, map_pow, hxb, sub_self]
  rw [residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff] at hres
  have hv : u.valuation (x ^ (p ^ (n : ℕ)) - x) < 1 := by
    simpa using hres
  exact exists_const_congr_of_pow_sub_self_lt_one u n.pos hv

end FamCut
end G
end PadicSections
