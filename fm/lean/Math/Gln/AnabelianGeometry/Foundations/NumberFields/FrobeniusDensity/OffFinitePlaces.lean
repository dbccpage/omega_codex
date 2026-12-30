import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.Statement

namespace PadicSections
namespace G
namespace ValuationSubringExists

theorem exists_valuationSubring_over_prime₃ (L : Type) [Field L] [CharZero L] (p : ℕ) (hp : p.Prime) :
    ∃ B : ValuationSubring L, B.valuation (p : L) < 1 ∧
      ∀ q : ℕ, q.Prime → q ≠ p → B.valuation (q : L) = 1 := by
  let A : Subring L := ⊥
  let I : Ideal A := Ideal.span {(p : A)}
  have hI : I ≠ ⊤ := by
    intro h
    rw [Ideal.span_singleton_eq_top] at h
    obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp h
    obtain ⟨n, hn⟩ := Subring.mem_bot.mp y.2
    have h1 : ((p : ℤ) * n : ℤ) = ((1 : ℤ) : L) := by
      push_cast
      rw [hn]
      have := congrArg (fun z : A => (z : L)) hy
      simpa using this
    have h2 : (p : ℤ) * n = 1 := Int.cast_injective h1
    have h3 : (p : ℤ) ∣ 1 := ⟨n, h2.symm⟩
    have h4 : p ∣ 1 := by exact_mod_cast h3
    exact hp.one_lt.ne' (Nat.dvd_one.mp h4)
  obtain ⟨B, -, hB⟩ := Ideal.image_subset_nonunits_valuationSubring I hI
  have hpB : (p : L) ∈ B.nonunits := hB ⟨(p : A), Ideal.subset_span rfl, by simp⟩
  rw [ValuationSubring.mem_nonunits_iff] at hpB
  refine ⟨B, hpB, fun q hq hqp => ?_⟩
  have hle : B.valuation (q : L) ≤ 1 := (B.valuation_le_one_iff _).mpr (natCast_mem B q)
  refine le_antisymm hle (not_lt.mp fun hlt => ?_)
  have hc : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr (Ne.symm hqp)
  have hg := Nat.gcd_eq_gcd_ab p q
  rw [hc] at hg
  have hg' : (1 : L) = (p : L) * (Nat.gcdA p q : L) + (q : L) * (Nat.gcdB p q : L) := by
    exact_mod_cast hg
  have ha : B.valuation ((Nat.gcdA p q : ℤ) : L) ≤ 1 :=
    (B.valuation_le_one_iff _).mpr (intCast_mem B _)
  have hb : B.valuation ((Nat.gcdB p q : ℤ) : L) ≤ 1 :=
    (B.valuation_le_one_iff _).mpr (intCast_mem B _)
  have e1 : B.valuation ((p : L) * (Nat.gcdA p q : L)) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ha) hpB
  have e2 : B.valuation ((q : L) * (Nat.gcdB p q : L)) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hb) hlt
  have := Valuation.map_add_lt B.valuation e1 e2
  rw [← hg', map_one] at this
  exact lt_irrefl _ this

end ValuationSubringExists
end G
end PadicSections

namespace PadicSections
namespace G
namespace ValuationSubringExists

theorem inv_not_mem {L : Type} [Field L] (B : ValuationSubring L) (x : L)
    (hx0 : x ≠ 0) (hx : B.valuation x < 1) : x⁻¹ ∉ B := by
  intro h
  have hle : B.valuation x⁻¹ ≤ 1 := (B.valuation_le_one_iff _).mpr h
  have e : B.valuation x * B.valuation x⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hx0, map_one]
  have : B.valuation x * B.valuation x⁻¹ < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_right' hle) hx
  rw [e] at this
  exact lt_irrefl _ this

end ValuationSubringExists

theorem offFinitePlaces_holds : Nf0Off := by
  intro K _ _ S hS
  have : CharZero (HE.Cl K) := charZero_of_injective_algebraMap (algebraMap K (HE.Cl K)).injective
  choose B hB1 hB2 using fun p : {p : ℕ // p.Prime} => ValuationSubringExists.exists_valuationSubring_over_prime₃ (HE.Cl K) p p.2
  let f : {p : ℕ // p.Prime} → ValuationSubring K := fun p => HE.below (B p)
  have hinj : Function.Injective f := by
    intro p q hpq
    by_contra hne
    have hne' : (p : ℕ) ≠ q := fun h => hne (Subtype.ext h)
    have hmem : ((p : ℕ) : K)⁻¹ ∈ f q := by
      show _ ∈ (B q).comap (algebraMap K (HE.Cl K))
      rw [ValuationSubring.mem_comap, map_inv₀, map_natCast, ← ValuationSubring.valuation_le_one_iff,
        map_inv₀, hB2 q p p.2 hne', inv_one]
    rw [← hpq] at hmem
    have hmem' : ((p : ℕ) : HE.Cl K)⁻¹ ∈ B p := by
      have := (ValuationSubring.mem_comap).mp hmem
      rwa [map_inv₀, map_natCast] at this
    exact ValuationSubringExists.inv_not_mem (B p) _ (Nat.cast_ne_zero.mpr p.2.ne_zero) (hB1 p) hmem'
  have : Infinite {p : ℕ // p.Prime} := Nat.infinite_setOfPred_prime.to_subtype
  obtain ⟨_, ⟨p, rfl⟩, hpS⟩ := ((Set.infinite_range_of_injective hinj).sdiff hS).nonempty
  refine ⟨B p, ?_, hpS⟩
  intro htop
  apply ValuationSubringExists.inv_not_mem (B p) _ (Nat.cast_ne_zero.mpr p.2.ne_zero) (hB1 p)
  rw [htop]
  exact ValuationSubring.mem_top _

end G
end PadicSections
