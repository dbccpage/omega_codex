import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.Statements.GenusZeroDecomposition
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerMatching.ConstantSubfield

noncomputable section

namespace PadicSections
namespace G
namespace FamCut

open B HR

variable {K : Type} [Field K] {p : ℕ}

theorem algebraicConstants_kF_eq [Fact p.Prime] [CharP (HE.Cl K) p] :
    kF (K := K) p = ConstantSubfieldAlgClosed.kSub (F := K) p := by
  unfold kF
  have : HE.kSet (K := K) p = (ConstantSubfieldAlgClosed.kSub (F := K) p : Set (HE.Cl K)) := rfl
  rw [this, Subfield.closure_eq]

theorem algebraicConstants_kSet' [Fact p.Prime] [CharP (HE.Cl K) p] {y : HE.Cl K} (hy : y ∈ kF (K := K) p) :
    y ∈ HE.kSet (K := K) p := by
  rw [algebraicConstants_kF_eq] at hy
  exact hy

theorem algebraicConstants_kSet [Fact p.Prime] [CharP (HE.Cl K) p] (x : kF (K := K) p) :
    (x : HE.Cl K) ∈ HE.kSet (K := K) p := algebraicConstants_kSet' x.2

theorem algebraicConstants_map' [Fact p.Prime] [CharP (HE.Cl K) p] (g : HE.GK K) {y : HE.Cl K}
    (hy : y ∈ kF (K := K) p) : g y ∈ kF (K := K) p := by
  have h : g y ∈ HE.kSet (K := K) p := by
    obtain ⟨n, hn, hx⟩ := algebraicConstants_kSet' hy
    exact ⟨n, hn, by rw [← map_pow, hx]⟩
  rw [algebraicConstants_kF_eq]
  exact h

theorem algebraicConstants_map [Fact p.Prime] [CharP (HE.Cl K) p] (g : HE.GK K) (x : kF (K := K) p) :
    g x ∈ kF (K := K) p := algebraicConstants_map' g x.2

theorem valuation_eq_one_of_mem_constants₂ (hp : p.Prime) (u : ValuationSubring (HE.Cl K)) {c : HE.Cl K}
    (hc : c ∈ HE.kSet (K := K) p) (h0 : c ≠ 0) : u.valuation c = 1 := by
  obtain ⟨n, hn, hcn⟩ := hc
  have h2 : 2 ≤ p ^ n := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  obtain ⟨m, hm⟩ : ∃ m, p ^ n = m + 2 := ⟨p ^ n - 2, by omega⟩
  have hc1 : c ^ (m + 1) = 1 := by
    have : c ^ (m + 1) * c = 1 * c := by rw [← pow_succ, one_mul, ← hm, hcn]
    exact mul_right_cancel₀ h0 this
  have hv : u.valuation c ^ (m + 1) = 1 := by rw [← map_pow, hc1, map_one]
  rcases lt_trichotomy (u.valuation c) 1 with h | h | h
  · exfalso
    have : u.valuation c ^ (m + 1) < 1 := pow_lt_one₀ zero_le h (by omega)
    rw [hv] at this; exact lt_irrefl _ this
  · exact h
  · exfalso
    have : 1 < u.valuation c ^ (m + 1) := one_lt_pow₀ h (by omega)
    rw [hv] at this; exact lt_irrefl _ this

theorem constants_mem_valuationSubring₂ [Fact p.Prime] [CharP (HE.Cl K) p] (u : ValuationSubring (HE.Cl K))
    (x : kF (K := K) p) : (x : HE.Cl K) ∈ u := by
  rw [← ValuationSubring.valuation_le_one_iff]
  by_cases h0 : (x : HE.Cl K) = 0
  · rw [h0, map_zero]; exact zero_le
  · rw [valuation_eq_one_of_mem_constants₂ (Fact.out) u (algebraicConstants_kSet x) h0]

theorem constants_eq_of_valuation_sub_lt_one [Fact p.Prime] [CharP (HE.Cl K) p] (u : ValuationSubring (HE.Cl K))
    {a b : HE.Cl K} (ha : a ∈ HE.kSet (K := K) p) (hb : b ∈ HE.kSet (K := K) p)
    (h : u.valuation (a - b) < 1) : a = b := by
  by_contra hne
  have hs : a - b ∈ HE.kSet (K := K) p := by
    have := (ConstantSubfieldAlgClosed.kSub (F := K) p).sub_mem ha hb
    exact this
  rw [valuation_eq_one_of_mem_constants₂ (Fact.out) u hs (sub_ne_zero.mpr hne)] at h
  exact lt_irrefl _ h

theorem inertAt_fixes_constants₂ [Fact p.Prime] [CharP (HE.Cl K) p] {g : HE.GK K}
    {u : ValuationSubring (HE.Cl K)} (hi : HE.InertAt g u) (x : kF (K := K) p) :
    g x = x := by
  have hx := algebraicConstants_kSet x
  have hgx : g x ∈ HE.kSet (K := K) p := by
    obtain ⟨n, hn, h⟩ := hx; exact ⟨n, hn, by rw [← map_pow, h]⟩
  exact constants_eq_of_valuation_sub_lt_one u hgx hx (hi.2 _ (constants_mem_valuationSubring₂ u x))

theorem frobenius_apply_constants [Fact p.Prime] [CharP (HE.Cl K) p] {g : HE.GK K}
    {u : ValuationSubring (HE.Cl K)} {d : ℕ} (hF : HE.Fr p g u d) (x : kF (K := K) p) :
    g x = (x : HE.Cl K) ^ (p ^ d) := by
  have hx := algebraicConstants_kSet x
  have hgx : g x ∈ HE.kSet (K := K) p := by
    obtain ⟨n, hn, h⟩ := hx; exact ⟨n, hn, by rw [← map_pow, h]⟩
  have hxp : (x : HE.Cl K) ^ (p ^ d) ∈ HE.kSet (K := K) p :=
    (ConstantSubfieldAlgClosed.kSub (F := K) p).pow_mem hx _
  exact constants_eq_of_valuation_sub_lt_one u hgx hxp (hF.2.2 _ (constants_mem_valuationSubring₂ u x))

end FamCut
end G
end PadicSections
