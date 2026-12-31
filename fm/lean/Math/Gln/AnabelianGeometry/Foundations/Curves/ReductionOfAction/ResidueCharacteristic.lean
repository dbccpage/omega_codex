import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerMatching.ConstantField

noncomputable section

namespace PadicSections
namespace G
namespace ConstantFieldCharacteristic

open B

variable {K : Type} [Field K] {p : ℕ}

theorem kSet_mem_u (u : ValuationSubring (HE.Cl K)) {x : HE.Cl K} (hx : x ∈ HE.kSet (K := K) p)
    (hp : p.Prime) : x ∈ u := by
  obtain ⟨n, hn, hc⟩ := hx
  rw [← u.valuation_le_one_iff]
  by_contra h
  push Not at h
  have h1 : 1 < p ^ n := Nat.one_lt_pow (by omega) hp.one_lt
  have h2 : u.valuation x ^ 1 < u.valuation x ^ (p ^ n) := pow_lt_pow_right₀ h h1
  have h3 : u.valuation (x ^ (p ^ n)) = u.valuation x ^ (p ^ n) := map_pow _ _ _
  rw [hc] at h3
  rw [pow_one, ← h3] at h2
  exact lt_irrefl _ h2

theorem constantField_mem_valuationSubring₂ (hp : p.Prime) (hc : CharP (HE.Cl K) p) (u : ValuationSubring (HE.Cl K))
    (c : HR.kF (K := K) p) : (c : HE.Cl K) ∈ u :=
  kSet_mem_u u (HR.FrobeniusFixedConstants.mem_kF hp hc c.2) hp

theorem valuation_constantField (hp : p.Prime) (hc : CharP (HE.Cl K) p) (u : ValuationSubring (HE.Cl K))
    (c : HR.kF (K := K) p) (h : u.valuation (c : HE.Cl K) < 1) : c = 0 := by
  by_contra hne
  have hc0 : (c : HE.Cl K) ≠ 0 := fun h0 => hne (Subtype.ext h0)
  have h1 := constantField_mem_valuationSubring₂ hp hc u c⁻¹
  rw [← u.valuation_le_one_iff] at h1
  have : ((c⁻¹ : HR.kF (K := K) p) : HE.Cl K) = (c : HE.Cl K)⁻¹ := by simp
  rw [this, map_inv₀] at h1
  have h0 : 0 < u.valuation (c : HE.Cl K) := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).mpr hc0
  rw [inv_le_one₀ h0] at h1
  exact absurd h (not_lt.mpr h1)

theorem galois_apply_mem_constantField₂ (g : HE.GK K) (hp : p.Prime) (hc : CharP (HE.Cl K) p) (c : HR.kF (K := K) p) :
    g (c : HE.Cl K) ∈ HR.kF (K := K) p := by
  obtain ⟨n, hn, hx⟩ := HR.FrobeniusFixedConstants.mem_kF hp hc c.2
  apply Subfield.subset_closure
  exact ⟨n, hn, by rw [← map_pow, hx]⟩

theorem frobenius_apply_constantField₂ (hp : p.Prime) (hc : CharP (HE.Cl K) p) (g : HE.GK K) (u : ValuationSubring (HE.Cl K))
    (d : ℕ) (hg : HE.Fr p g u d) (c : HR.kF (K := K) p) : g (c : HE.Cl K) = (c : HE.Cl K) ^ (p ^ d) := by
  have h := hg.2.2 _ (constantField_mem_valuationSubring₂ hp hc u c)
  have : (⟨g c, galois_apply_mem_constantField₂ g hp hc c⟩ : HR.kF (K := K) p) - c ^ (p ^ d) = 0 := valuation_constantField hp hc u _ (by
    have e : (((⟨g c, galois_apply_mem_constantField₂ g hp hc c⟩ : HR.kF (K := K) p) - c ^ (p ^ d) : HR.kF (K := K) p) : HE.Cl K) =
        g c - (c : HE.Cl K) ^ (p ^ d) := by simp
    rw [e]; exact h)
  have := congrArg (fun x : HR.kF (K := K) p => (x : HE.Cl K)) (sub_eq_zero.mp this)
  simpa using this

theorem charP_constantField₃ (hc : CharP (HE.Cl K) p) : CharP (HR.kF (K := K) p) p := by
  refine ⟨fun x => ?_⟩
  rw [← CharP.cast_eq_zero_iff (HE.Cl K) p x, ← map_natCast (HR.kF (K := K) p).subtype x,
    map_eq_zero_iff _ (HR.kF (K := K) p).subtype_injective]

theorem ringChar_constantField (hc : CharP (HE.Cl K) p) : ringChar (HR.kF (K := K) p) = p := by
  have := charP_constantField₃ hc
  exact ringChar.eq _ p

theorem l_ne (hc : CharP (HE.Cl K) p) (hp : p.Prime) {l : ℕ} (hl : l.Prime) (hpl : p ≠ l) :
    (l : HR.kF (K := K) p) ≠ 0 := by
  have := charP_constantField₃ hc
  rw [Ne, CharP.cast_eq_zero_iff _ p]
  intro h
  exact hpl ((Nat.prime_dvd_prime_iff_eq hp hl).mp h)

end ConstantFieldCharacteristic
end G
end PadicSections
