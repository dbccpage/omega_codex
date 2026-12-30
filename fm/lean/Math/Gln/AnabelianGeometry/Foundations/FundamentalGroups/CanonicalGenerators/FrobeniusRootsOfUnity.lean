import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusOnRootsOfUnity

variable {K : Type} [Field K]

theorem val_root {u : ValuationSubring (HE.Cl K)} {N : ℕ} (hN : 0 < N) {ζ : HE.Cl K}
    (hζ : ζ ^ N = 1) : u.valuation ζ = 1 := by
  have h1 : u.valuation ζ ^ N = 1 := by rw [← map_pow, hζ, map_one]
  rcases lt_trichotomy (u.valuation ζ) 1 with h | h | h
  · exact absurd h1 (ne_of_lt (pow_lt_one₀ zero_le h (by omega)))
  · exact h
  · exact absurd h1 (ne_of_gt (one_lt_pow₀ h (by omega)))

theorem one_add_pow {R : Type} [CommRing R] (d : R) (j : ℕ) :
    ∃ r ∈ Subring.closure ({d} : Set R), (1 + d) ^ j = 1 + d * r := by
  induction j with
  | zero => exact ⟨0, Subring.zero_mem _, by simp⟩
  | succ j ih =>
    obtain ⟨r, hr, e⟩ := ih
    refine ⟨1 + r + d * r, ?_, by rw [pow_succ, e]; ring⟩
    exact Subring.add_mem _ (Subring.add_mem _ (Subring.one_mem _) hr)
      (Subring.mul_mem _ (Subring.subset_closure rfl) hr)

theorem eq_of_near {u : ValuationSubring (HE.Cl K)} {N : ℕ} (hN0 : 0 < N)
    (hN : u.valuation (N : HE.Cl K) = 1) {x y : HE.Cl K} (hx : x ^ N = 1) (hy : y ^ N = 1)
    (h : u.valuation (x - y) < 1) : x = y := by
  have hy0 : y ≠ 0 := by rintro rfl; rw [zero_pow (by omega)] at hy; exact zero_ne_one hy
  have hvy := val_root (u := u) hN0 hy
  set w := x / y with hw
  have hwN : w ^ N = 1 := by rw [hw, div_pow, hx, hy, div_one]
  set d := w - 1 with hd
  have hvd : u.valuation d < 1 := by
    have : d = (x - y) / y := by rw [hd, hw]; field_simp
    rw [this, map_div₀, hvy, div_one]; exact h
  have hdu : d ∈ u := (u.valuation_le_one_iff d).1 hvd.le
  by_contra hne
  have hw1 : w ≠ 1 := by
    intro h1; apply hne; rw [hw, div_eq_one_iff_eq hy0] at h1; exact h1
  have hsum : ∑ j ∈ Finset.range N, w ^ j = 0 := by
    have := geom_sum_mul w N
    rw [hwN, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hw1)
  choose r hr e using fun j => one_add_pow d j
  have hcl : Subring.closure ({d} : Set (HE.Cl K)) ≤ u.toSubring :=
    Subring.closure_le.2 (Set.singleton_subset_iff.2 hdu)
  have hwd : w = 1 + d := by rw [hd]; ring
  have e2 : ∑ j ∈ Finset.range N, w ^ j = N + d * ∑ j ∈ Finset.range N, r j := by
    rw [Finset.mul_sum, hwd]
    simp_rw [e]
    rw [Finset.sum_add_distrib]
    simp
  have hR : ∑ j ∈ Finset.range N, r j ∈ u := u.toSubring.sum_mem fun j _ => hcl (hr j)
  have e3 : (N : HE.Cl K) = -(d * ∑ j ∈ Finset.range N, r j) := by
    rw [hsum] at e2; linear_combination -e2
  have : u.valuation (N : HE.Cl K) < 1 := by
    rw [e3, Valuation.map_neg, map_mul]
    calc u.valuation d * u.valuation (∑ j ∈ Finset.range N, r j) ≤ u.valuation d * 1 :=
          by gcongr; exact (u.valuation_le_one_iff _).2 hR
      _ < 1 := by rw [mul_one]; exact hvd
  rw [hN] at this; exact lt_irrefl _ this

theorem fr_root {p n N : ℕ} {g : HE.GK K} {u : ValuationSubring (HE.Cl K)} (h : HE.Fr p g u n)
    (hN0 : 0 < N) (hN : u.valuation (N : HE.Cl K) = 1) {ζ : HE.Cl K} (hζ : ζ ^ N = 1) :
    g ζ = ζ ^ (p ^ n) := by
  have hmem : ζ ∈ u := (u.valuation_le_one_iff ζ).1 (val_root hN0 hζ).le
  refine eq_of_near hN0 hN (by rw [← map_pow, hζ, map_one]) ?_ (h.2.2 ζ hmem)
  rw [← pow_mul, mul_comm, pow_mul, hζ, one_pow]

theorem valN {p : ℕ} [Fact p.Prime] [CharP (HE.Cl K) p] (u : ValuationSubring (HE.Cl K)) {N : ℕ}
    (hN : (N : HE.Cl K) ≠ 0) : u.valuation (N : HE.Cl K) = 1 := by
  have hp := (Fact.out : p.Prime)
  have hZ : (N : ZMod p) ≠ 0 := by
    intro h0; apply hN
    have := congrArg (ZMod.castHom (dvd_refl p) (HE.Cl K)) h0
    rwa [map_natCast, map_zero] at this
  have h1 : (N : HE.Cl K) ^ (p - 1) = 1 := by
    have := congrArg (ZMod.castHom (dvd_refl p) (HE.Cl K)) (ZMod.pow_card_sub_one_eq_one hZ)
    rwa [map_pow, map_natCast, map_one] at this
  exact val_root (by have := hp.two_le; omega) h1

theorem inert_of_fr {p n : ℕ} [Fact p.Prime] [CharP (HE.Cl K) p] {g h : HE.GK K}
    {u : ValuationSubring (HE.Cl K)} (hg : HE.Fr p g u n) (hh : HE.Fr p h u n) :
    HE.InertAt (g⁻¹ * h) u := by
  have key : ∀ a, (g⁻¹ * h) a = g.symm (h a) := fun a => rfl
  refine ⟨fun a => ?_, fun a ha => ?_⟩
  · rw [key, ← hg.2.1 (g.symm (h a)), AlgEquiv.apply_symm_apply, hh.2.1]
  · rw [key]
    set x := g.symm (h a) with hx
    have hxu : x ∈ u := by rw [hx, ← hg.2.1, AlgEquiv.apply_symm_apply, hh.2.1]; exact ha
    have h1 := hg.2.2 x hxu
    rw [hx, AlgEquiv.apply_symm_apply, ← hx] at h1
    have h2 := hh.2.2 a ha
    have h3 : u.valuation ((x - a) ^ (p ^ n)) < 1 := by
      rw [sub_pow_char_pow]
      have : x ^ p ^ n - a ^ p ^ n = (h a - a ^ p ^ n) - (h a - x ^ p ^ n) := by ring
      rw [this]
      exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h2 h1)
    rw [map_pow] at h3
    by_contra hc
    push Not at hc
    exact absurd h3 (not_lt.2 (one_le_pow₀ hc))

end FrobeniusOnRootsOfUnity
end G
end PadicSections

end
