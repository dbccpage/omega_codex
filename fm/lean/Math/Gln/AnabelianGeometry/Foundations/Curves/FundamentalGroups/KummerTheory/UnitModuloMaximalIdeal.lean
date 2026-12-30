import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FundamentalGroups.KummerTheory.RootsOfUnity

noncomputable section

open Polynomial

namespace PadicSections
namespace K
namespace PrincipalUnitRootFixed

open ConstantRootsOfUnity

theorem core {Om F E : Type} [Field Om] [Field F] [Field E] [Algebra Om F] [Algebra F E]
    [IsAlgClosed Om] [CharZero Om]
    (W : ValuationSubring E) (hW : ∀ c : Om, algebraMap F E (algebraMap Om F c) ∈ W)
    (σ : E ≃ₐ[F] E) (hσ : ∀ a, σ a ∈ W ↔ a ∈ W) (n : ℕ) (hn : 0 < n) (u ζ : E)
    (hu : W.valuation (u ^ n - 1) < 1) (hζ : ζ ^ n = 1) (hσu : σ u = ζ * u) : ζ = 1 := by
  set φ : Om →+* E := (algebraMap F E).comp (algebraMap Om F) with hφ
  have hfix : ∀ z : E, z ^ n = 1 → σ z = z ∧ ∃ c : Om, φ c = z := by
    intro z hz
    obtain ⟨c, hc⟩ := rootConst φ n hn z hz
    refine ⟨?_, c, hc⟩
    rw [← hc]
    exact σ.commutes (algebraMap Om F c)
  have hvu : W.valuation u = 1 := valuation_eq_one_of_pow_sub_one_lt_one W u n hn.ne' hu
  obtain ⟨ξ, hξ⟩ := prim Om n hn
  have hξE := hξ.map_of_injective φ.injective
  have hprod := X_pow_sub_one_eq_prod hn hξE
  have hev : u ^ n - 1 = ∏ z ∈ nthRootsFinset n (1 : E), (u - z) := by
    have := congrArg (Polynomial.eval u) hprod
    simpa [eval_prod] using this
  have hex : ∃ z ∈ nthRootsFinset n (1 : E), W.valuation (u - z) < 1 := by
    by_contra hcon
    push_neg at hcon
    have hall : ∀ z ∈ nthRootsFinset n (1 : E), W.valuation (u - z) = 1 := by
      intro z hz
      refine le_antisymm ?_ (hcon z hz)
      have hz1 : z ^ n = 1 := (mem_nthRootsFinset hn (1 : E)).1 hz
      have hvz : W.valuation z = 1 :=
        eq_of_pow_eq_pow_linearOrdered _ _ n hn.ne' (by rw [← map_pow, hz1, map_one, one_pow])
      exact (Valuation.map_sub _ _ _).trans (max_le hvu.le hvz.le)
    rw [hev, map_prod, Finset.prod_eq_one hall] at hu
    exact lt_irrefl _ hu
  obtain ⟨z, hz, hvz⟩ := hex
  have hz1 : z ^ n = 1 := (mem_nthRootsFinset hn (1 : E)).1 hz
  obtain ⟨hσz, -⟩ := hfix z hz1
  have hσlt : W.valuation (σ (u - z)) < 1 := by
    rw [vlt] at hvz ⊢
    rcases hvz with h | h
    · left; rw [h, map_zero]
    · right; rwa [← map_inv₀, hσ]
  rw [map_sub, hσu, hσz] at hσlt
  have hd : W.valuation ((ζ - 1) * u) < 1 := by
    have he : (ζ - 1) * u = (ζ * u - z) - (u - z) := by ring
    rw [he]
    exact (Valuation.map_sub _ _ _).trans_lt (max_lt hσlt hvz)
  rw [map_mul, hvu, mul_one] at hd
  obtain ⟨-, c, hc⟩ := hfix ζ hζ
  by_contra hne
  rw [vlt] at hd
  rcases hd with h | h
  · exact hne (sub_eq_zero.1 h)
  · apply h
    rw [← hc, ← map_one φ, ← map_sub, ← map_inv₀]
    exact hW _

end PrincipalUnitRootFixed
end K
end PadicSections

end
