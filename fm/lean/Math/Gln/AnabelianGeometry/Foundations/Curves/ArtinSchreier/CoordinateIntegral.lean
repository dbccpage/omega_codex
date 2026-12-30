import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreier.Points
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
noncomputable section
open Classical Polynomial
namespace PadicSections.G.ArtinSchreierPicard.ArtinSchreierCoordinateIntegral
open PadicSections.B PadicSections.G.ArtinSchreierPicard PadicSections.G.ArtinSchreierPicard.ArtinSchreierExistence₂

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem res (U : HPlace k F) (hd : U.deg = 1) (x : F) (hx : x ∈ U.1) :
    ∃ c : k, U.1.valuation (x - algebraMap k F c) < 1 := by
  unfold HPlace.deg at hd
  have h1 : (Submodule.Quotient.mk (⟨1, U.1.one_mem⟩ : U.ring) : U.ring ⧸ (U.max).comap U.ring.subtype) ≠ 0 := by
    rw [Ne, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    change ¬ U.1.valuation 1 < 1
    rw [map_one]; exact lt_irrefl 1
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ h1).1 hd (Submodule.Quotient.mk ⟨x, hx⟩)
  refine ⟨c, ?_⟩
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, Submodule.mem_comap] at hc
  change U.1.valuation (c • (1 : F) - x) < 1 at hc
  rwa [Algebra.smul_def, mul_one, Valuation.map_sub_swap] at hc

theorem valuation_const_eq_one (U : HPlace k F) (c : k) (hc : c ≠ 0) : U.1.valuation (algebraMap k F c) = 1 := by
  apply le_antisymm ((U.1.valuation_le_one_iff _).2 (U.2.1 c))
  have := (U.1.valuation_le_one_iff _).2 (U.2.1 c⁻¹)
  rw [map_inv₀ (algebraMap k _), map_inv₀] at this
  exact (inv_le_one₀ (by rw [zero_lt_iff, Valuation.ne_zero_iff]; exact (_root_.map_ne_zero _).2 hc)).1 this

theorem small (U : HPlace k F) (l : ℕ) (hl : 2 ≤ l) (x : F) (hx : U.1.valuation x < 1) :
    U.1.valuation (x ^ l - x) = U.1.valuation x := by
  by_cases h0 : x = 0
  · subst h0; simp [zero_pow (by omega : l ≠ 0)]
  have hpos : 0 < U.1.valuation x := by rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 h0
  have hlt : U.1.valuation (x ^ l) < U.1.valuation x := by
    rw [map_pow]; exact pow_lt_self_of_lt_one₀ hpos hx (by omega)
  rw [Valuation.map_sub_swap]; exact Valuation.map_sub_eq_of_lt_left _ hlt

theorem ident {l : ℕ} {Y w : F} (hA : IsArtinSchreierCurve (k := k) l Y w) (a : k) (ha : a ^ l = a) :
    (w - algebraMap k F a) ^ l - (w - algebraMap k F a) = Y ^ 2 := by
  haveI := hA.2.2.1
  haveI : Fact l.Prime := ⟨hA.1⟩
  haveI : CharP F l := charP_of_injective_algebraMap (algebraMap k F).injective l
  rw [sub_pow_char, ← map_pow, ha, ← hA.2.2.2.2.2.2]; ring

theorem wmem {l : ℕ} {Y w : F} (hA : IsArtinSchreierCurve (k := k) l Y w) (U : HPlace k F) (hY : Y ∈ U.1) : w ∈ U.1 := by
  by_contra hw
  have h1 : 1 < U.1.valuation w := by rw [← not_le, U.1.valuation_le_one_iff]; exact hw
  have h2 : U.1.valuation w < U.1.valuation (w ^ l) := by
    rw [map_pow]; exact lt_self_pow₀ h1 (by have := hA.1.two_le; omega)
  have h3 := Valuation.map_sub_eq_of_lt_left U.1.valuation h2
  rw [hA.2.2.2.2.2.2] at h3
  have h4 : U.1.valuation (Y ^ 2) ≤ 1 := (U.1.valuation_le_one_iff _).2 (pow_mem hY 2)
  rw [h3] at h4
  exact absurd h4 (not_le.2 (lt_trans h1 h2))
end PadicSections.G.ArtinSchreierPicard.ArtinSchreierCoordinateIntegral
