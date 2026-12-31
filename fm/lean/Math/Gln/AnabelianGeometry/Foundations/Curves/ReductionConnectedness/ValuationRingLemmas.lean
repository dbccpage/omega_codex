import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReductionConnectedness.PlaceOverMaximalIdeal
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PoleDegree
import Gln.AnabelianGeometry.Foundations.Curves.JetsAtPlace.PBasisDifferentials

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

theorem GrdNineCIdA_algCl {k₁ : Type} [Field k₁] [IsAlgClosed k₁] (O : ValuationSubring k₁) :
    IsAlgClosed (IsLocalRing.ResidueField O) := by
  refine IsAlgClosed.of_exists_root _ (fun f hf hirr => ?_)
  have hl : f ∈ Polynomial.lifts (IsLocalRing.residue O) :=
    Polynomial.map_surjective _ IsLocalRing.residue_surjective f
  obtain ⟨g, hgf, hgdeg, hgm⟩ := Polynomial.lifts_and_degree_eq_and_monic hl hf
  have hdeg : (g.map (algebraMap O k₁)).degree ≠ 0 := by
    rw [hgm.degree_map, hgdeg]
    exact (Polynomial.degree_pos_of_irreducible hirr).ne'
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root _ hdeg
  have hint : IsIntegral O α := ⟨g, hgm, by rw [← Polynomial.eval_map]; exact hα⟩
  obtain ⟨a, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := O) (K := k₁)).1 hint
  refine ⟨IsLocalRing.residue O a, ?_⟩
  have h0 : g.eval a = 0 := by
    have e := hα
    rw [Polynomial.IsRoot, Polynomial.eval_map, Polynomial.eval₂_hom] at e
    exact (map_eq_zero_iff _ (fun x y h => Subtype.ext h)).1 e
  rw [← hgf, Polynomial.eval_map, Polynomial.eval₂_hom, h0, map_zero]

end G
end PadicSections

namespace PadicSections
namespace G

theorem GrdNineCIdA_monic {F : Type} [Field F] (V : ValuationSubring F) (x : F) (m : ℕ)
    (s : Fin m → F) (hs : ∀ j, s j ∈ V) (h : x ^ m + ∑ j, s j * x ^ (j : ℕ) = 0) : x ∈ V := by
  by_contra hx
  have h1 : 1 < V.valuation x := by
    rw [← not_le]; exact fun h' => hx ((V.valuation_le_one_iff x).1 h')
  have hx0 : x ^ m ≠ 0 := by
    apply pow_ne_zero; rintro rfl; exact hx V.zero_mem
  have hlt : V.valuation (∑ j, s j * x ^ (j : ℕ)) < V.valuation (x ^ m) := by
    apply Valuation.map_sum_lt _ ((Valuation.ne_zero_iff _).2 hx0)
    intro j _
    rw [map_mul, map_pow, map_pow]
    calc V.valuation (s j) * V.valuation x ^ (j : ℕ) ≤ 1 * V.valuation x ^ (j : ℕ) :=
          mul_le_mul_of_nonneg_right ((V.valuation_le_one_iff _).2 (hs j)) zero_le'
      _ = V.valuation x ^ (j : ℕ) := one_mul _
      _ < V.valuation x ^ m := pow_lt_pow_right₀ h1 j.2
  have e : x ^ m = -∑ j, s j * x ^ (j : ℕ) := eq_neg_of_add_eq_zero_left h
  rw [e, Valuation.map_neg] at hlt
  exact lt_irrefl _ hlt

end G
end PadicSections
