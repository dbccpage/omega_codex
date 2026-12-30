import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.CompositumResidueFields.RootsInFiniteField
import Gln.AnabelianGeometry.Foundations.Valuations.CompositumResidueFields.NormalizedPolynomial

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open Polynomial

theorem exists_valuation_pow_sub_lt_one_of_root {M : Type} [Field M] (p : ℕ) (hp : p.Prime) [CharP M p]
    (v : ValuationSubring M) (K0 : Subfield M) (d D : ℕ)
    (hK : ∀ x ∈ K0, x ∈ v → v.valuation (x ^ (p ^ d) - x) < 1) (u : M) (hu : u ∈ v)
    (f : Polynomial M) (hf0 : f ≠ 0) (hfD : f.natDegree ≤ D) (hfK : ∀ i, f.coeff i ∈ K0)
    (hfu : f.eval u = 0) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ D ∧ v.valuation (u ^ (p ^ (d * j)) - u) < 1 := by
  have := Fact.mk hp
  have : CharP v p := RingHom.charP (algebraMap v M) Subtype.coe_injective p
  have : CharP (IsLocalRing.ResidueField v) p :=
    CharP.of_ringHom_of_ne_zero (IsLocalRing.residue v) p hp.ne_zero
  obtain ⟨g, hgdeg, hgK, hgv, ⟨k, hkle, hgk⟩, hgev⟩ := exists_normalized_poly_coeff_mem v K0 f hf0 hfK
  have hgD : g.natDegree ≤ D := hgdeg.trans hfD
  have hgu : g.eval u = 0 := hgev u hfu
  let g' : Polynomial v := ∑ i ∈ Finset.range (D+1), Polynomial.monomial i ⟨g.coeff i, hgv i⟩
  have hg'c : ∀ i, ((g'.coeff i : v) : M) = g.coeff i := by
    intro i
    simp only [g', Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq',
      Finset.mem_range]
    split_ifs with hi
    · rfl
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; rfl
  have hmapg : g'.map (algebraMap v M) = g := by
    ext i; rw [Polynomial.coeff_map]; exact hg'c i
  have hev : ∀ r : v, ((g'.eval r : v) : M) = g.eval (r : M) := by
    intro r
    have := Polynomial.eval₂_hom (p := g') (algebraMap v M) r
    rw [← Polynomial.eval_map, hmapg] at this
    exact this.symm
  have hg'D : g'.natDegree ≤ D := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    apply Subtype.ext
    rw [hg'c]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  let π := IsLocalRing.residue v
  let gb := g'.map π
  have hgbk : gb.coeff k = 1 := by
    simp only [gb, Polynomial.coeff_map]
    have : g'.coeff k = 1 := Subtype.ext (by rw [hg'c, hgk]; rfl)
    rw [this, map_one]
  have hgb0 : gb ≠ 0 := by
    intro h; rw [h, Polynomial.coeff_zero] at hgbk; exact zero_ne_one hgbk
  have hgbD : gb.natDegree ≤ D := (Polynomial.natDegree_map_le).trans hg'D
  have hgbc : ∀ i, (gb.coeff i) ^ (p ^ d) = gb.coeff i := by
    intro i
    simp only [gb, Polynomial.coeff_map]
    set c := g'.coeff i
    have hcK : (c : M) ∈ K0 := by rw [hg'c]; exact hgK i
    have h1 := hK (c : M) hcK c.2
    have h2 : c ^ (p ^ d) - c ∈ IsLocalRing.maximalIdeal v := by
      rw [ValuationSubring.valuation_lt_one_iff]; simpa using h1
    rw [← sub_eq_zero, ← map_pow, ← map_sub]
    exact (IsLocalRing.residue_eq_zero_iff _).mpr h2
  have hz : gb.eval (π ⟨u, hu⟩) = 0 := by
    simp only [gb]
    rw [Polynomial.eval_map, Polynomial.eval₂_hom]
    have : g'.eval ⟨u, hu⟩ = 0 := Subtype.ext (by rw [hev]; simpa using hgu)
    rw [this, map_zero]
  obtain ⟨j, hj1, hjD, hjz⟩ := exists_root_pow_eq_self_of_coeff_fixed p d D gb hgb0 hgbD hgbc _ hz
  refine ⟨j, hj1, hjD, ?_⟩
  have h3 : (⟨u, hu⟩ : v) ^ (p ^ (d * j)) - ⟨u, hu⟩ ∈ IsLocalRing.maximalIdeal v :=
    (IsLocalRing.residue_eq_zero_iff _).mp (by rw [map_sub, map_pow, hjz, sub_self])
  rw [ValuationSubring.valuation_lt_one_iff] at h3
  simpa using h3

theorem residueFiniteOfBoundedRoot_holds : ResidueFiniteOfBoundedRoot := by
  intro M _ p hp _ v K0 d D _ hK polarization_condition u hu
  obtain ⟨f, hf0, hfD, hfK, hfu⟩ := polarization_condition u
  exact exists_valuation_pow_sub_lt_one_of_root p hp v K0 d D hK u hu f hf0 hfD hfK hfu

end KummerReductionSourceData
end G
end PadicSections
