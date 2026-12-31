import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionCharZero.SubfieldModelStatements

namespace PadicSections
namespace K

open AbsoluteGrothendieck.ResiduesAndForms.C.Res Polynomial

theorem constExt_algebraMap_polynomial {k0 k : Type} [Field k0] [Field k] [Algebra k0 k] (q : k0[X]) :
    constExt k0 k (algebraMap _ (RatFunc k0) q) = algebraMap _ (RatFunc k) (q.map (algebraMap k0 k)) := by
  have h := RatFunc.map_apply_div (Polynomial.mapRingHom (algebraMap k0 k))
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (Polynomial.map_injective _ (algebraMap k0 k).injective)) q 1
  simp only [map_one, div_one, Polynomial.coe_mapRingHom] at h
  exact h

theorem RC0Desc_main (hS : ExistsSmallAlgClosedSubfield) : FunctionFieldDescentToSmallField := by
  intro k F _ _ _ _ _ hF
  obtain ⟨inst, hT, hfd⟩ := ClTorA_setup hF
  obtain ⟨α, hα⟩ := Field.exists_primitive_element (RatFunc k) F
  have hint : IsIntegral (RatFunc k) α := IsIntegral.of_finite _ _
  have hPm : (minpoly (RatFunc k) α).Monic := minpoly.monic hint
  have hPi : Irreducible (minpoly (RatFunc k) α) := minpoly.irreducible hint
  have hPd : (minpoly (RatFunc k) α).natDegree = Module.finrank (RatFunc k) F :=
    (Field.primitive_element_iff_minpoly_natDegree_eq _ α).mp hα
  classical
  obtain ⟨k0, _, _, _, _, hc, hk0⟩ := hS k ((minpoly (RatFunc k) α).support.biUnion
    (fun i => ((minpoly (RatFunc k) α).coeff i).num.coeffs ∪
      ((minpoly (RatFunc k) α).coeff i).denom.coeffs))
  have hl : minpoly (RatFunc k) α ∈ Polynomial.lifts (constExt k0 k) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    by_cases hn : (minpoly (RatFunc k) α).coeff n = 0
    · exact ⟨0, by rw [hn, map_zero]⟩
    have hmem : n ∈ (minpoly (RatFunc k) α).support := Polynomial.mem_support_iff.mpr hn
    have hlq : ∀ q : k[X], (∀ m, q.coeff m ≠ 0 → q.coeff m ∈ (minpoly (RatFunc k) α).support.biUnion
        (fun i => ((minpoly (RatFunc k) α).coeff i).num.coeffs ∪
          ((minpoly (RatFunc k) α).coeff i).denom.coeffs)) →
        ∃ q0 : k0[X], q0.map (algebraMap k0 k) = q := by
      intro q hq
      have : q ∈ Polynomial.lifts (algebraMap k0 k) := by
        rw [Polynomial.lifts_iff_coeff_lifts]
        intro m
        by_cases hm : q.coeff m = 0
        · exact ⟨0, by rw [hm, map_zero]⟩
        exact hk0 _ (hq m hm)
      exact (Polynomial.mem_lifts q).mp this
    obtain ⟨a, ha⟩ := hlq ((minpoly (RatFunc k) α).coeff n).num (fun m hm =>
      Finset.mem_biUnion.mpr ⟨n, hmem, Finset.mem_union_left _ (Polynomial.coeff_mem_coeffs hm)⟩)
    obtain ⟨b, hb⟩ := hlq ((minpoly (RatFunc k) α).coeff n).denom (fun m hm =>
      Finset.mem_biUnion.mpr ⟨n, hmem, Finset.mem_union_right _ (Polynomial.coeff_mem_coeffs hm)⟩)
    refine ⟨algebraMap _ _ a / algebraMap _ _ b, ?_⟩
    rw [map_div₀, constExt_algebraMap_polynomial, constExt_algebraMap_polynomial, ha, hb, RatFunc.num_div_denom]
  obtain ⟨P0, hP0, -, hP0m⟩ := Polynomial.lifts_and_degree_eq_and_monic hl hPm
  have hP0i : Irreducible P0 :=
    Polynomial.Monic.irreducible_of_irreducible_map (φ := constExt k0 k) P0 hP0m (hP0 ▸ hPi)
  have : Fact (Irreducible P0) := ⟨hP0i⟩
  have hdeg : P0.natDegree = (minpoly (RatFunc k) α).natDegree := by
    rw [← hP0, hP0m.natDegree_map]
  have hev : P0.eval₂ ((algebraMap (RatFunc k) F).comp (constExt k0 k)) α = 0 := by
    rw [← Polynomial.eval₂_map, hP0, ← Polynomial.aeval_def, minpoly.aeval]
  refine ⟨inst, hfd, hT, k0, AdjoinRoot P0, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, (AdjoinRoot.powerBasis hP0m.ne_zero).finite,
    inferInstance, inferInstance, AdjoinRoot.lift _ α hev, ⟨?_, ?_, ?_⟩, hc⟩
  · intro g
    rw [AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of, RingHom.comp_apply]
  · intro c
    rw [IsScalarTower.algebraMap_apply k0 (RatFunc k0) (AdjoinRoot P0),
      IsScalarTower.algebraMap_apply k (RatFunc k) F, AdjoinRoot.algebraMap_eq,
      AdjoinRoot.lift_of, RingHom.comp_apply]
    congr 1
    have h0 : algebraMap k0 (RatFunc k0) c = algebraMap k0[X] (RatFunc k0) (Polynomial.C c) := by
      rw [IsScalarTower.algebraMap_apply k0 k0[X] (RatFunc k0), Polynomial.algebraMap_eq]
    have h1 : algebraMap k (RatFunc k) (algebraMap k0 k c) =
        algebraMap k[X] (RatFunc k) (Polynomial.C (algebraMap k0 k c)) := by
      rw [IsScalarTower.algebraMap_apply k k[X] (RatFunc k), Polynomial.algebraMap_eq]
    rw [h0, h1, constExt_algebraMap_polynomial, Polynomial.map_C]
  · rw [(AdjoinRoot.powerBasis hP0m.ne_zero).finrank, AdjoinRoot.powerBasis_dim, hdeg, hPd]

end K
end PadicSections
