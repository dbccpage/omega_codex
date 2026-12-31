import Gln.ForMathlib.Field.Adjoin
import Gln.ForMathlib.Field.Transcendence.Dimension
import Gln.ForMathlib.Polynomial.Divisibility.Relations

open MvPolynomial Set IntermediateField

namespace AlgebraicIndependent

variable {k L ι : Type*} [Field k] [Field L] [Algebra k L] {z : ι → L} {θ : L}
  (hz : AlgebraicIndependent k z)
include hz

theorem map_minpoly_eq_of_irreducible {P : Polynomial (MvPolynomial ι k)} (hP : Irreducible P)
    (root : P.eval₂ (aeval z).toRingHom θ = 0) :
    (minpoly (IntermediateField.adjoin k (range z)) θ).map (algebraMap _ L) =
      P.map (aeval z).toRingHom * .C (aeval z P.leadingCoeff)⁻¹ := by
  let R := MvPolynomial ι k
  let E := IntermediateField.adjoin k (range z)
  let z' (i) : E := ⟨z i, subset_adjoin k _ ⟨i, rfl⟩⟩
  algebraize [(aeval (R := k) z').toRingHom, (aeval (R := k) z).toRingHom]
  have : IsScalarTower R E L := .of_algebraMap_eq (aeval_algebraMap_apply L z')
  have : IsFractionRing R E :=
    (aeval z').isFractionRing_of_adjoin_eq_top (hz.of_comp E.val) (adjoin_range_coord_eq_top k z)
      (range_subset_iff.2 fun i ↦ ⟨X i, aeval_X ..⟩)
  have primitive : P.IsPrimitive :=
    hP.isPrimitive (P.natDegree_pos_of_eval₂_root hP.ne_zero _ root hz.eq_zero_of_aeval_eq_zero).ne'
  have irreducible : Irreducible (P.map (algebraMap R E)) :=
    primitive.irreducible_iff_irreducible_map_fraction_map.1 hP
  rw [← minpoly.eq_of_irreducible irreducible (by simpa),
    P.leadingCoeff_map_of_injective (IsFractionRing.injective R E), Polynomial.map_mul, P.map_map,
    Polynomial.map_C, map_inv₀, ← IsScalarTower.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
  rfl

theorem natDegree_minpoly_eq_degreeOf {F : MvPolynomial (Option ι) k} (hF : Irreducible F)
    (root : aeval (Option.elim · θ z) F = 0) :
    (minpoly (IntermediateField.adjoin k (range z)) θ).natDegree = F.degreeOf none := by
  have irreducible := hF.map (optionEquivLeft k ι)
  rw [aeval_optionElim, Polynomial.eval_map] at root
  rw [← Polynomial.natDegree_map (algebraMap _ L),
    hz.map_minpoly_eq_of_irreducible irreducible root,
    Polynomial.natDegree_mul_C (by simpa [map_eq_zero_iff _ hz] using irreducible.ne_zero),
    Polynomial.natDegree_map_eq_of_injective hz, natDegree_optionEquivLeft]

end AlgebraicIndependent
