import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerHurwitz.Basic

namespace PadicSections
namespace G

open B

theorem exists_isPrimitiveRoot_of_natCast_ne_zero₂ {k : Type} [Field k] [IsAlgClosed k] {l : ℕ} (hlk : (l : k) ≠ 0) :
    ∃ ze : k, IsPrimitiveRoot ze l := by
  have : NeZero (l : k) := ⟨hlk⟩
  exact HasEnoughRootsOfUnity.exists_primitiveRoot k l

theorem exists_algEquiv_apply_eq_rootOfUnity_mul₂ {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra F E]
    [Algebra k E] [IsScalarTower k F E] {l : ℕ} (hl : l.Prime) {f : F}
    (hf : ∀ b : F, b ^ l ≠ f) {y : E} (hy : y ^ l = algebraMap F E f)
    (hadj : IntermediateField.adjoin F {y} = ⊤) {ze : k} (hze : ze ^ l = 1) :
    ∃ ta : E ≃ₐ[F] E, ta y = algebraMap k E ze * y := by
  have hi := isIntegral_of_pow_prime_eq_algebraMap hl hy
  obtain ⟨hfd, -⟩ := finrank_eq_prime_of_adjoin_root hl hf hy hadj
  set pb := IntermediateField.adjoin.powerBasis hi
  have hroot : Polynomial.aeval (algebraMap k E ze * y) (minpoly F pb.gen) = 0 := by
    rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.minpoly_gen, minpoly_eq_X_pow_sub_C_of_prime hl hf hy]
    simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, mul_pow, hy]
    rw [← map_pow, hze, map_one, one_mul, sub_self]
  let φ0 : IntermediateField.adjoin F {y} →ₐ[F] E := pb.lift _ hroot
  let e1 : E ≃ₐ[F] IntermediateField.adjoin F {y} :=
    (IntermediateField.topEquiv (F := F) (E := E)).symm.trans (IntermediateField.equivOfEq hadj.symm)
  let φ : E →ₐ[F] E := φ0.comp e1.toAlgHom
  have hb := Algebra.IsAlgebraic.algHom_bijective φ
  refine ⟨AlgEquiv.ofBijective φ hb, ?_⟩
  show φ0 (e1 y) = _
  have : e1 y = pb.gen := by
    rw [IntermediateField.adjoin.powerBasis_gen]; rfl
  rw [this, PowerBasis.lift_gen]

end G
end PadicSections
