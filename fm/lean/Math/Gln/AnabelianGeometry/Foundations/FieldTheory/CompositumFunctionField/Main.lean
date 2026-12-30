import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.CompositumFunctionField.Constants

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open HE Polynomial FrobeniusFixedAlgebraic GaloisClosureFinite FiniteGenerationAscent GaloisClosureConstants
  ConstantCompositumFinite CompositumConstantField

theorem compositumConstants_proof : CompositumConstants := by
  intro p K' _ K2 k _ _ y hb
  have hb' := hb
  obtain ⟨hp, hk, hch, hfun, hfd, hy, hsep⟩ := hb'
  haveI : Fact p.Prime := ⟨hp⟩
  haveI := hk
  haveI := hfd
  haveI : FiniteDimensional K' (galoisClosureOverAdjoin K2 k y) := finiteDimensional_galoisClosureOverAdjoin K2 k y hfun.1 hsep
  have hCl : CharP (Cl K') p := (RingHom.charP_iff_charP (constantsEmbedding₂ K2 k) p).mp hch
  obtain ⟨k0, hk0f, hk0F⟩ := exists_isFunField_galoisClosureOverAdjoin p K2 k y hb
  haveI := hk0f
  haveI : CharP (galoisClosureOverAdjoin K2 k y) p :=
    (RingHom.charP_iff_charP (algebraMap (galoisClosureOverAdjoin K2 k y) (Cl K')) p).mpr hCl
  haveI : CharP k0 p := (RingHom.charP_iff_charP (algebraMap k0 (galoisClosureOverAdjoin K2 k y)) p).mpr
    inferInstance
  haveI : Fintype k0 := Fintype.ofFinite k0
  obtain ⟨r, -, hr⟩ := FiniteField.card k0 p
  have hcard : Nat.card k0 = p ^ (r : ℕ) := by rw [Nat.card_eq_fintype_card]; exact hr
  refine ⟨r, r.2, fun n hn k3 _ _ hk3 hF3 => ?_⟩
  rcases Nat.eq_zero_or_pos n with h0 | hn1
  · subst h0
    exact absurd hF3 (not_isFunField_constantExtension_zero K2 p k3 hk3)
  haveI := hk3
  have hcons := constantExtensionConstants_proof p hp K' (galoisClosureOverAdjoin K2 k y) k0 hk0f inferInstance
    hk0F inferInstance r n hcard hn hn1
  letI := closureAlgebra (constantExtensionInClosure K2 p n) k3
  haveI := isScalarTower_closureAlgebra (constantExtensionInClosure K2 p n) k3
  haveI : CharP (galoisConstantCompositum K2 k y p n) p :=
    (RingHom.charP_iff_charP (algebraMap (galoisConstantCompositum K2 k y p n) (Cl K')) p).mpr hCl
  haveI : FiniteDimensional (constantExtensionInClosure K2 p n) (galoisConstantCompositum K2 k y p n) :=
    finiteDimensional_galoisConstantCompositum K2 k y p n
  refine ⟨fg_top_of_finite_extension (M := constantExtensionInClosure K2 p n) hF3.1,
    ⟨algebraMap (constantExtensionInClosure K2 p n) (galoisConstantCompositum K2 k y p n)
      (IntermediateField.inclusion (le_constantExtension K2 p n) y), ?_,
      compositumConstantField_alg p n K2 k y hch hsep k3 hF3⟩,
    compositumConstantField_const p n K2 k y hn1 hCl hcons k3 hF3⟩
  intro halg
  obtain ⟨e, he, hye⟩ := exists_frobenius_pow_fixed_of_isAlgebraic (k := k3) p halg
  have hye' : (y : Cl K') ^ (p ^ e) = (y : Cl K') := congrArg Subtype.val hye
  have h2 : y ^ (p ^ e) = y := Subtype.ext (by rw [IntermediateField.coe_pow]; exact hye')
  exact hy (isAlgebraic_of_frobenius_pow_fixed k p he h2)

end KummerReductionSourceData
end G
end PadicSections
