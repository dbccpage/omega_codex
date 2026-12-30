import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisClosureCompositum.Defs
import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisClosureCompositum.DegreeZero
import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisClosureCompositum.RootsInNormalClosure
import Gln.AnabelianGeometry.Foundations.FieldTheory.CompositumMonogenic.SimpleGenerator
import Gln.AnabelianGeometry.Foundations.FieldTheory.CompositumMonogenic.DerivativeRelation
import Gln.AnabelianGeometry.Foundations.FieldTheory.CompositumMonogenic.MonogenicModel

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open Polynomial HE IntermediateField

set_option synthInstance.maxHeartbeats 400000 in
theorem compositumModel_proof : CompositumModel := by
  classical
  intro p K' _ K2 k _ _ y hb
  obtain ⟨hp, hk, hch, hfun, hfd, hy, hsep⟩ := hb
  haveI hkf : Finite k := hk
  letI iF := (adjoinToClosure K2 k y).toAlgebra
  letI iK := (constantsEmbedding₂ K2 k).toAlgebra
  haveI hT : IsScalarTower k (IntermediateField.adjoin k {y}) (Cl K') :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI hFD : FiniteDimensional (IntermediateField.adjoin k {y}) K2 := finiteDimensional_adjoin_simple_intermediateField K2 k y hfun hsep
  haveI hSN : Algebra.IsSeparable (IntermediateField.adjoin k {y})
      (normalClosure (IntermediateField.adjoin k {y}) K2 (Cl K')) :=
    isSeparable_normalClosure_of_isSeparable
  set yF : IntermediateField.adjoin k {y} := ⟨y, IntermediateField.mem_adjoin_simple_self k y⟩
    with hyFdef
  have hyF : Transcendental k yF := by
    obtain ⟨h0, hm⟩ := ne_zero_and_pow_ne_one_of_transcendental y hy
    refine transcendental_of_pow_ne_one yF (fun h => h0 (congrArg Subtype.val h)) (fun m hm1 h => hm m hm1 ?_)
    exact congrArg Subtype.val h
  obtain ⟨th0, hthN, Fb, hmon, hev, hsubN, N, hN, w, hw, hwN⟩ :=
    @exists_mul_eval_derivative_eq_aeval_algebraMap k (IntermediateField.adjoin k {y}) (Cl K') _ _ _ _ iF iK hT hkf yF
      (adjoin_simple_generator_eq_top₂ K2 k y) hyF
      (normalClosure (IntermediateField.adjoin k {y}) K2 (Cl K')) _ hSN
  have hyy : algebraMap (IntermediateField.adjoin k {y}) (Cl K') yF = (y : Cl K') := rfl
  rw [hyy] at hev hsubN hw hwN
  refine ⟨N, hN, 1, le_rfl, fun n _ k3 _ _ hk3 hK3 Fs h0 hroots => ?_⟩
  by_cases hn : n = 0
  · subst hn
    exact absurd hK3 (not_isFunField_constantExtension_zero K2 p k3 hk3)
  exact monogenic_model_of_transcendental K2 k y hy p n hp hn th0 w Fb N hN
    (galoisClosure_ge K2 k y th0 hthN)
    (fun z hz => hsubN z (galoisClosure_le₂ K2 k y hsep z hz))
    (coe_mem_galoisClosureOverAdjoin K2 k y) hmon hev hw hwN k3 hk3 hK3 Fs h0 hroots

end KummerReductionSourceData
end G
end PadicSections
