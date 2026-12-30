import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.GaussSums.ResidueNormCharacter
import Gln.AnabelianGeometry.Foundations.LFunctions.GaussSums.ExtensionOfLocal
import Gln.AnabelianGeometry.Foundations.LFunctions.GaussSums.PlaceBelow

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem residue_degree_eq_mul_deg_div_deg {ka K kb L : Type} [Field ka] [Field K] [Algebra ka K] [Field kb] [Field L]
    [Algebra kb L] (q r : ℕ) (hq : 1 < q) {x : B.HPlace ka K} {y : B.HPlace kb L} (d : ℕ)
    (hx : Nat.card (PlaceResidueField ka K x) = q ^ x.deg) (hy : Nat.card (PlaceResidueField kb L y) = (q ^ r) ^ y.deg)
    (hd : Nat.card (PlaceResidueField kb L y) = Nat.card (PlaceResidueField ka K x) ^ d) (hx1 : 1 ≤ x.deg) :
    d = r * y.deg / x.deg := by
  rw [hd, hx, ← pow_mul, ← pow_mul] at hy
  have := Nat.pow_right_injective hq hy
  rw [← this, Nat.mul_div_cancel_left _ (by omega)]

theorem localSumRatio_rootOfUnity_of_normResidue (hNm : NormResidueCongruence) : LocalSumRatioRootOfUnity := by
  intro l p _ hp hlp ka K _ _ _ _ _ g K0 om ψ pi hEnv N _ hNo hNi _ hlN C hC η M ch hH ka' _ hK' r
    hcard hfin j pi' hpi' g' K0' om' ψ' hEnv' hg hcnt M' ch' hOK x y hxy hx
  have hxy' : y.1.comap (algebraMap K (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C))) = x.1 := hxy
  have hHo : IsOpen ((preimageSubgroupGalois N C : Subgroup (HE.GK K)) : Set (HE.GK K)) :=
    Subgroup.isOpen_mono (fun g hg => by
      show QuotientGroup.mk' N g ∈ C
      rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff g).mpr hg]; exact C.one_mem) hNo
  have hHi : ∀ w : ValuationSubring (HE.Cl K), w ≠ ⊤ → ∀ i, HE.InertAt i w → i ∈ preimageSubgroupGalois N C :=
    fun w hw i hi => by
      show QuotientGroup.mk' N i ∈ C
      rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff i).mpr (hNi w hw i hi)]; exact C.one_mem
  have hyf : y ∈ HeckeConductorPlaces M' ch' := (hOK.1.2.2.1 x y hxy).2 hx
  have hyM : y ∈ M' := (Finset.mem_filter.1 hyf).1
  have hbx := base_holds ka K hEnv.1
  have hby := base_holds ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) hK'
  have hfx := finite_resP_of_isFunField hEnv.1 x
  have hfy := finite_resP_of_isFunField hK' y
  let _ : Fintype (PlaceResidueField ka K x) := Fintype.ofFinite _
  let _ : Fintype (PlaceResidueField ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) y) := Fintype.ofFinite _
  let _ : Algebra (PlaceResidueField ka K x) (PlaceResidueField ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) y) := (residueFieldMapOver₃ hxy').toAlgebra
  have hHinv := isHecke_inv_char hH
  have hH'inv := isHecke_inv_char hOK.1.1
  have hcore := fun u => localChar_eq_comp_residue_norm hNm hp hEnv.1 hHo hHi hK' hH hOK hpi' hxy hyM
    (hcnt x).1 (fun z => rfl) u
  have hchi : MulChar.ofUnitHom (heckeLocalUnitChar hH'inv y) =
      MulChar.ofUnitHom ((MulChar.ofUnitHom (heckeLocalUnitChar hHinv x)).toUnitHom.comp
        (Units.map (Algebra.norm (PlaceResidueField ka K x) : PlaceResidueField ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) y →* PlaceResidueField ka K x))) := by
    refine MulChar.ext fun u => ?_
    simp only [MulChar.ofUnitHom_coe, MonoidHom.comp_apply, MulChar.coe_toUnitHom]
    simp only [heckeLocalUnitChar, MonoidHom.coe_mk, OneHom.coe_mk, MonoidHom.inv_apply, hcore u]
  have hxf : x ∈ HeckeConductorPlaces M ch⁻¹ := by rw [nCond_inv]; exact hx
  have hd2 := hasseDavenport_gaussSum_norm_div_pow_eq_one (MulChar.ofUnitHom (heckeLocalUnitChar hHinv x)) (ofUnitHom_heckeLocalUnitChar_ne_one hHinv x hxf)
    (compAddMonoidHom_residueAdditiveForm_ne_one hEnv.2.1 hEnv.2.2.2 hEnv.2.2.1 x)
    (compAddMonoidHom_residueAdditiveForm_ne_one hEnv'.2.1 hEnv'.2.2.2 hEnv'.2.2.1 y)
  have hq : 1 < Nat.card ka := Finite.one_lt_card
  have hdeg := residue_degree_eq_mul_deg_div_deg (Nat.card ka) r hq _ (hbx.2.2.2.2.2.2.1 x).2
    (by rw [← hcard]; exact (hby.2.2.2.2.2.2.1 y).2)
    (by simp only [Nat.card_eq_fintype_card]; exact Module.card_eq_pow_finrank)
    (hbx.2.2.2.2.2.2.1 x).1
  rw [localResidueGaussSum_eq_gaussSum hEnv.2.1 hEnv.2.2.2 ψ hHinv x,
    localResidueGaussSum_eq_gaussSum hEnv'.2.1 hEnv'.2.2.2 ψ' hH'inv y, hchi, ← hdeg]
  exact hd2

theorem epsilonRatioRootOfUnityLocal_of_normResidueCongruence (hNm : NormResidueCongruence) : EpsilonRatioRootOfUnityLocal :=
  epsilonRatioRootOfUnityLocal_of every_place_liesOver_place (localSumRatio_rootOfUnity_of_normResidue hNm)

end FunctionFieldLFunctionRoots
end G
end PadicSections
