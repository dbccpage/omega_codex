import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerEmbedding.Defs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerEmbedding.ValuationOffFiniteSet
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerEmbedding.UnramifiedCompositum
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerEmbedding.LayerReduction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerEmbedding.ImageIsLayer
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerEmbedding.LayerComparison
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerEmbedding.UnramifiedLayer
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.BaseAndTower
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.FunctionField
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V IntermediateField Module

theorem unramifiedExtensionDescent_of_goodReduction (hSet : RankOneOverPlace) (hC3 : ConstantReductionRankOne) (hBase : BaseReductionDatum)
    (hDown : UnramifiedLTowerHasGoodReduction) (hUnr : TrivialInertiaIffUnramified) : UnramifiedLExtensionDescent := by
  intro k L A F AA _ _ _ _ _ _ _ _ _ _ _ _ l hB hAA hAlg hl hlk S hS ι hι E' hfd hgal hdeg hu
  obtain ⟨hk, hL, hAc, hLA, hagree, hdisj, hgen⟩ := hB
  have : IsAlgClosed k := hk
  have : IsAlgClosed A := hAc
  have : IsAlgClosed AA := hAA
  obtain ⟨O, z, hzS, hOz⟩ := exists_valuationSubring_comap_place_not_mem (A := A) hk hL S hS
  obtain ⟨hOset, hkO, hsurj⟩ := hSet k L A hk hL hAc hLA O z hOz
  let ψ : k →+* O := (algebraMap k A).codRestrict O.toSubring hkO
  let φ : k →+* IsLocalRing.ResidueField O := (IsLocalRing.residue O).comp ψ
  have hφs : Function.Surjective φ := by
    intro b
    obtain ⟨c, h, hc⟩ := hsurj b
    exact ⟨c, hc⟩
  let e := RingEquiv.ofBijective φ ⟨φ.injective, hφs⟩
  let _ : Algebra (IsLocalRing.ResidueField O) L := ((algebraMap k L).comp e.symm.toRingHom).toAlgebra
  have hcomp : ∀ (c : k) (h : algebraMap k A c ∈ O),
      algebraMap (IsLocalRing.ResidueField O) L (IsLocalRing.residue O ⟨_, h⟩) =
        algebraMap k L c := by
    intro c h
    show algebraMap k L (e.symm (IsLocalRing.residue O ⟨_, h⟩)) = _
    congr 1
    exact e.symm_apply_eq.2 rfl
  obtain ⟨G, hres, -, -, -, hQ⟩ := hC3 k A O hOset hkO hsurj L hcomp hL F hagree hdisj hgen
  obtain ⟨R, hRG⟩ := hBase k L A F ⟨hk, hL, hAc, hLA, hagree, hdisj, hgen⟩ S z hS hzS O hOz
    hcomp G hres
  subst hRG
  let S0 := ConstantPlacesOver k L A F S
  have hS0 : S0 ⊆ ConstantAndGenericPlaces k L A F S := fun P hP => Or.inl hP
  let R0 : GoodReductionWithPlaces A O F L S0 :=
    { R with
      fin := R.fin.subset hS0
      inj := fun P hP Q hQ W h1 h2 => R.inj P (hS0 hP) Q (hS0 hQ) W h1 h2 }
  let _ : Algebra A AA := ((algebraMap F AA).comp (algebraMap A F)).toAlgebra
  have : IsScalarTower A F AA := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hlO : (l : IsLocalRing.ResidueField O) ≠ 0 := by
    intro h0
    apply hlk
    apply φ.injective
    rw [map_natCast, map_zero]; exact h0
  have hlA : (l : A) ≠ 0 := by
    intro h0
    apply hlk
    apply (algebraMap k A).injective
    rw [map_natCast, map_zero]; exact h0
  obtain ⟨-, -, hFf, -⟩ := constantExtension_isFunField_finrank_eq hagree hdisj hgen hL
  have hall : ∀ P : HPlace A F, P.deg = 1 := (CBaseT_base A F hFf).2.2.2.2.2.1
  obtain ⟨Eb, iF, iL, iR, iT, BE, resE, -, hEs, hE0, hEu, hEL, hEfd, hEgal, hErank, hEunr, φE,
    hφE⟩ := exists_layer_reduction hDown hUnr O S0 l hOset hl hlO hlA hFf R0 hres E' hdeg hu
  have hTS : ∀ V ∈ R0.redSet, ∃ V' ∈ S, V'.1 = V.1 := by
    rintro W ⟨P, ⟨V, hV, hPV⟩, hPW⟩
    let Q : HPlace (IsLocalRing.ResidueField O) L := ⟨V.1, fun b => by
      obtain ⟨c, hc0, rfl⟩ := hsurj b
      rw [hcomp]; exact V.2.1 c, V.2.2⟩
    have hPQ : R.Gr.RedAt P Q := hQ P Q hPV
    have hWQ : W = Q := (R.h P (hall P)).2 W Q hPW hPQ
    exact ⟨V, hV, by rw [hWQ]⟩
  have hRk : ∀ r : IsLocalRing.ResidueField O, ∃ c : k,
      algebraMap (IsLocalRing.ResidueField O) L r = algebraMap k L c := fun r => ⟨e.symm r, rfl⟩
  obtain ⟨a, ha⟩ := hdeg
  have : Algebra.IsAlgebraic L Eb := inferInstance
  let j : Eb →ₐ[L] A := IsAlgClosed.lift
  obtain ⟨hEfd', hEgal', hErank', hEu'⟩ := fieldRange_unramifiedOff_finrank_eq_pow hUnr hk hL l hl hlk hRk R0.redSet S hTS
    a (hErank.trans ha) hEunr j
  have hES : j.fieldRange ≤ twT k L A l S :=
    le_iSup_of_le (⟨j.fieldRange, hEfd', hEgal', ⟨a, hErank'⟩, hEu'⟩ :
      {E : IntermediateField L A // FiniteDimensional L E ∧ IsGalois L E ∧
        (∃ a : ℕ, finrank L E = l ^ a) ∧ twUnramOff k L A S E}) le_rfl
  let ιE : j.fieldRange →+* AA := ι.comp (inclusion hES).toRingHom
  have hιE : ∀ c : L, ιE (algebraMap L j.fieldRange c) = algebraMap F AA (algebraMap L F c) := by
    intro c
    show ι (inclusion hES (algebraMap L j.fieldRange c)) = _
    rw [AlgHom.commutes]; exact hι c
  obtain ⟨hKfd, hKgal, hKdeg, hKu⟩ := embeddedLayerUnramified_of_rankOne hSet hC3 k L A F AA l
    ⟨hk, hL, hAc, hLA, hagree, hdisj, hgen⟩ hAA hAlg hl hlk S hS j.fieldRange hEfd' hEgal'
    ⟨a, hErank'⟩ hEu' ιE hιE
  obtain ⟨hMfd, hMgal, hMdeg, hMu⟩ := unramifiedOff_adjoin_union S0 l hl E' (adjoin F (Set.range ιE))
    ⟨a, ha⟩ hKdeg hu hKu
  obtain ⟨Mb, jF, jL, jR, jT, BM, resM, hMc, -, hM0, -, hML, -, -, -, -, φM, hφM⟩ :=
    exists_layer_reduction hDown hUnr O S0 l hOset hl hlO hlA hFf R0 hres _ hMdeg hMu
  let jE : Eb →ₐ[L] j.fieldRange := (AlgEquiv.ofInjectiveField j).toAlgHom
  have hle := layer_reduction_comparison R.Gr.A (fun c => (hres c).1) E' (adjoin F (Set.range ιE)) BE resE hEs
    hE0 hEu hEL φE hφE BM resM hM0 hMc hML φM hφM ιE hιE rfl jE
  refine hle.trans (adjoin_le_iff.2 ?_)
  rintro _ ⟨y, rfl⟩
  exact subset_adjoin F _ ⟨_, rfl⟩

end G
end PadicSections
