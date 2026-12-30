import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OpenSubgroup.FrobeniusConjugation
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OpenSubgroup.QuotientIsomorphism
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OpenSubgroup.CompatibleRestrictions
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OpenSubgroup.KrullHausdorff
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OpenSubgroup.LayerInertia
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OpenSubgroup.GenusPreserved
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerPlaces.LayerFunctionField
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerKummerTheory.UnramifiedHomomorphisms
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerKummerTheory.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaGenerator.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Main

noncomputable section

namespace PadicSections
namespace G

open B

set_option maxHeartbeats 1000000 in
theorem matchRestrictsToLayer_of_kummerPicTorsionCount (hRes : RestrictionToUnramifiedTower) (hFr : FrobeniusRestrictsToUnramifiedTower) (hGal : GaloisTowerGroupIsProL)
    (hFun : LayerIsFunctionField) (apply_eq_root_pow_mul : KummerPicTorsionCount) (hU : UnramifiedHomCountInvariant) : matchRestrictsToLayer := by
  intro k L A k' L' A' _ _ _ _ _ _ _ _ _ _ l S S' Q ph ps al hm H hH hst
  intro hg
  have hm0 := hm
  obtain ⟨hk, hk', hL, hL', hA, hLA, hA', hLA', hl, hl', hp, hS, hS', hc, hc', hph, hps, hin,
    hcj⟩ := hm
  have hb : twBase k L A l := ⟨hk, hL, hA, hLA, hp, hl⟩
  have hb' : twBase k' L' A' l := ⟨hk', hL', hA', hLA', hp, hl'⟩
  obtain ⟨hGa, hCo, -, -⟩ := hGal k L A l S hb
  obtain ⟨hGa', hCo', -, -⟩ := hGal k' L' A' l S' hb'
  have hLs : ∀ x : L, ∃ y : L, ph.symm (algebraMap L _ x) = algebraMap L _ y := hph.2.2.1
  have hLs2 : ∀ x : L, ∃ y : L, ph.symm.symm (algebraMap L _ x) = algebraMap L _ y := hph.2.1
  have hA1 : ∀ y, y ∈ IntermediateField.fixedField H → ph.symm y ∈ IntermediateField.fixedField H :=
    fun y hy => (hst (ph.symm y)).2 (by rwa [RingEquiv.apply_symm_apply])
  have hA2 : ∀ y, y ∈ IntermediateField.fixedField H →
      ph.symm.symm y ∈ IntermediateField.fixedField H := fun y hy => (hst y).1 hy
  set H' := H.map al.toMulEquiv.toMonoidHom with hH'def
  have hH'o : IsOpen (H' : Set (towerGaloisGroup₂ k' L' A' l S')) := by
    rw [hH'def, Subgroup.coe_map]
    exact al.toHomeomorph.isOpenMap _ hH
  have hst' : ∀ y : twT k' L' A' l S', y ∈ IntermediateField.fixedField H' ↔
      ps y ∈ IntermediateField.fixedField H' := by
    intro y
    simp only [IntermediateField.mem_fixedField_iff]
    constructor
    · intro hy f hf
      obtain ⟨h, hh, rfl⟩ := Subgroup.mem_map.1 hf
      have h0m : frobeniusConjAut ph.symm hLs2 h ∈ H := frobeniusConjAut_mem H hH ph.symm hLs2 hA2 h hh
      have cj : twIsConj ph (frobeniusConjAut ph.symm hLs2 h) h := by
        intro x
        rw [frobeniusConjAut_apply]
        simp
      have e := hcj _ h cj (ps y)
      have e2 := hy _ (Subgroup.mem_map_of_mem al.toMulEquiv.toMonoidHom h0m)
      show al h (ps y) = ps y
      rw [e, RingEquiv.symm_apply_apply]
      exact congrArg ps e2
    · intro hy f hf
      obtain ⟨h, hh, rfl⟩ := Subgroup.mem_map.1 hf
      have h1m : frobeniusConjAut ph hLs h ∈ H := frobeniusConjAut_mem H hH ph hLs hA1 h hh
      have e := hcj h _ (frobeniusConjAut_conj ph hLs h) (ps y)
      have e2 := hy _ (Subgroup.mem_map_of_mem al.toMulEquiv.toMonoidHom h1m)
      rw [RingEquiv.symm_apply_apply] at e
      show al h y = y
      exact ps.injective (e.symm.trans e2)
  have hR := hRes k L A l S hb H hH
  have hR' := hRes k' L' A' l S' hb' H' hH'o
  have hF1 := hFr k L A l S hb H hH Q ph hph hst
  have hF2 := hFr k' L' A' l S' hb' H' hH'o Q ps hps hst'
  obtain ⟨hFF, hAlg, hinc, r, hrc, hrs, hra, hrk⟩ := hR
  obtain ⟨hFF', hAlg', hinc', r', hrc', hrs', hra', hrk'⟩ := hR'
  obtain ⟨phH, hphH, hphA⟩ := hF1
  obtain ⟨psH, hpsH, hpsA⟩ := hF2
  letI := layerConstantAlgebra H
  letI := layerAmbientAlgebra H
  letI := layerConstantAlgebra H'
  letI := layerAmbientAlgebra H'
  haveI : CompactSpace H :=
    isCompact_iff_compactSpace.mp (Subgroup.isClosed_of_isOpen H hH).isCompact
  haveI : Algebra.IsAlgebraic (towerLayerField H) A := hAlg
  haveI : Algebra.IsAlgebraic (towerLayerField H') A' := hAlg'
  haveI : T2Space (towerGaloisGroup₂ k (towerLayerField H) A l ∅) := t2Space_tower_galois_group k (towerLayerField H) A l ∅ hAlg
  haveI : T2Space (towerGaloisGroup₂ k' (towerLayerField H') A' l ∅) := t2Space_tower_galois_group k' (towerLayerField H') A' l ∅ hAlg'
  let F : H →* towerGaloisGroup₂ k' (towerLayerField H') A' l ∅ :=
    r'.comp (H.equivMapOfInjective al.toMulEquiv.toMonoidHom al.injective).toMonoidHom
  have hF : ∀ g : H, F g = r' ⟨al g, Subgroup.mem_map_of_mem _ g.2⟩ := fun g => rfl
  have hFc : Continuous F :=
    hrc'.comp (Continuous.subtype_mk (al.continuous.comp continuous_subtype_val) _)
  have hFs : Function.Surjective F := by
    intro x
    obtain ⟨g', rfl⟩ := hrs' x
    obtain ⟨g, hg1, hgg⟩ := Subgroup.mem_map.1 g'.2
    refine ⟨⟨g, hg1⟩, ?_⟩
    rw [hF]
    congr 1
    exact Subtype.ext hgg
  have hHH : H'.map al.symm.toMulEquiv.toMonoidHom = H := by
    ext x
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      show al.symm (al z) ∈ H
      rw [al.symm_apply_apply]
      exact hz
    · intro hx
      exact ⟨al x, ⟨x, hx, rfl⟩, al.symm_apply_apply x⟩
  have hin2 : ∀ I ∈ towerInertiaGroupsOverSet l S', I.map al.symm.toMulEquiv.toMonoidHom ∈ towerInertiaGroupsOverSet l S := by
    intro I hI
    apply (hin _).2
    have : (I.map al.symm.toMulEquiv.toMonoidHom).map al.toMulEquiv.toMonoidHom = I := by
      ext x
      constructor
      · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
        show al (al.symm z) ∈ I
        rw [al.apply_symm_apply]
        exact hz
      · intro hx
        exact ⟨al.symm x, ⟨x, hx, rfl⟩, al.apply_symm_apply x⟩
    rw [this]
    exact hI
  obtain ⟨alH, halH⟩ := exists_continuousMulEquiv_of_ker_eq₂ r F hrc hFc hrs hFs (by
    intro g
    rw [hrk, hF, hrk']
    constructor
    · exact map_mem_inertiaClosureSubgroup al (fun I hI => (hin I).1 hI) H g
    · intro h
      have := map_mem_inertiaClosureSubgroup al.symm hin2 H' (al g) h
      rw [hHH] at this
      simpa using this)
  obtain ⟨g0, hg0, hG0⟩ := hg
  have hG0' : IsGenus k' (towerLayerField H') g0 :=
    isGenus_towerLayerField_map hFun apply_eq_root_pow_mul hU hm0 H hH g0 hG0
  refine ⟨phH, psH, alH, ?_, hphA, hpsA, ?_⟩
  · refine ⟨hk, hk', hFF, hFF', hA, hAlg, hA', hAlg', hl, hl', hp, ?_, ?_, hc, hc', hphH, hpsH,
      ?_, ?_⟩
    · refine ⟨Set.finite_empty, fun g hg' => ?_⟩
      have := isGenus_unique₁₁ hg' hG0
      simp only [Set.ncard_empty, Nat.cast_zero]
      omega
    · refine ⟨Set.finite_empty, fun g hg' => ?_⟩
      have := isGenus_unique₁₁ hg' hG0'
      simp only [Set.ncard_empty, Nat.cast_zero]
      omega
    · intro I
      exact iff_of_false (notMem_inertiaGroupsOver_empty I) (notMem_inertiaGroupsOver_empty _)
    · intro gH gH' hcjH
      obtain ⟨g, rfl⟩ := hrs gH
      have g1m : frobeniusConjAut ph hLs g.1 ∈ H := frobeniusConjAut_mem H hH ph hLs hA1 g.1 g.2
      have c1 : twIsConj phH (r g) (r ⟨_, g1m⟩) :=
        layer_restriction_conj hinc phH ph hphA (r g) (r ⟨_, g1m⟩) g.1 (frobeniusConjAut ph hLs g.1)
          (hra g) (hra ⟨_, g1m⟩) (frobeniusConjAut_conj ph hLs g.1)
      have e : gH' = r ⟨_, g1m⟩ := eq_of_twIsConj hcjH c1
      subst e
      rw [halH, halH]
      exact layer_restriction_conj hinc' psH ps hpsA (F g) (F ⟨_, g1m⟩) (al g.1)
        (al (frobeniusConjAut ph hLs g.1)) (hra' _) (hra' _) (hcj _ _ (frobeniusConjAut_conj ph hLs g.1))
  · intro gH g hgH hag y h1 h2
    have e : r ⟨g, hgH⟩ = gH := towerGaloisGroup_ext _ _ (fun x hx =>
      (hra ⟨g, hgH⟩ x hx (hinc x hx)).trans (hag x hx (hinc x hx)).symm)
    rw [← e, halH, hF]
    exact hra' _ y h1 h2

theorem match_restricts_to_layer (hRes : RestrictionToUnramifiedTower) (hFr : FrobeniusRestrictsToUnramifiedTower) (hK : TowerKummerTheory) :
    matchRestrictsToLayer :=
  matchRestrictsToLayer_of_kummerPicTorsionCount hRes hFr galois_towerGroup_isProL ptFun_holds (kummerPicTorsionCount_of_towerKummerTheory hK canonical_inertia_generators ptFun_holds) unramifiedHomZMod_holds

end G
end PadicSections

end
