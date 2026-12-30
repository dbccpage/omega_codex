import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaSpecialisation.CanonicalGenerator
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaGenerator.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerKummerTheory.RootsOfUnity
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCharacters.RootsInTower

noncomputable section

namespace PadicSections
namespace G

open B GenusZeroSpecialisation HR SpecialisationDatum

def ProcyclicGenerationByKummerRoot : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] (l : ℕ) (S : Set (HPlace k (RatFunc k))), l.Prime →
    ∀ (g h : towerGaloisGroup₂ k (RatFunc k) (AlgebraicClosure (RatFunc k)) l S)
      (y : twT k (RatFunc k) (AlgebraicClosure (RatFunc k)) l S) (z1 z2 : k), y ≠ 0 →
      z1 ^ l = 1 → z2 ≠ 1 →
      g y = algebraMap (RatFunc k) _ (algebraMap k (RatFunc k) z1) * y →
      h y = algebraMap (RatFunc k) _ (algebraMap k (RatFunc k) z2) * y →
      h ∈ (Subgroup.zpowers g).topologicalClosure → g ∈ (Subgroup.zpowers h).topologicalClosure

theorem specialisedInertiaEqStabiliser_of (hC : ProcyclicGenerationByKummerRoot) : SpecialisedInertiaEqStabiliser := by
  intro K _ p l n a u hl hn ha hu D i W Wb hW hWb hle
  obtain ⟨hl1, hl2⟩ := CompatibleLocalCoordinates.l_ne hl hu
  have : IsAlgClosed (ClosureResidueField u) := GrdNineADropBasic_res_algClosed u
  obtain ⟨z, hz⟩ := exists_compatible_roots_of_unity₂ (k := HE.Cl K) l hl hl2
  obtain ⟨zb, hzb⟩ := exists_compatible_roots_of_unity₂ (k := ClosureResidueField u) l hl hl1
  have hT := canonical_inertia_generators (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (ptS a)
    (towerBase_ratFunc l hl hl2) z hz W
  obtain ⟨σ, hσ, -⟩ := hT.1
  have hIW := hT.2 σ hσ
  have hTb := canonical_inertia_generators (ClosureResidueField u) (RatFunc (ClosureResidueField u)) (AlgebraicClosure (RatFunc (ClosureResidueField u))) l (ptS (abar u a))
    (towerBase_ratFunc l hl hl1) zb hzb Wb
  obtain ⟨σb, hσb, -⟩ := hTb.1
  have hIWb := hTb.2 σb hσb
  obtain ⟨s, y0, hy, sb, yb, hs, hy0, hsb, hyb, hj⟩ :=
    existsCompatibleKummerRoots_of existsCompatibleLocalCoordinates_holds K p l n a u hl hn ha hu D i W Wb hW hWb 1
  obtain ⟨V, -, hV⟩ := hW
  obtain ⟨Vb, -, hVb⟩ := hWb
  have hz1 : z 1 ^ (l ^ 1) = 1 := (hz 1).1.pow_eq_one
  have hzb1 : zb 1 ^ (l ^ 1) = 1 := (hzb 1).1.pow_eq_one
  have h1 := ((canonicalGeneratorKummerCriterion_holds _ l _ W V hV s (hs V hV) 1 y0 hy0 (z 1) σ hz1).1
    ⟨hσ.1, fun V' hV' t ht m y hy' hv => hσ.2 V' hV' t ht 1 m y hy' hv⟩).2
  have h2 := ((canonicalGeneratorKummerCriterion_holds _ l _ Wb Vb hVb sb (hsb Vb hVb) 1 yb hyb (zb 1) σb hzb1).1
    ⟨hσb.1, fun V' hV' t ht m y hy' hv => hσb.2 V' hV' t ht 1 m y hy' hv⟩).2
  have hzu : z 1 ∈ u := mem_valuationSubring_of_pow_eq_one₃ u _ _ (pow_ne_zero _ hl.ne_zero) hz1
  have h3 := key_specialisation_kummer_root D σ y0 hy yb hj (z 1) hzu h1
  have hres1 : res u (z 1) hzu ≠ 1 := by
    intro h
    have e := rootOfUnityResidueInjective_holds K p l n a u hl hu 1 (z 1) 1 hzu u.one_mem hz1 (one_pow _)
      (by rw [h]; exact (map_one (IsLocalRing.residue u)).symm)
    exact (hz 1).1.ne_one (by rw [pow_one]; exact hl.one_lt) e
  have hyb0 : yb ≠ 0 := by
    rintro rfl
    rw [zero_pow (pow_ne_zero _ hl.ne_zero)] at hyb
    exact ne_zero_of_isUnif₉ Vb sb (hsb Vb hVb)
      ((algebraMap (RatFunc (ClosureResidueField u)) (MarkedLineTower l (abar u a))).injective (by rw [← hyb, map_zero]))
  have hH : (twStab W).map D.sp.toMulEquiv.toMonoidHom =
      (Subgroup.zpowers (D.sp σ)).topologicalClosure := by
    rw [hIW]
    apply SetLike.coe_injective
    rw [Subgroup.coe_map, Subgroup.topologicalClosure_coe, Subgroup.topologicalClosure_coe]
    have e1 := D.sp.toHomeomorph.image_closure (Subgroup.zpowers σ : Set _)
    have e2 : (D.sp.toHomeomorph : _ → _) '' (Subgroup.zpowers σ : Set _) =
        (Subgroup.zpowers (D.sp σ) : Set _) := by
      have := congrArg SetLike.coe (MonoidHom.map_zpowers D.sp.toMulEquiv.toMonoidHom σ)
      rw [Subgroup.coe_map] at this
      exact this
    rw [e2] at e1
    exact e1
  have hmem : D.sp σ ∈ (Subgroup.zpowers σb).topologicalClosure := by
    rw [← hIWb]
    exact hle ⟨σ, hσ.1, rfl⟩
  have hg := hC (ClosureResidueField u) l _ hl σb (D.sp σ) yb (zb 1) (res u (z 1) hzu) hyb0 (by simpa using hzb1)
    hres1 h2 h3 hmem
  refine le_antisymm hle ?_
  rw [hIWb, hH]
  exact Subgroup.topologicalClosure_minimal _ ((Subgroup.zpowers_le).2 hg)
    (Subgroup.isClosed_topologicalClosure _)

end G
end PadicSections
