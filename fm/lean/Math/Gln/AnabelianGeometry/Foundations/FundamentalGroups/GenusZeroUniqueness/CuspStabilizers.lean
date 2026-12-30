import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroUniqueness.CuspStabilizersStatement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroUniqueness.PrescribedOrders
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaGenerator.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerKummerTheory.PlaceExtension
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCharacters.PrescribedValuesPlaces
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerLayers.LayerFunctionField
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerKummerTheory.LayerLemmas
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AddingPlace.PlaceBelow
import Gln.AnabelianGeometry.Foundations.Curves.PicardTorsion.AllClosedFields
import Gln.AnabelianGeometry.Foundations.Curves.PicardTorsion.CountableClosedFields
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.Curves.ProjectiveLinePlaces.PlaceOfPointInjective
import Gln.AnabelianGeometry.Foundations.Families.UltraproductLimits.RationalFamilyPoints
import Gln.AnabelianGeometry.Foundations.Curves.MobiusCoordinate.Frobenius

noncomputable section

namespace PadicSections
namespace G
namespace CuspStabilizerSeparation

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

theorem layer (S : Set (HPlace k L)) (a : twT k L A l S) :
    ∃ H : Subgroup (towerGaloisGroup₂ k L A l S), IsOpen (H : Set (towerGaloisGroup₂ k L A l S)) ∧
      a ∈ IntermediateField.fixedField H := by
  have hA : Algebra.IsAlgebraic L (twT k L A l S) := by
    unfold twT
    exact IntermediateField.isAlgebraic_iSup fun i => by
      have := i.2.1
      infer_instance
  have hi : IsIntegral L a := (hA.isAlgebraic a).isIntegral
  have : FiniteDimensional L (IntermediateField.adjoin L {a}) :=
    IntermediateField.adjoin.finiteDimensional hi
  refine ⟨(IntermediateField.adjoin L {a}).fixingSubgroup,
    IntermediateField.fixingSubgroup_isOpen _, ?_⟩
  have hle : IntermediateField.adjoin L {a} ≤
      IntermediateField.fixedField (IntermediateField.adjoin L {a}).fixingSubgroup :=
    (IntermediateField.le_iff_le _ _).2 le_rfl
  exact hle (IntermediateField.mem_adjoin_simple_self L a)

theorem sepGen (p : ℕ) [CharP k p] (hp : p.Prime) (hlp : l ≠ p) (hb : twBase k L A l)
    {S : Set (HPlace k L)} (h3 : ∀ v v' : HPlace k L, ∃ v'' ∈ S, v'' ≠ v ∧ v'' ≠ v')
    (W W' : towerPlace k L A l S) (hW : twOverSet k L S _ W.1) (hW' : twOverSet k L S _ W'.1)
    (hne : W ≠ W') : twStab W ≠ twStab W' := by
  classical
  obtain ⟨hk, hLf, hAc, hAlg, hl, hl0⟩ := id hb
  intro hst
  obtain ⟨H, hH, hd⟩ : ∃ H : Subgroup (towerGaloisGroup₂ k L A l S), IsOpen (H : Set (towerGaloisGroup₂ k L A l S)) ∧
      W.1.comap (algebraMap (towerLayerField H) (twT k L A l S)) ≠
        W'.1.comap (algebraMap (towerLayerField H) (twT k L A l S)) := by
    by_contra h
    push Not at h
    apply hne
    apply Subtype.ext
    ext a
    obtain ⟨H, hH, ha⟩ := layer (A := A) (l := l) S a
    exact SetLike.ext_iff.1 (h H hH) ⟨a, ha⟩
  let _ := layerConstantAlgebra H
  obtain ⟨V, hV⟩ := towerPlace_restricts_to_layer hAlg H W
  obtain ⟨V', hV'⟩ := towerPlace_restricts_to_layer hAlg H W'
  have hVV' : V ≠ V' := fun h => hd (by rw [hV, hV', h])
  obtain ⟨v, hvS, hv⟩ := hW
  obtain ⟨v', hv'S, hv'⟩ := hW'
  obtain ⟨v'', hv''S, h1, h2⟩ := h3 v v'
  obtain ⟨W'', hW''⟩ := exists_towerPlace_over (A := A) (l := l) S v''
  obtain ⟨V'', hV''⟩ := towerPlace_restricts_to_layer hAlg H W''
  have hres : ∀ (Wx : towerPlace k L A l S) (Vx : HPlace k (towerLayerField H)),
      Wx.1.comap (algebraMap (towerLayerField H) (twT k L A l S)) = Vx.1 →
      Vx.1.comap (algebraMap L (towerLayerField H)) = Wx.1.comap (algebraMap L (twT k L A l S)) := by
    intro Wx Vx h
    rw [← h, ValuationSubring.comap_comap]
    rfl
  have h1' : V'' ≠ V := by
    intro h
    apply h1
    apply Subtype.ext
    rw [← hW'', ← hv, ← hres W'' V'' hV'', ← hres W V hV, h]
  have h2' : V'' ≠ V' := by
    intro h
    apply h2
    apply Subtype.ext
    rw [← hW'', ← hv', ← hres W'' V'' hV'', ← hres W' V' hV', h]
  have hSH : ∀ (Wx : towerPlace k L A l S) (Vx : HPlace k (towerLayerField H)) (u : HPlace k L), u ∈ S →
      Wx.1.comap (algebraMap (towerLayerField H) (twT k L A l S)) = Vx.1 →
      Wx.1.comap (algebraMap L (twT k L A l S)) = u.1 → Vx ∈ layerPlaces₂ H :=
    fun Wx Vx u hu h hu' => ⟨u, hu, (hres Wx Vx h).trans hu'⟩
  have hFH : IsFunField k (towerLayerField H) := isFunField_openLayer hk hLf H hH
  obtain ⟨g, hg⟩ := (PadicSections.V.CBaseT_base k (towerLayerField H) hFH).1
  have hex := (PadicSections.V.CBaseT_base k (towerLayerField H) hFH).2.1
  have hPH : PicHyp k (towerLayerField H) :=
    (PicardTorsionClosedField.picAll PicardCountableClosedField.picAny k (towerLayerField H) p l (g : ℤ) hk hp ‹CharP k p› hl hlp hFH hg).1
  have hl1 : 1 ≤ l ^ 1 := by rw [pow_one]; exact hl.one_lt.le
  have hdiv : ∀ x : PicardZero k (towerLayerField H), ∃ y : PicardZero k (towerLayerField H), (l ^ 1) • y = x :=
    fun x => hPH.div (l ^ 1) hl1 x
  let w : HPlace k (towerLayerField H) → ZMod (l ^ 1) := fun X =>
    (if X = V then 1 else 0) - (if X = V'' then 1 else 0)
  let S' : Finset (HPlace k (towerLayerField H)) := {V, V', V''}
  have hw : ∑ X ∈ S', w X = 0 := by
    simp only [w, Finset.sum_sub_distrib, Finset.sum_ite_eq', S']
    simp
  obtain ⟨f, hf, D, hD, hval⟩ := PrescribedOrdersModN.pat hFH hl1 hdiv S' w hw
  have hfU : f ∈ twUSet k (towerLayerField H) (layerPlaces₂ H) (l ^ 1) := by
    obtain ⟨D₁, hD₁, hD₁S⟩ := hf
    refine ⟨D₁, hD₁, fun X hX => hD₁S X ?_⟩
    intro hm
    apply hX
    simp only [S', Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl
    · exact hSH W X v hvS hV hv
    · exact hSH W' X v' hv'S hV' hv'
    · exact hSH W'' X v'' hv''S hV'' hW''
  obtain ⟨z, hz⟩ := exists_compatible_primitive_roots (k := k) hl hl0
  have hKc := towerKummerTheory_holds k L A l S hb z hz H hH 1
  obtain ⟨ch, hcho, hrel⟩ := hKc.2.2.2.1 f hfU
  obtain ⟨si, hsi⟩ := ((canonical_inertia_generators k L A l S hb z hz W).1).exists
  obtain ⟨si', hsi'⟩ := ((canonical_inertia_generators k L A l S hb z hz W').1).exists
  have hcl1 := (canonical_inertia_generators k L A l S hb z hz W).2 si hsi
  have hcl2 := (canonical_inertia_generators k L A l S hb z hz W').2 si' hsi'
  have e1 := hKc.2.2.2.2.2 f hfU ch hrel W si hsi V hV
  have e2 := hKc.2.2.2.2.2 f hfU ch hrel W' si' hsi' V' hV'
  rw [ordAt_eq_of_isDivOf₂ hex hD] at e1 e2
  rw [hval V (by simp [S'])] at e1
  rw [hval V' (by simp [S'])] at e2
  have hG := galois_towerGroup_isProL k L A l S hb
  have _ := hG.2.1
  have h0 : sdEval H ch (placeElement₂ H si' 1) = 0 := by
    rw [e2]
    simp [w, hVV'.symm, h2'.symm]
  have hz0 := PrescribedOrdersModN.evalZero H hH ch hcho si si' (hcl1.symm.trans (hst.trans hcl2)) h0
  rw [e1] at hz0
  have hwV : w V = 1 := by
    show (if V = V then (1 : ZMod (l ^ 1)) else 0) - (if V = V'' then 1 else 0) = 1
    rw [if_pos rfl, if_neg (Ne.symm h1'), sub_zero]
  rw [hwV] at hz0
  have hfact : Fact (1 < l ^ 1) := ⟨by rw [pow_one]; exact hl.one_lt⟩
  exact one_ne_zero hz0

end CuspStabilizerSeparation

namespace GenusZeroUniqueness

open B

def CuspStabilizersDistinctCharP : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] (p : ℕ) [CharP k p] (l n : ℕ), p.Prime → l.Prime → l ≠ p →
    3 ≤ n → ∀ a : Fin n → Option k, Function.Injective a →
    ∀ W W' : towerPlace k (RatFunc k) (AlgebraicClosure (RatFunc k)) l (HR.ptS a),
      twOverSet k (RatFunc k) (HR.ptS a) _ W.1 → twOverSet k (RatFunc k) (HR.ptS a) _ W'.1 →
      W ≠ W' → twStab W ≠ twStab W'

theorem cuspStabilizersDistinctCharP_holds : CuspStabilizersDistinctCharP := by
  intro k _ _ p _ l n hp hl hlp hn a ha W W' hW hW' hne
  have hl0 : (l : k) ≠ 0 := by
    intro h
    rw [CharP.cast_eq_zero_iff k p] at h
    exact hlp ((Nat.prime_dvd_prime_iff_eq hp hl).1 h).symm
  have hb : twBase k (RatFunc k) (AlgebraicClosure (RatFunc k)) l :=
    ⟨inferInstance, ratFunc_isFunField k, inferInstance, inferInstance, hl, hl0⟩
  refine CuspStabilizerSeparation.sepGen p hp hlp hb (fun v v' => ?_) W W' hW hW' hne
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  obtain ⟨P0, hP0⟩ := FamilyPointExtension.ptEx (a i0)
  obtain ⟨P1, hP1⟩ := FamilyPointExtension.ptEx (a i1)
  obtain ⟨P2, hP2⟩ := FamilyPointExtension.ptEx (a i2)
  have m0 : P0 ∈ HR.ptS a := ⟨i0, hP0⟩
  have m1 : P1 ∈ HR.ptS a := ⟨i1, hP1⟩
  have m2 : P2 ∈ HR.ptS a := ⟨i2, hP2⟩
  have dist : ∀ (i j : Fin n) (P Q : HPlace k (RatFunc k)), HR.OverPt (a i) P → HR.OverPt (a j) Q →
      i ≠ j → P ≠ Q := by
    intro i j P Q hP hQ hij hPQ
    subst hPQ
    exact hij (ha (PointPlaceInjectivity.overPt_unique hP hQ))
  have d01 := dist i0 i1 P0 P1 hP0 hP1 (by simp [i0, i1, Fin.ext_iff])
  have d02 := dist i0 i2 P0 P2 hP0 hP2 (by simp [i0, i2, Fin.ext_iff])
  have d12 := dist i1 i2 P1 P2 hP1 hP2 (by simp [i1, i2, Fin.ext_iff])
  by_contra h
  push Not at h
  by_cases h0 : P0 = v
  · by_cases h1 : P1 = v
    · exact d01 (h0.trans h1.symm)
    · have e1 := h P1 m1 h1
      by_cases h2 : P2 = v
      · exact d02 (h0.trans h2.symm)
      · exact d12 (e1.trans (h P2 m2 h2).symm)
  · have e0 := h P0 m0 h0
    by_cases h1 : P1 = v
    · by_cases h2 : P2 = v
      · exact d12 (h1.trans h2.symm)
      · exact d02 (e0.trans (h P2 m2 h2).symm)
    · exact d01 (e0.trans (h P1 m1 h1).symm)

end GenusZeroUniqueness
end G
end PadicSections
