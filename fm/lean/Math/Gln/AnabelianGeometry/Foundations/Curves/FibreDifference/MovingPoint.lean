import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.DivisiblePicard
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisor.MovingPointClasses
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.GeometricStatements
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.RelationKey
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.FiniteValuesStatement
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.LevelSets
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.FromKernel02
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.Statement02
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.Statement
import Gln.AnabelianGeometry.Foundations.Curves.DegreeZeroClasses.FamilyStatement
import Gln.AnabelianGeometry.Foundations.Curves.ReducedDivisors.Statement02
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.FiniteStabilizer
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullback.PlaceBelow
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.Reduction
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisor.Reduction
import Gln.AnabelianGeometry.Foundations.Curves.NetClassMap.FiniteStabilizer

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

theorem movingPointBaseClassExists_of_classOffLocus : SaVBlockOut → MovingFamilyClassOffLocus → MovingPointBaseClassExists := by
  intro hV hO p l n k' F' _ _ _ hS y₀'
  obtain ⟨hk, hCI, hch, hp, hp2, hFF, hl, hlp, hn, hpn⟩ := id hS
  classical
  have := hk
  have := hch
  have hWS : IsOddCharFunctionField p k' F' := ⟨hk, hch, hp, hp2, hFF⟩
  obtain ⟨K₁, _, _, hK, Nn, m, yy, z, W₁, ph, c, bad, hOne, -, hFin⟩ := hV k' F' p l n hS y₀'
  let zP : Fin Nn → HPlace k' K₁ → HPlace k' F' := fun j => VBelowMap.placeBelowAlongEmbedding hFF hK (z j)
  have hzP : ∀ j P, (zP j P).1 = P.1.comap (z j).toRingHom := fun _ _ => rfl
  have hinj : {P : HPlace k' K₁ | ¬ Function.Injective (fun j => zP j P)}.Finite := by
    refine bad.finite_toSet.subset ?_
    intro P hP
    by_contra hb
    apply hP
    intro i j hij
    by_contra hne
    exact (hOne.2.2.2 P hb).2.1 i j hne (congrArg Subtype.val hij)
  obtain ⟨c₀, hc₀, hfin⟩ :=
    hO p l n k' F' hp hp2 hl hlp hn hpn hCI hFF K₁ hK Nn z zP hzP hinj W₁ hOne.1
  have hMov : ∀ P, MovingPointsDivisor zP (fun _ => 1) P = ∑ j, VPt (z j) P := by
    intro P
    unfold MovingPointsDivisor
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [VBelowMap.pointDivisor_eq_single_placeBelow hFF hK]
    simp [zP]
  refine ⟨K₁, inferInstance, inferInstance, hK, Nn, m, yy, z, W₁, ph, c, bad, hOne, c₀, hc₀, ?_, ?_⟩
  · intro Φ hΦ
    have hX := hFin c₀ hc₀ hΦ.toFinset
    refine ⟨_, hX.image (PicZeroToPic k' F'), ?_⟩
    intro de hde0 hdeS
    obtain ⟨D, hD, rfl⟩ := AddSubgroup.mem_map.1 hde0
    by_contra hno
    push Not at hno
    apply hdeS
    refine ⟨QuotientAddGroup.mk ⟨D, hD⟩, ⟨D, hD, rfl, ?_⟩, rfl⟩
    intro P hP hTh
    have hP' : P ∉ Φ := fun h => hP ((Set.Finite.mem_toFinset hΦ).2 h)
    have hCC := classHasNoGoodReducedPair_of_wTh (l := l) (n := n) hWS hpn hl.two_le _ hTh
    have heq : MovingDivisorClass c₀ z W₁ P + QuotientAddGroup.mk' (Prin k' F') D =
        (QuotientAddGroup.mk (c₀ + D + ∑ j, VPt (z j) P - W₁) : Pic k' F') := by
      unfold MovingDivisorClass
      rw [QuotientAddGroup.mk'_apply, ← QuotientAddGroup.mk_add]
      congr 1
      unfold MovingDivisor
      abel
    exact hno P hP' (heq ▸ hCC)
  · refine hfin.subset ?_
    intro P hP
    have hmk : (QuotientAddGroup.mk (c₀ + ∑ j, VPt (z j) P - W₁) : Pic k' F') = MovingDivisorClass c₀ z W₁ P := by
      unfold MovingDivisorClass MovingDivisor
      congr 1
      abel
    have h1 := (hP : ClassHasNoGoodReducedPair p l n (MovingDivisorClass c₀ z W₁ P)) _ hmk
    show HasNoGoodReducedPair p l n (c₀ + MovingPointsDivisor zP (fun _ => 1) P - W₁)
    rw [hMov P]
    exact h1

end G
end PadicSections

end
