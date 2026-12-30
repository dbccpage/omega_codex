import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.DivisiblePicard
import Gln.AnabelianGeometry.Foundations.Curves.NetClassMap.FiniteStabilizer
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.LevelSets
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.FromKernel02
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.Statement02
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.Statement
import Gln.AnabelianGeometry.Foundations.Curves.DegreeZeroClasses.FamilyStatement
import Gln.AnabelianGeometry.Foundations.Curves.ReducedDivisors.Statement02
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullback.PlaceBelow
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.Reduction
import Gln.AnabelianGeometry.Foundations.Curves.NetClassMap.Defs
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.Statement02
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisors.Statement02
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullback.PlaceBelow02
import Gln.AnabelianGeometry.Foundations.Curves.NetClassMap.ThetaClass
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

theorem finite_stabilizer_of_classOffLocus : SaVBlockOut → MovingFamilyClassOffLocus → SaE3Stab := by
  intro hV hO p l n k F k' F' _ _ _ _ _ _ be mp y Z B₀ g W N φ hI
  obtain ⟨hp, hp2, hl, hlp, hn, hpn, -, hF', -⟩ := hI
  obtain ⟨hk, hch, hCI, hFF⟩ := hF'
  classical
  have := hk
  have := hch
  have hS : SaVStd k' F' p l n := ⟨hk, hCI, hch, hp, hp2, hFF, hl, hlp, hn, hpn⟩
  have hWS : IsOddCharFunctionField p k' F' := ⟨hk, hch, hp, hp2, hFF⟩
  obtain ⟨-, -, -, -, hInf, hdeg1, -⟩ := PadicSections.V.CBaseT_base k' F' hFF
  obtain ⟨y₀⟩ := @Infinite.nonempty _ hInf
  obtain ⟨K₁, _, _, hK, Nn, m, yy, z, W₁, ph, c, bad, hOne, -, hFin⟩ := hV k' F' p l n hS y₀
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
  have hX := hFin c₀ hc₀ (bad ∪ hfin.toFinset)
  refine (hX.image (fun x => -(PicZeroToPic k' F' x))).subset ?_
  rintro de ⟨hde0, hde⟩
  obtain ⟨D, hD, rfl⟩ := AddSubgroup.mem_map.1 hde0
  refine ⟨QuotientAddGroup.mk ⟨-D, (DegreeZeroDivisors k' F').neg_mem hD⟩,
    ⟨-D, (DegreeZeroDivisors k' F').neg_mem hD, rfl, ?_⟩, ?_⟩
  · intro P hP hTh
    have hc : P ∉ hfin.toFinset := fun h => hP (Finset.mem_union_right _ h)
    apply hc
    rw [Set.Finite.mem_toFinset]
    set E := c₀ + -D + ∑ j, VPt (z j) P - W₁ with hEdef
    have hCC := classHasNoGoodReducedPair_of_wTh (l := l) (n := n) hWS hpn hl.two_le E hTh
    have hE0 : E ∈ DegreeZeroDivisors k' F' := by
      have hDd : degHom k' F' D = 0 := hD
      have hsum : degHom k' F' (∑ j, VPt (z j) P) = Nn := by
        have := deg_sum_single_one₂ hdeg1 (fun j => zP j P)
        rw [← this]
        show HDiv.deg _ = HDiv.deg _
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        exact VBelowMap.pointDivisor_eq_single_placeBelow hFF hK (z j) P
      show degHom k' F' E = 0
      rw [hEdef, map_sub, map_add, map_add, map_neg, hDd, hsum]
      show c₀.deg + -0 + (Nn : ℤ) - W₁.deg = 0
      rw [hc₀, hOne.1]
      ring
    have h2 := hde (QuotientAddGroup.mk E) (AddSubgroup.mem_map.2 ⟨E, hE0, rfl⟩) hCC
    apply h2
    rw [hMov P, QuotientAddGroup.mk'_apply, ← QuotientAddGroup.mk_add]
    congr 1
    rw [hEdef]
    abel
  · show -(QuotientAddGroup.mk (-D) : Pic k' F') = QuotientAddGroup.mk' (Prin k' F') D
    rw [QuotientAddGroup.mk_neg, neg_neg]
    rfl

end G
end PadicSections

end
