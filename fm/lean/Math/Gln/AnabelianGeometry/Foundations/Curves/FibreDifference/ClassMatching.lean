import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.DivisiblePicard
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisor.ClassMatching
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.GeometricStatements
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.RelationKey
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.FiniteValuesStatement
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.LevelSets
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.FromKernel02
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.Statement02
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.Statement
import Gln.AnabelianGeometry.Foundations.Curves.DegreeZeroClasses.FamilyStatement
import Gln.AnabelianGeometry.Foundations.Curves.ReducedDivisors.Statement02
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullback.PlaceBelow
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.Reduction
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisor.Reduction
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisor.PrincipalDegreeZero

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

theorem sa_movingClassesMatch_holds : MovingClassesMatch₂ := by
  intro p l n k F k' F' _ _ _ _ _ _ be mp y Z B₀ g W N φ hI K₁ _ _ hK N₁ m y₀ Y z W₁ ph cr bad
    hV hR K₁' _ _ hK' N₁' m' Y' z' W₁' ph' cr' bad' hV' c₀' hc0 X₀ hX₀ ι _ Dr hDr Φ hΦ
  obtain ⟨-, -, -, -, -, -, hCF, hCF', hT, -⟩ := hI
  obtain ⟨hk, -, -, hF⟩ := hCF
  obtain ⟨hk', -, -, hF'⟩ := hCF'
  have := hk
  have := hk'
  obtain ⟨-, -, -, -, -, hd1, -⟩ := PadicSections.V.CBaseT_base k F hF
  obtain ⟨-, -, -, -, -, hd1', -⟩ := PadicSections.V.CBaseT_base k' F' hF'
  classical
  refine ⟨(bad' : Set (HPlace k' K₁')) ∪ VBelowMap.placeBelowAlongEmbedding hF' hK' Y' ⁻¹'
    (be '' (VBelowMap.placeBelowAlongEmbedding hF hK Y '' (Φ ∪ (bad : Set (HPlace k K₁))))), ?_, ?_⟩
  · refine bad'.finite_toSet.union ?_
    exact (((hΦ.union bad.finite_toSet).image _).image _).preimage'
      fun b _ => VBelowMap.placeBelow_fiber_finite hF' hK' Y' b
  intro P' hP'
  simp only [Set.mem_union, Finset.mem_coe, Set.mem_preimage, not_or] at hP'
  obtain ⟨hb', hP'2⟩ := hP'
  obtain ⟨P, hP⟩ := VBelowMap.placeBelow_surjective hF hK Y (be.symm (VBelowMap.placeBelowAlongEmbedding hF' hK' Y' P'))
  have hPΦ : P ∉ Φ ∪ (bad : Set (HPlace k K₁)) := fun h =>
    hP'2 ⟨_, ⟨P, h, rfl⟩, by rw [hP]; exact be.apply_symm_apply _⟩
  simp only [Set.mem_union, Finset.mem_coe, not_or] at hPΦ
  obtain ⟨hPΦ, hPb⟩ := hPΦ
  refine ⟨P, hPΦ, ?_⟩
  have hGa' : (VPt Y' P' - Finsupp.single (be y₀) 1, MovingDivisor z' W₁' P') ∈ WGa k' F' n :=
    ⟨movingDivisor_mem_div0 hF' hK' hd1' z' W₁' hV'.1 P', movingPoint_divisor_mem_prin hF' hV' P' hb'⟩
  obtain ⟨D, hDGa, hmpD⟩ := hT.1 _ _ hGa'
  have hsymm : (divisorEquivOfPlaceEquiv be).symm (VPt Y' P' - Finsupp.single (be y₀) 1) =
      VPt Y P - Finsupp.single y₀ 1 := by
    rw [map_sub, VBelowMap.pointDivisor_eq_single_placeBelow hF' hK' Y' P', VBelowMap.pointDivisor_eq_single_placeBelow hF hK Y P, hP]
    simp [divisorEquivOfPlaceEquiv]
  have key : ∀ (a : HDiv k F) (h : (a, D) ∈ WGa k F n),
      a = (divisorEquivOfPlaceEquiv be).symm (VPt Y' P' - Finsupp.single (be y₀) 1) →
      mp ⟨_, h⟩ = QuotientAddGroup.mk (MovingDivisor z' W₁' P') := by
    rintro a h rfl
    exact hmpD
  have hE : (VPt Y P - Finsupp.single y₀ 1, D) ∈ WGa k F n := hsymm ▸ hDGa
  have hM0 := movingDivisor_mem_div0 hF hK hd1 z W₁ hV.1 P
  have hMp := movingPoint_divisor_mem_prin hF hV P hPb
  have hn : (n : ℤ) • (D - MovingDivisor z W₁ P) ∈ Prin k F := by
    have := (Prin k F).sub_mem hE.2 hMp
    convert this using 1
    ext V
    simp
    ring
  obtain ⟨T, hTr⟩ := hDr.2 _ ((DegreeZeroDivisors k F).sub_mem hE.1 hM0) hn
  refine ⟨T, ?_⟩
  have hmem : (VPt Y P - Finsupp.single y₀ 1, MovingDivisor z W₁ P + Dr T) ∈ WGa k F n := by
    refine ⟨(DegreeZeroDivisors k F).add_mem hM0 (hDr.1 T).1, ?_⟩
    have := (Prin k F).add_mem hMp (hDr.1 T).2
    convert this using 1
    ext V
    simp
    ring
  have hpr : MovingDivisor z W₁ P + Dr T - D ∈ Prin k F := by
    have := (Prin k F).neg_mem hTr
    convert this using 1
    ext V
    simp
    ring
  have h0 : ((0 : HDiv k F), MovingDivisor z W₁ P + Dr T - D) ∈ WGa k F n := by
    refine ⟨(DegreeZeroDivisors k F).sub_mem ((DegreeZeroDivisors k F).add_mem hM0 (hDr.1 T).1) hE.1, ?_⟩
    rw [zero_add]
    exact (Prin k F).zsmul_mem hpr _
  have hsplit : (⟨_, hmem⟩ : WGa k F n) = ⟨_, hE⟩ + ⟨_, h0⟩ := by
    apply Subtype.ext
    apply Prod.ext
    · show _ = _ + 0
      rw [add_zero]
    · show _ = D + (MovingDivisor z W₁ P + Dr T - D)
      ext V
      simp
  unfold MovingDivisorTorsionImage MovingDivisorClass
  rw [dif_pos hmem, map_add, hsplit, map_add, hT.2.2.1 _ h0 hpr, add_zero,
    key _ hE hsymm.symm, hX₀, QuotientAddGroup.mk_add]

end G
end PadicSections

end
