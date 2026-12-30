import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.DivisiblePicard
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisor.ConditionAtPlace
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.DefiningPolynomials
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.ClosedSetData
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
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisor.MemberMissesPlace
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisor.MovingLemma
import Gln.AnabelianGeometry.Foundations.Curves.GoodTriples.Main

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

theorem placesBelowPoint_finite {k F K₁ : Type} [Field k] [Field F] [Algebra k F] [Field K₁] [Algebra k K₁]
    [IsAlgClosed k] (hF : IsFunField k F) (hK : IsFunField k K₁) {N : ℕ} (Y : F →ₐ[k] K₁)
    (z : Fin N → F →ₐ[k] K₁) (P : HPlace k K₁) : (PlacesBelowPoint Y z P).Finite := by
  refine (Set.finite_range (fun o : Option (Fin N) =>
    Option.elim o (VBelowMap.placeBelowAlongEmbedding hF hK Y P) (fun j => VBelowMap.placeBelowAlongEmbedding hF hK (z j) P))).subset ?_
  rintro V (hV | ⟨j, hV⟩)
  · exact ⟨none, Subtype.ext hV.symm⟩
  · exact ⟨some j, Subtype.ext hV.symm⟩

theorem indexAtAlmostEveryPlace_holds : PadicSections.G.IndexAtAlmostEveryPlace := by
  intro p l n k F k' F' _ _ _ _ _ _ be mp y Z B₀ g W N φ hI K₁ _ _ hK N₁ m y₀ Y z W₁ ph cr bad hV hRl
    K₁' _ _ hK' N₁' m' Y' z' W₁' ph' cr' bad' hV' c₀' hc0 X₀ hX₀ ι _ Dr hDr T
  obtain ⟨hp, hp2, hl, hlp, hn, hpn, hCF, hCF', hT, -, -, -, -, -, hN⟩ := hI
  obtain ⟨hk, hch, -, hF⟩ := hCF
  obtain ⟨hk', hch', -, hF'⟩ := hCF'
  have := hk
  have := hch
  have := hk'
  have := hch'
  have hRed := hN.2.2.2.2.2.2.1
  obtain ⟨-, -, -, -, -, hd1, -⟩ := PadicSections.V.CBaseT_base k F hF
  have hS : IsOddCharFunctionField p k F := ⟨hk, hch, hp, hp2, hF⟩
  have hl0 : (l : k) ≠ 0 := by
    intro h
    rw [CharP.cast_eq_zero_iff k p] at h
    exact hlp ((Nat.prime_dvd_prime_iff_eq hp hl).1 h).symm
  classical
  set F₀ := B₀ + W with hF₀
  refine ((bad.finite_toSet).union ((F₀.support.finite_toSet).preimage'
    fun b _ => VBelowMap.placeBelow_fiber_finite hF hK Y b)).subset ?_
  intro P hP
  by_contra hc
  simp only [Set.mem_union, Finset.mem_coe, Set.mem_preimage, Finsupp.mem_support_iff, not_or,
    not_not] at hc
  obtain ⟨hPb, hPF⟩ := hc
  apply hP
  intro s s' hs hs' he
  have hms := netMemberAt_isNetMember_and_reduced hF ((hRed s).1 hs)
  have hms' := netMemberAt_isNetMember_and_reduced hF ((hRed s').1 hs')
  set Ms := NetMemberAt y g F₀ s with hMs
  set Ms' := NetMemberAt y g F₀ s' with hMs'
  set VP := VBelowMap.placeBelowAlongEmbedding hF hK Y P
  have hVP : VPt Y P = Finsupp.single VP 1 := VBelowMap.pointDivisor_eq_single_placeBelow hF hK Y P
  have hoff : Ms VP = 0 := member_apply_zP_eq_zero hF hK Y P y g F₀ Ms s hms.1 hPF he
  have hdiv : IsDivOf k F (E3a y g s) (Ms - F₀) := hms.1
  have hdiv' : IsDivOf k F (E3a y g s') (Ms' - F₀) := hms'.1
  have hpr : Ms - F₀ ∈ Prin k F := ⟨_, ne_zero_of_isDivOf₂ hF y₀ hdiv, hdiv⟩
  have hpr' : Ms' - F₀ ∈ Prin k F := ⟨_, ne_zero_of_isDivOf₂ hF y₀ hdiv', hdiv'⟩
  have ht1 : (Ms - F₀, (0 : HDiv k F)) ∈ WGa k F n :=
    ⟨(DegreeZeroDivisors k F).zero_mem, by rw [smul_zero, add_zero]; exact hpr⟩
  have ht2 : (Ms' - F₀, (0 : HDiv k F)) ∈ WGa k F n :=
    ⟨(DegreeZeroDivisors k F).zero_mem, by rw [smul_zero, add_zero]; exact hpr'⟩
  rw [netMap_eq_of_isDivOf hF y₀ mp hdiv ht1, netMap_eq_of_isDivOf hF y₀ mp hdiv' ht2]
  have hM0 := movingDivisor_mem_div0 hF hK hd1 z W₁ hV.1 P
  have hMp := movingPoint_divisor_mem_prin hF hV P hPb
  have hQ : (VPt Y P - Finsupp.single y₀ 1, MovingDivisor z W₁ P + Dr T) ∈ WGa k F n := by
    refine ⟨(DegreeZeroDivisors k F).add_mem hM0 (hDr.1 T).1, ?_⟩
    have := (Prin k F).add_mem hMp (hDr.1 T).2
    convert this using 1
    ext V
    simp
    ring
  have hc : MovingDivisorTorsionImage n mp X₀ Y z W₁ y₀ Dr P T = mp (X₀ + ⟨_, hQ⟩) := by
    unfold MovingDivisorTorsionImage
    rw [dif_pos hQ]
  rw [hc]
  have hh : ((Ms + VPt Y P) - (F₀ + VPt Y P) - (Ms' - F₀), (0 : HDiv k F)) ∈ WGa k F n := by
    refine ⟨(DegreeZeroDivisors k F).zero_mem, ?_⟩
    have := (Prin k F).sub_mem hpr hpr'
    convert this using 1
    ext V
    simp
  have hadd : mp (X₀ + ⟨_, hQ⟩ + ⟨_, hh⟩) =
      mp (X₀ + ⟨_, hQ⟩) + mp ⟨_, ht1⟩ - mp ⟨_, ht2⟩ := by
    have : (X₀ + ⟨_, hQ⟩ + ⟨_, hh⟩ : WGa k F n) = X₀ + ⟨_, hQ⟩ + ⟨_, ht1⟩ - ⟨_, ht2⟩ := by
      apply Subtype.ext
      ext V <;> simp <;> ring
    rw [this, map_sub, map_add]
  rw [← hadd]
  have hA0 : 0 ≤ Ms + VPt Y P := by
    rw [hVP]
    exact add_nonneg hms.2.1 (Finsupp.single_nonneg.2 zero_le_one)
  have hA1 : ∀ V, (Ms + VPt Y P) V ≤ 1 := by
    intro V
    rw [hVP, Finsupp.add_apply]
    by_cases hv : V = VP
    · subst hv
      rw [hoff, Finsupp.single_eq_same]
      norm_num
    · rw [Finsupp.single_apply, if_neg (Ne.symm hv)]
      simpa using hms.2.2 V
  have hdA : IsDivOf k F (E3a y g s) ((Ms + VPt Y P) - (F₀ + VPt Y P)) := by
    convert hdiv using 1
    abel
  have hdB : IsDivOf k F (E3a y g s') (Ms' - F₀) := hdiv'
  have hPts := placesBelowPoint_finite hF hK Y z P
  have hK1 := no_good_pair_criterion_holds p l n k F k' F' hp hp2 hl hl0 hn hpn hF hF' be mp hT (F₀ + VPt Y P) F₀
    (Ms + VPt Y P) Ms' (X₀ + ⟨_, hQ⟩) (E3a y g s) (E3a y g s')
    (ne_zero_of_isDivOf₂ hF y₀ hdiv) (ne_zero_of_isDivOf₂ hF y₀ hdiv') hdA hdB hA0 hms'.2.1 hA1
    hms'.2.2 hh hPts.toFinset
  beta_reduce at hK1
  rw [hK1, indexCondition_meets_or_not_good p l n hS mp hT.2.2.1 y₀ c₀' X₀ hX₀ F₀ (VPt Y P) (MovingDivisor z W₁ P + Dr T)
    (Ms + VPt Y P) Ms' hQ hPts.toFinset, Set.Finite.coe_toFinset]
  refine forall₂_congr fun Zi _ => imp_congr_right fun _ => ?_
  unfold IndexConditionAt
  have hE : Zi.2.2 + Dr T + (∑ j, VPt (z j) P - W₁) = Zi.2.2 + (MovingDivisor z W₁ P + Dr T) := by
    unfold MovingDivisor
    abel
  rw [hE]

end G
end PadicSections

end
