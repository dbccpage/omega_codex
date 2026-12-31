import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GenericPlaceEvaluation.FrobeniusEmbedding
import Gln.AnabelianGeometry.Foundations.Curves.GenericPlaceEvaluation.IteratedClassLifting
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.EqualCharacteristic
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.Main
import Gln.AnabelianGeometry.Foundations.Curves.GenusConstantExtension.Main
import Gln.AnabelianGeometry.Foundations.Curves.HenselNormLifting.LiftingSeparatingCase
import Gln.AnabelianGeometry.Foundations.Curves.LiftingChoices.Main
import Gln.AnabelianGeometry.Foundations.Curves.LiftingChoices.ResidueFieldChoices
import Gln.AnabelianGeometry.Foundations.Curves.LiftingChoices.LiftedChoices
import Gln.AnabelianGeometry.Foundations.Curves.NormPolynomial.Main
import Gln.AnabelianGeometry.Foundations.Curves.NormJacobian.Main
import Gln.AnabelianGeometry.Foundations.Curves.HenselNormLifting.DivisorCount
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.ClosedRankOne
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.KernelOfReduction.Representation
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace G
namespace GenericDivisorDivisibility

open PadicSections.B PadicSections.V

theorem liftCl : PrincipalReductionClassLifting :=
  classLifting_of_pointLifting (point_lifting_of_separating_count (liftingChoices_of_residue_of_base residueField_lifting_choices lifts_of_residueField_choices)
    exists_integral_norm_polynomial norm_equations_jacobian_nondegenerate (divisor_eq_nsmul_sum_places_over F0_holds.2.1))

theorem div_xi {k K Om F : Type} [Field k] [Field K] [Algebra k K] [Field Om] [Algebra K Om]
    [Algebra k Om] [IsScalarTower k K Om] [Field F] [Algebra Om F] [Algebra K F]
    (hB : IsBaseChangeFunctionField k K Om F) (xi : K →+* Om)
    (hxik : ∀ c : k, xi (algebraMap k K c) = algebraMap k Om c)
    (hAlg : @Algebra.IsAlgebraic K Om _ _ xi.toAlgebra) (P1 : HPlace k K) (xP cP1 : HPlace Om F)
    (hxP : ∀ a : K, xP.1.valuation (algebraMap K F a - algebraMap Om F (xi a)) < 1)
    (hc1 : cP1.1.comap (algebraMap K F) = P1.1) (l c : ℕ) (hl : l.Prime) (hlk : (l : k) ≠ 0) :
    ∃ E : HDiv Om F,
      Finsupp.single xP 1 - Finsupp.single cP1 1 - (l ^ c : ℕ) • E ∈ Prin Om F := by
  obtain ⟨hk, hL, hA, hLA, hkc, hli, hgen⟩ := hB
  haveI := hk
  haveI := hA
  obtain ⟨O, hO, hset, hkO, hres⟩ := FrobeniusTwistEmbedding.O_ex hk hL hA xi hxik hAlg P1
  haveI : IsAlgClosed (IsLocalRing.ResidueField O) := hset.2.2.1
  let j : k →+* O := (algebraMap k Om).codRestrict O (fun c => hkO c)
  let e : k →+* IsLocalRing.ResidueField O := (IsLocalRing.residue O).comp j
  have he : Function.Bijective e := ⟨e.injective, fun b => by
    obtain ⟨c, h, hb⟩ := hres b
    exact ⟨c, hb⟩⟩
  let eq := RingEquiv.ofBijective e he
  letI : Algebra (IsLocalRing.ResidueField O) K :=
    ((algebraMap k K).comp eq.symm.toRingHom).toAlgebra
  have hcres : ∀ (c : k) (h : algebraMap k Om c ∈ O),
      algebraMap (IsLocalRing.ResidueField O) K (IsLocalRing.residue O ⟨_, h⟩) =
        algebraMap k K c := by
    intro c h
    show algebraMap k K (eq.symm (IsLocalRing.residue O ⟨_, h⟩)) = _
    congr 1
    apply eq.injective
    rw [RingEquiv.apply_symm_apply]
    rfl
  have hC3 : ConstantReductionRankOne := constantCurve_goodReduction_of_genus_invariant genusInvariantUnderConstantExtension_main F0_holds.1 F0_holds.2.1
  obtain ⟨G, -, hnd, -, hxi, hQ⟩ := hC3 k Om O hset hkO hres K hcres hL F hkc hli hgen
  have hall : AllDegOne Om F := (CBaseT_base Om F G.fun_F).2.2.2.2.2.1
  have h : G.DegreeOnePlaceReductionUnique := F0_holds.1 Om O F K (closedRankOne_of_isClosedEquicharValuedField hset) inferInstance G hnd
  let W : HPlace (IsLocalRing.ResidueField O) K :=
    ⟨P1.1, fun b => by
      show algebraMap k K _ ∈ P1.1
      exact P1.2.1 _, P1.2.2⟩
  let xiA : K →ₐ[k] Om := { xi with commutes' := hxik }
  have hr1 : G.RedAt xP W := hxi xiA xP hxP W hO.symm
  have hr2 : G.RedAt cP1 W := hQ cP1 W hc1
  have hp1 : G.redPt2 h xP (hall xP) = W :=
    (h xP (hall xP)).2 _ _ (h xP (hall xP)).1.choose_spec.1 hr1
  have hp2 : G.redPt2 h cP1 (hall cP1) = W :=
    (h cP1 (hall cP1)).2 _ _ (h cP1 (hall cP1)).1.choose_spec.1 hr2
  have hD0 : Finsupp.single xP 1 - Finsupp.single cP1 1 ∈ DegreeZeroDivisors Om F := by
    show degHom Om F _ = 0
    rw [map_sub]
    simp [degHom, HDiv.deg, Finsupp.sum_single_index, hall xP, hall cP1]
  have hred : G.redDiv2 h (Finsupp.single xP 1 - Finsupp.single cP1 1) ∈
      Prin (IsLocalRing.ResidueField O) K := by
    rw [map_sub, redDiv_single G h xP (hall xP), redDiv_single G h cP1 (hall cP1), hp1,
      hp2, sub_self]
    exact zero_mem _
  have hlk' : (l : IsLocalRing.ResidueField O) ≠ 0 := by
    have := (map_ne_zero e).2 hlk
    simpa using this
  exact IteratedClassLifting.lift_iter liftCl O hset hall G hnd h l hl hlk' c _ hD0 hred

end GenericDivisorDivisibility
end G
end PadicSections
