import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticReduction.Statements
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticPicardDivisibility.TorsionStatement
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticPicardDivisibility.ValuationRingOverAlgebraicNumbers
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticPicardDivisibility.GoodReductionModel
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticPicardDivisibility.ClassMaps
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticPlaces.PointOfPlace
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticUniformizers.Main
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticDivisors.Main
import Gln.AnabelianGeometry.Foundations.HyperellipticJacobian.BaseChange.Existence
import Gln.AnabelianGeometry.Foundations.HyperellipticJacobian.BaseChange.FieldEmbedding
import Gln.AnabelianGeometry.Foundations.HyperellipticJacobian.BaseChange.ClassMap

noncomputable section

open Polynomial

namespace PadicSections
namespace K

universe u

open AlgebraicResidueField in
theorem torsionAtAlgebraicPoints_of (hRed : ClassReductionExists.{u}) (hInj : ReductionInjectiveOnTorsion.{u}) : TorsionAtAlgebraicPoints.{u} := by
  classical
  intro Om F _ _ _ _ _ f g C hs hf n hn a ha
  obtain ⟨O, h1, h2⟩ := exists_valuationSubring_algebraic_residue Om
  have : IsAlgClosed (IsLocalRing.ResidueField O) := algClosed O h1 h2
  have hG : HasHyperellipticGoodReduction O (AlgebraicGoodReduction.integralPolynomial O h1 hf) g := AlgebraicGoodReduction.good O h1 h2 hf hs
  have hsb : KSmooth ((AlgebraicGoodReduction.integralPolynomial O h1 hf).map (IsLocalRing.residue O)) g :=
    AlgebraicGoodReduction.smooth_res O h1 h2 hf hs
  have hpos : 0 < ((AlgebraicGoodReduction.integralPolynomial O h1 hf).map (IsLocalRing.residue O)).natDegree := by
    rcases hsb.2.2.2 with h | h <;> omega
  obtain ⟨Fb, _, _, ⟨Cb⟩⟩ := J.s4Exists_proof (IsLocalRing.ResidueField O)
    ((AlgebraicGoodReduction.integralPolynomial O h1 hf).map (IsLocalRing.residue O)) hsb.2.1 hsb.2.2.1 hpos
  let C1 : KCurve Om F ((AlgebraicGoodReduction.integralPolynomial O h1 hf).map (algebraMap O Om)) :=
    AlgebraicGoodReduction.cu C (AlgebraicGoodReduction.integralModelPoly_map_algebraMap O h1 hf).symm
  let C2 : KCurve Om F (((AlgebraicGoodReduction.integralPolynomial O h1 hf).map (IsLocalRing.residue O)).map (j O h1 h2)) :=
    AlgebraicGoodReduction.cu C (AlgebraicGoodReduction.integralModelPoly_map_residue_map O h1 h2 hf).symm
  obtain ⟨red, hred⟩ := hRed Om O (AlgebraicGoodReduction.integralPolynomial O h1 hf) g F Fb C1 Cb hG
  obtain ⟨φ, hφ1, hφ2, hφ3⟩ := J.exists_funField_embedding_over_constants (IsLocalRing.ResidueField O) Om Fb F (j O h1 h2)
    ((AlgebraicGoodReduction.integralPolynomial O h1 hf).map (IsLocalRing.residue O)) Cb C2 hsb.2.2.1 hpos
  obtain ⟨τ, bc, -, hA, hA2, hbc⟩ := J.exists_class_map_of_embedding placeAtSomeChartPoint_holds placePointOnCurve_holds curvePointPlaceUnique_holds
    hyperellipticUniformizers_holds (IsLocalRing.ResidueField O) Om Fb F (j O h1 h2)
    ((AlgebraicGoodReduction.integralPolynomial O h1 hf).map (IsLocalRing.residue O)) g Cb C2 hsb φ hφ1 hφ2 hφ3
  have hRP : ∀ W, KRedPt C1 Cb g (τ W) W := by
    intro W
    rcases placeAtSomeChartPoint_holds _ Fb _ g Cb hsb W with ⟨x, y, hW⟩ | ⟨w, hW⟩
    · left
      refine ⟨⟨j O h1 h2 x, j_mem O h1 h2 x⟩, ⟨j O h1 h2 y, j_mem O h1 h2 y⟩, hA W x y hW, ?_⟩
      rw [res_j, res_j]
      exact hW
    · right
      refine ⟨0, ⟨j O h1 h2 w, j_mem O h1 h2 w⟩, ?_, ?_⟩
      · have h' : C1.IsSecondChartPoint g (τ W) 0 (j O h1 h2 w) := hA2 W w hW
        simpa using h'
      · rw [map_zero, res_j]
        exact hW
  have hid : ∀ z, red (bc z) = z := DivisorClassMap₂.pic_hom_eq_self_of_single (red.comp bc)
    (fun W => by rw [AddMonoidHom.comp_apply, hbc, hred _ _ (hRP W)])
  obtain ⟨D0, rfl⟩ := QuotientAddGroup.mk_surjective a
  have hnA : n • (DivisorClass₂ (D0 : B.HDiv Om F)) = 0 := by
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff,
      AddSubgroup.mem_addSubgroupOf] at ha
    unfold DivisorClass₂
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    simpa using ha
  have hnU : IsUnit (n : O) := by
    have hm : ((n : Om))⁻¹ ∈ O := h1 _ (by
      simpa using isAlgebraic_algebraMap (R := ℚ) (A := Om) ((n : ℚ)⁻¹))
    refine IsUnit.of_mul_eq_one (a := (n : O)) ⟨_, hm⟩ ?_
    apply Subtype.ext
    show ((n : O) : Om) * (n : Om)⁻¹ = 1
    rw [show ((n : O) : Om) = n from map_natCast (algebraMap O Om) n]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 (by omega))
  have hsm : n • bc (red (DivisorClass₂ (D0 : B.HDiv Om F))) = bc (red (n • DivisorClass₂ (D0 : B.HDiv Om F))) := by
    rw [map_nsmul, map_nsmul]
  have h0 := hInj Om O (AlgebraicGoodReduction.integralPolynomial O h1 hf) g F Fb C1 Cb red hG hred n hnU
    (DivisorClass₂ (D0 : B.HDiv Om F) - bc (red (DivisorClass₂ (D0 : B.HDiv Om F))))
    (by rw [map_sub, hid, sub_self])
    (by rw [smul_sub, hsm, hnA, map_zero, map_zero, sub_zero])
  have hA' := sub_eq_zero.1 h0
  obtain ⟨Db, hDb⟩ := QuotientAddGroup.mk_surjective (red (DivisorClass₂ (D0 : B.HDiv Om F)))
  have hDA : DivisorClass₂ (Db.mapDomain τ) = DivisorClass₂ (D0 : B.HDiv Om F) := by
    rw [← DivisorClassMap₂.map_divisorClass_eq_mapDomain τ bc hbc Db]
    conv_rhs => rw [hA']
    exact congrArg bc hDb
  have hprin : -(Db.mapDomain τ) + (D0 : B.HDiv Om F) ∈ B.Prin Om F := QuotientAddGroup.eq.1 hDA
  have hdeg : Db.mapDomain τ ∈ B.DegreeZeroDivisors Om F := by
    obtain ⟨h, hh0, hh⟩ := hprin
    have h3 : B.degHom Om F (-(Db.mapDomain τ) + (D0 : B.HDiv Om F)) = 0 :=
      hyperellipticPrincipalDegreeZero_holds Om F f g C hs h _ hh0 hh
    have h0' : B.degHom Om F (D0 : B.HDiv Om F) = 0 := D0.2
    show B.degHom Om F (Db.mapDomain τ) = 0
    rw [map_add, map_neg, h0'] at h3
    omega
  refine ⟨⟨Db.mapDomain τ, hdeg⟩, ?_, ?_⟩
  · rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
    simpa using hprin
  · intro V hV
    have hV' := Finsupp.mapDomain_support hV
    obtain ⟨W, -, rfl⟩ := Finset.mem_image.1 hV'
    rcases placeAtSomeChartPoint_holds _ Fb _ g Cb hsb W with ⟨x, y, hW⟩ | ⟨w, hW⟩
    · left
      exact ⟨j O h1 h2 x, j O h1 h2 y, j_alg O h1 h2 x, j_alg O h1 h2 y, hA W x y hW⟩
    · right
      exact ⟨j O h1 h2 w, j_alg O h1 h2 w, hA2 W w hW⟩

end K
end PadicSections

end
