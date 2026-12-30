import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AlgebraicCurve.CurveModel
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AlgebraicCurve.PlaceEvaluation
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AlgebraicCurve.RatFuncPlaces
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AlgebraicCurve.DivisorClassGroup
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AlgebraicCurve.IsCurveOver
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.SmoothCurves.OpenComplementFinite
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.PlaceEvaluation.ZeroIffOrderPositive
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CerednikDrinfeld.FakeEllipticModuli
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.ComplexUniformization.PointNeighbourhoodBall
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Analysis.SeveralComplexVariables.HolomorphicIsContinuouslyDifferentiable
section
namespace FermatProofs.S_AlgebraicCurve_CurveModel_ffEquiv_symm_mem_and_evalAt_pointEquivPlace_eq_stalkClosedPointTo
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry AlgebraicCurve

universe u v

theorem solution
    {K : Type u} [Field K] [IsAlgClosed K] {L : Type v} [Field L] [Algebra K L]
    (M : CurveModel K L) (pt : {q : Spec (CommRingCat.of K) ⟶ M.C // q ≫ M.toBase = 𝟙 _})
    (s : M.C.presheaf.stalk (pt.1.base (IsLocalRing.closedPoint K))) :
    ∃ h : M.functionFieldEquiv.symm (algebraMap _ M.C.functionField s) ∈ (M.pointEquivPlace pt).toValuationSubring,
      IsLocalRing.residue (M.pointEquivPlace pt).toValuationSubring ⟨_, h⟩ =
        algebraMap K (M.pointEquivPlace pt).ResidueField ((Scheme.stalkClosedPointTo pt.1).hom s) ∧
      (M.pointEquivPlace pt).evalAt (M.functionFieldEquiv.symm (algebraMap _ M.C.functionField s)) =
        (Scheme.stalkClosedPointTo pt.1).hom s := by
  classical

  let x₀ : closedPoints M.C := pointEquivClosedPoint M.toBase pt
  have hx₀ : x₀.1 = pt.1.base (IsLocalRing.closedPoint K) := rfl
  let ι : M.C.presheaf.stalk (pt.1.base (IsLocalRing.closedPoint K)) →+* L :=
    (M.functionFieldEquiv.symm : M.C.functionField ≃+* L).toRingHom.comp (algebraMap _ M.C.functionField)
  have hιapp : ∀ r, ι r = M.functionFieldEquiv.symm (algebraMap _ M.C.functionField r) := fun r => rfl
  have hrange : ι.range = (M.pointEquivPlace pt).toValuationSubring.toSubring := M.range_stalk_eq x₀
  have hmem : ∀ r, ι r ∈ (M.pointEquivPlace pt).toValuationSubring := fun r => by
    have h : ι r ∈ ι.range := ⟨r, rfl⟩
    rw [hrange] at h
    exact h
  have hιinj : Function.Injective ι :=
    (M.functionFieldEquiv.symm.injective).comp (IsFractionRing.injective _ _)
  refine ⟨hmem s, ?_⟩

  set c : K := (Scheme.stalkClosedPointTo pt.1).hom s with hc
  let κ : K →+* M.C.presheaf.stalk (pt.1.base (IsLocalRing.closedPoint K)) :=
    (M.C.presheaf.germ ⊤ (pt.1.base (IsLocalRing.closedPoint K)) trivial).hom.comp
      (M.toBase.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom)

  have hsec : ∀ y : Γ(Spec (CommRingCat.of K), ⊤), (pt.1.app ⊤).hom (M.toBase.appTop.hom y) = y := by
    intro y
    have h := Scheme.Hom.comp_appTop pt.1 M.toBase
    rw [pt.2] at h
    have h2 := congrArg (fun φ : Γ(Spec (CommRingCat.of K), ⊤) ⟶ Γ(Spec (CommRingCat.of K), ⊤) => φ.hom y) h
    simp at h2
    exact h2.symm
  have hκeval : ∀ a : K, (Scheme.stalkClosedPointTo pt.1).hom (κ a) = a := by
    intro a
    show ((M.C.presheaf.germ ⊤ (pt.1.base (IsLocalRing.closedPoint K)) trivial) ≫
      Scheme.stalkClosedPointTo pt.1).hom (M.toBase.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom a)) = a
    rw [Scheme.germ_stalkClosedPointTo pt.1 ⊤ trivial]
    simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply, Iso.trans_hom, Functor.mapIso_hom,
      Iso.op_hom, eqToIso.hom, hsec]
    try simp only [RingHom.id_apply]
    change ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ (Scheme.ΓSpecIso (CommRingCat.of K)).hom).hom a = a
    rw [Iso.inv_hom_id]
    rfl

  have hκι : ∀ a : K, ι (κ a) = algebraMap K L a := by
    intro a
    have h1 : algebraMap (M.C.presheaf.stalk (pt.1.base (IsLocalRing.closedPoint K))) M.C.functionField (κ a) =
        baseToFunctionField M.toBase a := by
      change (M.C.presheaf.germ ⊤ (pt.1.base (IsLocalRing.closedPoint K)) trivial ≫
        M.C.presheaf.stalkSpecializes _).hom (M.toBase.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom a)) = _
      rw [TopCat.Presheaf.germ_stalkSpecializes]
      rfl
    rw [hιapp, h1]
    apply M.functionFieldEquiv.injective
    rw [RingEquiv.apply_symm_apply, M.functionFieldEquiv_algebraMap]

  set m := s - κ c with hm
  have hm0 : (Scheme.stalkClosedPointTo pt.1).hom m = 0 := by
    rw [hm, map_sub, hκeval, hc, sub_self]
  have hmunit : ¬ IsUnit m := by
    intro hu
    have := hu.map (Scheme.stalkClosedPointTo pt.1).hom
    rw [hm0] at this
    exact not_isUnit_zero this
  have hιm : ¬ IsUnit (⟨ι m, hmem m⟩ : (M.pointEquivPlace pt).toValuationSubring) := by
    rintro ⟨u, hu⟩
    apply hmunit

    have hinv : ((u⁻¹ : ((M.pointEquivPlace pt).toValuationSubring)ˣ) : (M.pointEquivPlace pt).toValuationSubring).1 ∈ ι.range := by
      rw [hrange]; exact ((u⁻¹ : ((M.pointEquivPlace pt).toValuationSubring)ˣ) : (M.pointEquivPlace pt).toValuationSubring).2
    obtain ⟨m', hm'⟩ := hinv
    have hmul : ι (m * m') = ι 1 := by
      rw [map_mul, map_one, hm']
      have := congrArg (fun z : (M.pointEquivPlace pt).toValuationSubring => (z : L)) u.mul_inv
      simpa [hu] using this
    exact IsUnit.of_mul_eq_one m' (hιinj hmul)
  have hres0 : IsLocalRing.residue (M.pointEquivPlace pt).toValuationSubring ⟨ι m, hmem m⟩ = 0 := by
    rw [IsLocalRing.residue_eq_zero_iff]
    exact (IsLocalRing.mem_maximalIdeal _).mpr hιm

  have hsplit : (⟨ι s, hmem s⟩ : (M.pointEquivPlace pt).toValuationSubring) =
      algebraMap K (M.pointEquivPlace pt).toValuationSubring c + ⟨ι m, hmem m⟩ := by
    apply Subtype.ext
    show ι s = (algebraMap K (M.pointEquivPlace pt).toValuationSubring c : L) + ι m
    rw [Place.coe_algebraMap, ← hκι c, ← map_add, hm, add_sub_cancel]
  have hres : IsLocalRing.residue (M.pointEquivPlace pt).toValuationSubring ⟨ι s, hmem s⟩ =
      algebraMap K (M.pointEquivPlace pt).ResidueField c := by
    rw [hsplit, map_add, hres0, add_zero]
    rfl
  refine ⟨?_, ?_⟩
  · simpa only [hιapp] using hres
  · rw [← hιapp s, Place.evalAt_of_mem _ (hmem s), hres]
    exact Place.residueInv_algebraMap _ c
end S_AlgebraicCurve_CurveModel_ffEquiv_symm_mem_and_evalAt_pointEquivPlace_eq_stalkClosedPointTo
end FermatProofs
end
section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry AlgebraicCurve
universe u v

theorem AlgebraicCurve.CurveModel.functionFieldEquiv_symm_mem_and_evalAt_pointEquivPlace_eq_stalkClosedPointTo
    {K : Type u} [Field K] [IsAlgClosed K] {L : Type v} [Field L] [Algebra K L]
    (M : CurveModel K L) (pt : {q : Spec (CommRingCat.of K) ⟶ M.C // q ≫ M.toBase = 𝟙 _})
    (s : M.C.presheaf.stalk (pt.1.base (IsLocalRing.closedPoint K))) :
    ∃ h : M.functionFieldEquiv.symm (algebraMap _ M.C.functionField s) ∈ (M.pointEquivPlace pt).toValuationSubring,
      IsLocalRing.residue (M.pointEquivPlace pt).toValuationSubring ⟨_, h⟩ =
        algebraMap K (M.pointEquivPlace pt).ResidueField ((Scheme.stalkClosedPointTo pt.1).hom s) ∧
      (M.pointEquivPlace pt).evalAt (M.functionFieldEquiv.symm (algebraMap _ M.C.functionField s)) =
        (Scheme.stalkClosedPointTo pt.1).hom s := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicCurve_CurveModel_ffEquiv_symm_mem_and_evalAt_pointEquivPlace_eq_stalkClosedPointTo.solution
end
section
namespace FermatProofs.S_AlgebraicCurve_Place_isRational_of_range_stalk_section_eq

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing Opposite

namespace RatPlaceAux

theorem residue_germ_surjective (k : Type u) [Field k] :
    Function.Surjective (fun t : Γ(Spec (CommRingCat.of k), ⊤) =>
      (Spec (CommRingCat.of k)).residue (closedPoint k)
        ((Spec (CommRingCat.of k)).presheaf.germ ⊤ (closedPoint k) trivial t)) := by
  intro z
  obtain ⟨s, rfl⟩ := (Spec (CommRingCat.of k)).residue_surjective (closedPoint k) z
  obtain ⟨U, hU, t, rfl⟩ := TopCat.Presheaf.germ_exist (Spec (CommRingCat.of k)).presheaf s
  have hUtop : U = ⊤ := by
    ext y
    simp only [TopologicalSpace.Opens.coe_top, Set.mem_univ, iff_true]
    rw [Subsingleton.elim y (closedPoint k)]
    exact hU
  subst hUtop
  exact ⟨t, rfl⟩

end RatPlaceAux

open RatPlaceAux in
theorem solution
    {k : Type u} [Field k] {X : Scheme.{u}} (c : X ⟶ Spec (CommRingCat.of k)) [IsIntegral X]
    (σ : Spec (CommRingCat.of k) ⟶ X) (hσ : σ ≫ c = 𝟙 _) :
    letI := (AlgebraicCurve.baseToFunctionField c).toAlgebra
    ∀ (v : AlgebraicCurve.Place k X.functionField),
      (algebraMap (X.presheaf.stalk (σ.base (IsLocalRing.closedPoint k))) X.functionField).range =
        v.toValuationSubring.toSubring → v.IsRational := by
  letI := (AlgebraicCurve.baseToFunctionField c).toAlgebra
  intro v hv

  set x : X := σ.base (closedPoint k) with hxdef
  let A : Type u := X.presheaf.stalk x
  let φ : A →+* X.functionField := algebraMap A X.functionField
  have hφinj : Function.Injective φ := IsFractionRing.injective A X.functionField

  let ι : k →+* Γ(Spec (CommRingCat.of k), ⊤) := (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
  let toA : k →+* A := (X.presheaf.germ ⊤ x trivial).hom.comp (c.appTop.hom.comp ι)
  have hcompat : ∀ a : k, φ (toA a) = algebraMap k X.functionField a := by
    intro a
    show φ ((X.presheaf.germ ⊤ x trivial).hom (c.appTop.hom (ι a))) =
      (X.presheaf.germ ⊤ (genericPoint X) trivial).hom (c.appTop.hom (ι a))
    have := X.presheaf.germ_stalkSpecializes (U := ⊤) (y := x) trivial (x := genericPoint X)
      ((genericPoint_spec X).specializes (trivial : x ∈ (⊤ : Set X)))
    exact congrArg (fun f => f.hom (c.appTop.hom (ι a))) this

  let g : A →+* (Spec (CommRingCat.of k)).residueField (closedPoint k) :=
    ((Spec (CommRingCat.of k)).residue (closedPoint k)).hom.comp (σ.stalkMap (closedPoint k)).hom
  have hg : ∀ a : k, g (toA a) =
      (Spec (CommRingCat.of k)).residue (closedPoint k)
        ((Spec (CommRingCat.of k)).presheaf.germ ⊤ (closedPoint k) trivial (ι a)) := by
    intro a
    show (Spec (CommRingCat.of k)).residue (closedPoint k)
        ((X.presheaf.germ ⊤ x trivial ≫ σ.stalkMap (closedPoint k)).hom (c.appTop.hom (ι a))) = _
    rw [Scheme.Hom.germ_stalkMap σ ⊤ (closedPoint k) trivial]
    show (Spec (CommRingCat.of k)).residue (closedPoint k)
        (((Spec (CommRingCat.of k)).presheaf.germ ⊤ (closedPoint k) trivial).hom ((c.appTop ≫ σ.appTop).hom (ι a))) = _
    rw [← Scheme.Hom.comp_appTop, hσ, Scheme.Hom.id_appTop]
    rfl

  have hconst : ∀ s : A, ∃ a : k, s - toA a ∈ maximalIdeal A := by
    intro s
    obtain ⟨t, ht⟩ := residue_germ_surjective k (g s)
    obtain ⟨a, rfl⟩ := (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv.symm.surjective t
    refine ⟨a, ?_⟩
    have h0 : g (s - toA a) = 0 := by rw [map_sub, hg, sub_eq_zero]; exact ht.symm
    rw [mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    exact (hu.map g).ne_zero h0

  intro z
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
  have hy : (y : X.functionField) ∈ φ.range := by rw [hv]; exact y.2
  obtain ⟨s, hs⟩ := hy
  obtain ⟨a, ha⟩ := hconst s
  refine ⟨a, ?_⟩

  show Ideal.Quotient.mk _ (⟨algebraMap k X.functionField a, v.algebraMap_mem' a⟩ : v.toValuationSubring) = Ideal.Quotient.mk _ y
  rw [Ideal.Quotient.eq, mem_maximalIdeal, mem_nonunits_iff]

  have hm : toA a - s ∈ maximalIdeal A := by simpa using neg_mem ha
  rintro ⟨w, hw⟩

  have hw1 := congrArg Subtype.val w.val_inv
  rw [hw] at hw1
  obtain ⟨t, ht⟩ : ((w⁻¹ : (v.toValuationSubring)ˣ) : v.toValuationSubring).1 ∈ φ.range := by
    rw [hv]; exact ((w⁻¹ : (v.toValuationSubring)ˣ) : v.toValuationSubring).2
  have hval : ((⟨algebraMap k X.functionField a, v.algebraMap_mem' a⟩ : v.toValuationSubring) - y).1 = φ (toA a - s) := by
    show algebraMap k X.functionField a - (y : X.functionField) = _
    rw [map_sub, hcompat, hs]
  have hprod : φ ((toA a - s) * t) = φ 1 := by
    rw [map_mul, map_one, ← hval, ht]
    exact hw1
  have hunit : IsUnit (toA a - s) := IsUnit.of_mul_eq_one t (hφinj hprod)
  exact (mem_maximalIdeal _ |>.mp hm) hunit
end S_AlgebraicCurve_Place_isRational_of_range_stalk_section_eq
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

theorem AlgebraicCurve.Place.isRational_of_range_stalk_section_eq
    {k : Type u} [Field k] {X : Scheme.{u}} (c : X ⟶ Spec (CommRingCat.of k)) [IsIntegral X]
    (σ : Spec (CommRingCat.of k) ⟶ X) (hσ : σ ≫ c = 𝟙 _) :
    letI := (AlgebraicCurve.baseToFunctionField c).toAlgebra
    ∀ (v : AlgebraicCurve.Place k X.functionField),
      (algebraMap (X.presheaf.stalk (σ.base (IsLocalRing.closedPoint k))) X.functionField).range =
        v.toValuationSubring.toSubring → v.IsRational := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicCurve_Place_isRational_of_range_stalk_section_eq.solution
end
section
namespace FermatProofs.S_AlgebraicCurve_CurveModel_isRational_pointEquivPlace

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry

universe u v

theorem solution
    {K : Type u} [Field K] [IsAlgClosed K] {L : Type v} [Field L] [Algebra K L]
    (M : AlgebraicCurve.CurveModel K L)
    (x : {p : Spec (CommRingCat.of K) ⟶ M.C // p ≫ M.toBase = 𝟙 _}) :
    (M.pointEquivPlace x).IsRational := by
  classical
  letI := M.functionFieldAlgebra
  have hff : ∀ a : K, M.functionFieldEquiv (algebraMap K L a) = algebraMap K M.C.functionField a := M.functionFieldEquiv_algebraMap

  have hrat' : (AlgebraicCurve.Place.congrRingEquiv M.functionFieldEquiv hff (M.pointEquivPlace x)).IsRational := by
    refine AlgebraicCurve.Place.isRational_of_range_stalk_section_eq M.toBase x.1 x.2
      (AlgebraicCurve.Place.congrRingEquiv M.functionFieldEquiv hff (M.pointEquivPlace x)) ?_
    rw [AlgebraicCurve.Place.congrRingEquiv_toValuationSubring]
    have h := M.range_stalk_eq (pointEquivClosedPoint M.toBase x)
    ext g
    constructor
    · rintro ⟨s, rfl⟩
      show M.functionFieldEquiv.symm (algebraMap _ _ s) ∈ (M.pointEquivPlace x).toValuationSubring
      have : M.functionFieldEquiv.symm (algebraMap _ _ s) ∈ (M.placeOfPoint (pointEquivClosedPoint M.toBase x)).toValuationSubring.toSubring :=
        h ▸ ⟨s, rfl⟩
      exact this
    · intro hg
      have hg' : M.functionFieldEquiv.symm g ∈ (M.placeOfPoint (pointEquivClosedPoint M.toBase x)).toValuationSubring.toSubring := hg
      rw [← h] at hg'
      obtain ⟨s, hs⟩ := hg'
      refine ⟨s, M.functionFieldEquiv.symm.injective ?_⟩
      exact hs

  intro r
  obtain ⟨a, ha⟩ := hrat' (AlgebraicCurve.Place.congrResidueAlgEquiv M.functionFieldEquiv hff (M.pointEquivPlace x) r)
  refine ⟨a, (AlgebraicCurve.Place.congrResidueAlgEquiv M.functionFieldEquiv hff (M.pointEquivPlace x)).injective ?_⟩
  rw [AlgEquiv.commutes]
  exact ha
end S_AlgebraicCurve_CurveModel_isRational_pointEquivPlace
end FermatProofs
end
section
attribute [-instance] AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation
attribute [-simp] AlgebraicCurve.Place.congrEquiv_symm_apply AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply AlgebraicCurve.RationalFunctionField.deg_placeOfPoint

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry

universe u v

theorem AlgebraicCurve.CurveModel.isRational_pointEquivPlace
    {K : Type u} [Field K] [IsAlgClosed K] {L : Type v} [Field L] [Algebra K L]
    (M : AlgebraicCurve.CurveModel K L)
    (x : {p : Spec (CommRingCat.of K) ⟶ M.C // p ≫ M.toBase = 𝟙 _}) :
    (M.pointEquivPlace x).IsRational := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicCurve_CurveModel_isRational_pointEquivPlace.solution
end
section
namespace FermatProofs.S_AlgebraicCurve_CurveModel_isOpen_and_differentiableAt_appLE_pointEquivPlace_symm_of_meromorphicOrderAt_eq_ord
attribute [-instance] AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.instFundamentalIdentityOfSumRamificationInertia AlgebraicCurve.Place.instIsScalarTowerResidueFieldRestrictPushforward AlgebraicCurve.Place.instAlgebraResidueFieldRestrictPushforward AlgebraicCurve.Place.instIsLocalHomRestrictInclusion AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupDivisor AlgebraicCurve.Pic0.instModuleZModTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instDistribMulActionTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instSMulTorsion AlgebraicCurve.SemilinearAut.instMulActionSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instSMulCommClassZModTorsion AlgebraicCurve.SemilinearAut.instMulSemiringActionSubtypeProdRingAutMemSubgroup instDecEqAlgebraicClosureRat WeierstrassCurve.Affine.Point.instDistribMulActionAlgEquiv WeierstrassCurve.Affine.Point.instModuleZModTorsionBy WeierstrassCurve.Affine.Point.instSMulTorsionBy WeierstrassCurve.Affine.Point.instDistribMulActionTorsionBy WeierstrassCurve.Affine.Point.instSMulAlgEquiv WeierstrassCurve.Affine.Point.instSMulCommClassAlgEquivZModTorsionBy ModularCurve.Gamma0Pair.isElliptic
attribute [-simp] AlgebraicCurve.Place.congrEquiv_symm_apply AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply AlgebraicCurve.RationalFunctionField.deg_placeOfPoint ModularCurve.coe_nodeEquivOfPlaces_apply ModularCurve.widthOfPlaces_mk ModularCurve.smulNodePairEmb_apply ModularCurve.card_nodePairsOfPlaces ModularCurve.smulNodePair_snd ModularCurve.smulNodePair_fst ModularCurve.coe_nodeEquivOfPlaces_symm_apply ModularCurve.coe_jGeomGen ModularCurve.coe_jNGeomGen ModularCurve.coe_uniformizerMod ModularCurve.qSeriesBar_jInvariantElement ModularCurve.qInftyPlaceMod_toValuationSubring ModularCurve.qInftyPlaceBar_toValuationSubring ModularCurve.qSeriesBar_zero ModularCurve.qSeriesBar_add ModularCurve.cuspInftyFull_toValuationSubring ModularCurve.qInftyPlaceRat_toValuationSubring ModularCurve.qSeriesBar_mul ModularCurve.qSeriesBar_div ModularCurve.qSeriesBar_eq_zero_iff ModularCurve.coe_uniformizerBar ModularCurve.qSeriesBar_pow ModularCurve.cuspInfty_toValuationSubring ModularCurve.qSeriesBar_one ModularCurve.qSeriesBar_inv ModularCurve.qSeriesBar_sub ModularCurve.qSeriesBar_neg ModularCurve.qExpand_coeff_mul ModularCurve.qExpandₐ_apply ModularCurve.jExpansionLevel_one ModularCurve.qExpand_single ModularCurve.dedekindPsi_one ModularCurve.ModularPolynomialData.mk.sizeOf_spec ModularCurve.evalAtJ_X
attribute [-simp] ModularCurve.ModularPolynomialData.mk.injEq ModularCurve.constantCoeff_jNum ModularCurve.constantCoeff_eisenstein4 ModularCurve.qExpand_C ModularCurve.coeff_jQExpansion_neg_one ModularCurve.constantCoeff_jNumeratorSeriesRat ModularCurve.jExpansionAtQPowOverField_one AlgebraicCurve.IsFrobeniusEndo.frobNormRingHom_apply ModularCurve.frobeniusPushforwardGeomLevelPic0_mk ModularCurve.coe_frobeniusGeomLevelEquiv_apply ModularCurve.coe_frobeniusPushforwardGeomLevelDegZero ModularCurve.heckeFibreGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusGeomLevel_apply_coe ModularCurve.frobeniusPullbackGeomLevelPic0OfIsCurveOver_mk ModularCurve.coe_heckeFibreGeomLevelDegZero ModularCurve.coe_frobeniusPullbackGeomLevelDegZero ModularCurve.frobeniusPullbackGeomLevelPic0_mk ModularCurve.frobeniusPullbackGeomLevel_single ModularCurve.heckeFibreGeomLevelPic0_mk ModularCurve.frobeniusPushforwardGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusPushforwardGeomLevel_single ModularCurve.qExpandAlgC_apply AlgebraicCurve.Divisor.mapRestrict_single AlgebraicCurve.Divisor.pushforward_single AlgebraicCurve.Place.coe_restrictInclusion AlgebraicCurve.Place.mem_fiber AlgebraicCurve.Place.restrict_toValuationSubring AlgebraicCurve.Divisor.degree_pushforward AlgebraicCurve.Place.restrictResidueMap_residue AlgebraicCurve.Pic0.coe_pushforwardDegZeroHom AlgebraicCurve.Pic0.coe_pullbackDegZeroHom AlgebraicCurve.Divisor.degree_pushforwardAlong AlgebraicCurve.Pic0.coe_degZeroCorrespondence AlgebraicCurve.Place.mem_fiberAlong AlgebraicCurve.SemilinearAut.toRingAut_inv AlgebraicCurve.SemilinearAut.smul_def AlgebraicCurve.SemilinearAut.smul_single AlgebraicCurve.SemilinearAut.smul_toValuationSubring AlgebraicCurve.SemilinearAut.baseAut_inv AlgebraicCurve.SemilinearAut.baseAut_ofAlgAut
attribute [-simp] AlgebraicCurve.SemilinearAut.toRingAut_ofAlgAut AlgebraicCurve.SemilinearAut.torsionRep_apply AlgebraicCurve.SemilinearAut.toRingAut_one AlgebraicCurve.SemilinearAut.deg_smul AlgebraicCurve.SemilinearAut.degree_smul AlgebraicCurve.SemilinearAut.coe_degZeroSMulHom AlgebraicCurve.SemilinearAut.baseAut_mul AlgebraicCurve.SemilinearAut.coe_smulValuationSubringEquiv_apply AlgebraicCurve.SemilinearAut.baseAut_one AlgebraicCurve.SemilinearAut.ofAlgAut_smul AlgebraicCurve.SemilinearAut.coe_torsion_smul AlgebraicCurve.SemilinearAut.toRingAut_mul AlgebraicCurve.coe_frobeniusPushforwardDegZero AlgebraicCurve.IsFrobeniusEndo.coe_frobeniusPullbackDegZero ModularCurve.reduceBivariateMod_C_X ModularCurve.laurentMap_coeff ModularCurve.reduceBivariateMod_X ModularCurve.laurentMap_single ModularCurve.evalAtJInt_X ModularCurve.evalAtJMod_X ModularCurve.jExpansionAtQPowZMod_one ModularCurve.aeval_heckeGen ModularCurve.coe_mTorsionGaloisRep_apply ModularCurve.eisensteinSystem_of_dvd ModularCurve.eisensteinSystem_of_not_dvd FreyPackage.mk.sizeOf_spec FreyPackage.mk.injEq WeierstrassCurve.Affine.Point.galoisRepModuleEnd_apply ModularCurve.jValuesToDivisor_single ModularCurve.specializeModuli_single ModularCurve.specializePlace_def ModularCurve.gamma0PairMap_gen ModularCurve.moduliPointMapRingHom_mk ModularCurve.Gamma0Pair.mk.injEq ModularCurve.ModuliPoint.j_mk ModularCurve.Gamma0Pair.mk.sizeOf_spec ModularCurve.gamma0PairMap_toCurve WeierstrassCurve.Affine.variableChangeY_vcYInv WeierstrassCurve.Affine.vcXInv_variableChangeX WeierstrassCurve.Affine.Point.vcFun_zero
attribute [-simp] WeierstrassCurve.Affine.variableChangeX_vcXInv WeierstrassCurve.Affine.vcYInv_variableChangeY WeierstrassCurve.Affine.Point.vcInvFun_zero WeierstrassCurve.ratPointHom_apply WeierstrassCurve.ratPointMap_zero AlgebraicCurve.mulAdele_apply AlgebraicCurve.residuePairing_apply_coe AlgebraicCurve.mem_adeleBdd AlgebraicCurve.weilSmul_one AlgebraicCurve.diagonalHom_apply AlgebraicCurve.weilSmul_apply AlgebraicCurve.adeleSpaceMul_coe AlgebraicCurve.mulAdele_one

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry AlgebraicCurve Topology
open scoped Manifold ContDiff

namespace SecHolo16

variable {F : Type} [Field F] [Algebra ℂ F]

theorem base_closedPoint_mem_iff {X : Scheme.{0}} (p : Spec (CommRingCat.of ℂ) ⟶ X) (U : X.Opens) :
    ⊤ ≤ p ⁻¹ᵁ U ↔ p.base (IsLocalRing.closedPoint ℂ) ∈ U := by
  constructor
  · intro h
    have : IsLocalRing.closedPoint ℂ ∈ p ⁻¹ᵁ U := h (Set.mem_univ _)
    exact this
  · intro h
    rw [Scheme.preimage_eq_top_of_closedPoint_mem p h]

theorem evalAt_sub_algebraMap (v : Place ℂ F) (hv : v.IsRational) {f : F} (hf : f ∈ v.toValuationSubring) (c : ℂ) :
    v.evalAt (f - algebraMap ℂ F c) = v.evalAt f - c := by
  have hc : algebraMap ℂ F c ∈ v.toValuationSubring := v.algebraMap_mem' c
  have hfc : f - algebraMap ℂ F c ∈ v.toValuationSubring := v.toValuationSubring.toSubring.sub_mem hf hc
  apply v.algebraMap_residueField_injective
  rw [map_sub, v.algebraMap_evalAt hv hfc, v.algebraMap_evalAt hv hf]
  have : (⟨f - algebraMap ℂ F c, hfc⟩ : v.toValuationSubring) = ⟨f, hf⟩ - algebraMap ℂ v.toValuationSubring c := by
    apply Subtype.ext; rfl
  rw [this, map_sub]
  rfl

end SecHolo16

open SecHolo16 in
theorem solution
    (F : Type) [Field F] [Algebra ℂ F]
    (hfg : ∃ x : F, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F)
    [IsCurveOver ℂ F]
    [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]
    [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] [CompactSpace (Place ℂ F)]
    [T2Space (Place ℂ F)] [ConnectedSpace (Place ℂ F)]
    (hF : ∀ f : F, f ≠ 0 → ∀ v : Place ℂ F,
      MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      meromorphicOrderAt
          (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ))
    (M : CurveModel ℂ F)
    (U : M.C.Opens) (t : Γ(M.C, U)) :
    IsOpen {v : Place ℂ F | ⊤ ≤ (M.pointEquivPlace.symm v).1 ⁻¹ᵁ U} ∧
      ∃ G : Place ℂ F → ℂ,
        (∀ (v : Place ℂ F) (h : ⊤ ≤ (M.pointEquivPlace.symm v).1 ⁻¹ᵁ U),
          G v = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (((M.pointEquivPlace.symm v).1.appLE U ⊤ h) t)) ∧
        ∀ v : Place ℂ F, ⊤ ≤ (M.pointEquivPlace.symm v).1 ⁻¹ᵁ U →
          DifferentiableAt ℂ (fun z : ℂ => G ((extChartAt 𝓘(ℂ, ℂ) v).symm z)) (extChartAt 𝓘(ℂ, ℂ) v v) := by
  classical

  have hx : ∀ v, M.pointEquivPlace (M.pointEquivPlace.symm v) = v := fun v => by simp

  have hS : ∀ v, (⊤ ≤ (M.pointEquivPlace.symm v).1 ⁻¹ᵁ U ↔ (M.pointEquivPlace.symm v).1.base (IsLocalRing.closedPoint ℂ) ∈ U) :=
    fun v => base_closedPoint_mem_iff (M.pointEquivPlace.symm v).1 U

  have hopen : IsOpen {v : Place ℂ F | ⊤ ≤ (M.pointEquivPlace.symm v).1 ⁻¹ᵁ U} := by
    by_cases hU : (U : Set M.C).Nonempty
    · haveI : QuasiCompact M.toBase := inferInstance
      have hfin : ((U : Set M.C)ᶜ).Finite := AlgebraicCurve.finite_compl_of_isOpen M.toBase U hU

      have hinj : Function.Injective (fun v : Place ℂ F => (M.pointEquivPlace.symm v).1.base (IsLocalRing.closedPoint ℂ)) := by
        intro v w hvw
        have := (pointEquivClosedPoint M.toBase).injective
          (a₁ := M.pointEquivPlace.symm v) (a₂ := M.pointEquivPlace.symm w) (Subtype.ext hvw)
        have := congrArg M.pointEquivPlace this
        rwa [hx, hx] at this
      have hcf : ({v : Place ℂ F | ⊤ ≤ (M.pointEquivPlace.symm v).1 ⁻¹ᵁ U}ᶜ).Finite := by
        have : {v : Place ℂ F | ⊤ ≤ (M.pointEquivPlace.symm v).1 ⁻¹ᵁ U}ᶜ =
            (fun v : Place ℂ F => (M.pointEquivPlace.symm v).1.base (IsLocalRing.closedPoint ℂ)) ⁻¹' ((U : Set M.C)ᶜ) := by
          ext v; simp only [Set.mem_compl_iff, Set.mem_setOf_eq, Set.mem_preimage, hS v]; rfl
        rw [this]
        exact hfin.preimage (hinj.injOn)
      have : IsClosed ({v : Place ℂ F | ⊤ ≤ (M.pointEquivPlace.symm v).1 ⁻¹ᵁ U}ᶜ) := hcf.isClosed
      simpa using this
    · have : {v : Place ℂ F | ⊤ ≤ (M.pointEquivPlace.symm v).1 ⁻¹ᵁ U} = ∅ := by
        ext v
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        intro h
        exact hU ⟨_, (hS v).1 h⟩
      rw [this]; exact isOpen_empty
  refine ⟨hopen, ⟨fun v => if hv : ⊤ ≤ (M.pointEquivPlace.symm v).1 ⁻¹ᵁ U then
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (((M.pointEquivPlace.symm v).1.appLE U ⊤ hv) t) else 0, ?_, ?_⟩⟩
  · intro v hv; simp only [dif_pos hv]
  · intro v₀ hv₀
    have hx₀ : (M.pointEquivPlace.symm v₀).1.base (IsLocalRing.closedPoint ℂ) ∈ U := (hS v₀).1 hv₀
    haveI : Nonempty U := ⟨⟨_, hx₀⟩⟩

    set f : F := M.functionFieldEquiv.symm (M.C.germToFunctionField U t) with hf

    have hval : ∀ (v : Place ℂ F) (hv : ⊤ ≤ (M.pointEquivPlace.symm v).1 ⁻¹ᵁ U),
        f ∈ v.toValuationSubring ∧
        v.evalAt f = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (((M.pointEquivPlace.symm v).1.appLE U ⊤ hv) t) := by
      intro v hv
      have hxU : (M.pointEquivPlace.symm v).1.base (IsLocalRing.closedPoint ℂ) ∈ U := (hS v).1 hv
      obtain ⟨hmem, -, hev⟩ :=
        AlgebraicCurve.CurveModel.functionFieldEquiv_symm_mem_and_evalAt_pointEquivPlace_eq_stalkClosedPointTo M (M.pointEquivPlace.symm v)
          (M.C.presheaf.germ U _ hxU t)
      have hgerm : (algebraMap (M.C.presheaf.stalk ((M.pointEquivPlace.symm v).1.base (IsLocalRing.closedPoint ℂ))) M.C.functionField)
          (M.C.presheaf.germ U _ hxU t) = M.C.germToFunctionField U t := by
        letI := M.C.presheaf.algebra_section_stalk (⟨_, hxU⟩ : U)
        haveI hst := functionField_isScalarTower M.C U ⟨_, hxU⟩
        have h1 := (IsScalarTower.algebraMap_apply Γ(M.C, U)
          (M.C.presheaf.stalk (((⟨_, hxU⟩ : U) : M.C))) M.C.functionField t).symm
        exact h1
      rw [hgerm, hx] at hmem hev
      refine ⟨hmem, ?_⟩
      rw [hev]

      have key := Scheme.germ_stalkClosedPointTo (M.pointEquivPlace.symm v).1 U hxU
      have := congrArg (fun φ => φ.hom t) key
      simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at this
      rw [show (M.C.presheaf.germ U _ hxU t) = (M.C.presheaf.germ U _ hxU).hom t from rfl] at *
      rw [this]
      simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.op_hom, eqToIso.hom, CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply, Scheme.Hom.appLE]
      rfl

    have heval_const : ∀ (v : Place ℂ F) (c : ℂ), v.evalAt (algebraMap ℂ F c) = c := by
      intro v c
      have hv := AlgebraicCurve.CurveModel.isRational_pointEquivPlace M (M.pointEquivPlace.symm v)
      rw [hx] at hv
      apply v.algebraMap_residueField_injective
      rw [v.algebraMap_evalAt hv (v.algebraMap_mem' c)]
      have : (⟨algebraMap ℂ F c, v.algebraMap_mem' c⟩ : v.toValuationSubring) = algebraMap ℂ v.toValuationSubring c :=
        Subtype.ext rfl
      rw [this]; rfl
    have hrat : ∀ v : Place ℂ F, v.IsRational := fun v => by
      have hv := AlgebraicCurve.CurveModel.isRational_pointEquivPlace M (M.pointEquivPlace.symm v)
      rwa [hx] at hv
    set c₀ : ℂ := extChartAt 𝓘(ℂ, ℂ) v₀ v₀ with hc₀
    set c : ℂ := v₀.evalAt f with hc
    have hsymm0 : (extChartAt 𝓘(ℂ, ℂ) v₀).symm c₀ = v₀ := by rw [hc₀]; exact extChartAt_to_inv (I := 𝓘(ℂ, ℂ)) v₀

    have hN : (extChartAt 𝓘(ℂ, ℂ) v₀).symm ⁻¹' {v : Place ℂ F | ⊤ ≤ (M.pointEquivPlace.symm v).1 ⁻¹ᵁ U} ∈ 𝓝 c₀ := by
      apply (continuousAt_extChartAt_symm (I := 𝓘(ℂ, ℂ)) v₀).preimage_mem_nhds
      rw [hsymm0]; exact hopen.mem_nhds hv₀

    have heq : (fun z : ℂ => (if hv : ⊤ ≤ (M.pointEquivPlace.symm ((extChartAt 𝓘(ℂ, ℂ) v₀).symm z)).1 ⁻¹ᵁ U then
          (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((((M.pointEquivPlace.symm ((extChartAt 𝓘(ℂ, ℂ) v₀).symm z))).1.appLE U ⊤ hv) t)
          else 0)) =ᶠ[𝓝 c₀]
        (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v₀).symm z) (f - algebraMap ℂ F c) + c) := by
      filter_upwards [hN] with z hz
      have hz' : ⊤ ≤ (M.pointEquivPlace.symm ((extChartAt 𝓘(ℂ, ℂ) v₀).symm z)).1 ⁻¹ᵁ U := hz
      obtain ⟨hmemz, hvalz⟩ := hval _ hz'
      rw [dif_pos hz', ← hvalz, evalAt_sub_algebraMap _ (hrat _) hmemz c]
      ring
    refine (Filter.EventuallyEq.differentiableAt_iff heq).2 ?_
    by_cases hf0 : f - algebraMap ℂ F c = 0
    ·
      have : (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v₀).symm z) (f - algebraMap ℂ F c) + c) = fun _ => c := by
        funext z; rw [hf0, show (0 : F) = algebraMap ℂ F 0 from (map_zero _).symm, heval_const]; simp
      rw [this]; exact differentiableAt_const c
    ·
      obtain ⟨hmer, hord⟩ := hF (f - algebraMap ℂ F c) hf0 v₀
      obtain ⟨hmem0, hval0⟩ := hval v₀ hv₀
      have hmem0' : f - algebraMap ℂ F c ∈ v₀.toValuationSubring :=
        v₀.toValuationSubring.toSubring.sub_mem hmem0 (v₀.algebraMap_mem' c)
      have hzero : v₀.evalAt (f - algebraMap ℂ F c) = 0 := by
        rw [evalAt_sub_algebraMap _ (hrat _) hmem0 c, hc]; ring
      have hord1 : 1 ≤ v₀.ord (f - algebraMap ℂ F c) :=
        (AlgebraicCurve.Place.evalAt_eq_zero_iff_one_le_ord v₀ (hrat v₀) hf0 hmem0').1 hzero
      have hpos : 0 < meromorphicOrderAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v₀).symm z) (f - algebraMap ℂ F c)) c₀ := by
        rw [hc₀, hord]
        exact_mod_cast hord1
      have hval_c₀ : Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v₀).symm c₀) (f - algebraMap ℂ F c) = 0 := by
        rw [hsymm0]; exact hzero
      have han : AnalyticAt ℂ (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v₀).symm z) (f - algebraMap ℂ F c)) c₀ :=
        AnalyticAt.of_meromorphicOrderAt_pos hpos hval_c₀
      exact han.differentiableAt.add (differentiableAt_const c)
end S_AlgebraicCurve_CurveModel_isOpen_and_differentiableAt_appLE_pointEquivPlace_symm_of_meromorphicOrderAt_eq_ord
end FermatProofs
end
section
attribute [-instance] AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.instFundamentalIdentityOfSumRamificationInertia AlgebraicCurve.Place.instIsScalarTowerResidueFieldRestrictPushforward AlgebraicCurve.Place.instAlgebraResidueFieldRestrictPushforward AlgebraicCurve.Place.instIsLocalHomRestrictInclusion AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupDivisor AlgebraicCurve.Pic0.instModuleZModTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instDistribMulActionTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instSMulTorsion AlgebraicCurve.SemilinearAut.instMulActionSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instSMulCommClassZModTorsion AlgebraicCurve.SemilinearAut.instMulSemiringActionSubtypeProdRingAutMemSubgroup instDecEqAlgebraicClosureRat WeierstrassCurve.Affine.Point.instDistribMulActionAlgEquiv WeierstrassCurve.Affine.Point.instModuleZModTorsionBy WeierstrassCurve.Affine.Point.instSMulTorsionBy WeierstrassCurve.Affine.Point.instDistribMulActionTorsionBy WeierstrassCurve.Affine.Point.instSMulAlgEquiv WeierstrassCurve.Affine.Point.instSMulCommClassAlgEquivZModTorsionBy ModularCurve.Gamma0Pair.isElliptic
attribute [-simp] AlgebraicCurve.Place.congrEquiv_symm_apply AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply AlgebraicCurve.RationalFunctionField.deg_placeOfPoint ModularCurve.coe_nodeEquivOfPlaces_apply ModularCurve.widthOfPlaces_mk ModularCurve.smulNodePairEmb_apply ModularCurve.card_nodePairsOfPlaces ModularCurve.smulNodePair_snd ModularCurve.smulNodePair_fst ModularCurve.coe_nodeEquivOfPlaces_symm_apply ModularCurve.coe_jGeomGen ModularCurve.coe_jNGeomGen ModularCurve.coe_uniformizerMod ModularCurve.qSeriesBar_jInvariantElement ModularCurve.qInftyPlaceMod_toValuationSubring ModularCurve.qInftyPlaceBar_toValuationSubring ModularCurve.qSeriesBar_zero ModularCurve.qSeriesBar_add ModularCurve.cuspInftyFull_toValuationSubring ModularCurve.qInftyPlaceRat_toValuationSubring ModularCurve.qSeriesBar_mul ModularCurve.qSeriesBar_div ModularCurve.qSeriesBar_eq_zero_iff ModularCurve.coe_uniformizerBar ModularCurve.qSeriesBar_pow ModularCurve.cuspInfty_toValuationSubring ModularCurve.qSeriesBar_one ModularCurve.qSeriesBar_inv ModularCurve.qSeriesBar_sub ModularCurve.qSeriesBar_neg ModularCurve.qExpand_coeff_mul ModularCurve.qExpandₐ_apply ModularCurve.jExpansionLevel_one ModularCurve.qExpand_single ModularCurve.dedekindPsi_one ModularCurve.ModularPolynomialData.mk.sizeOf_spec ModularCurve.evalAtJ_X
attribute [-simp] ModularCurve.ModularPolynomialData.mk.injEq ModularCurve.constantCoeff_jNum ModularCurve.constantCoeff_eisenstein4 ModularCurve.qExpand_C ModularCurve.coeff_jQExpansion_neg_one ModularCurve.constantCoeff_jNumeratorSeriesRat ModularCurve.jExpansionAtQPowOverField_one AlgebraicCurve.IsFrobeniusEndo.frobNormRingHom_apply ModularCurve.frobeniusPushforwardGeomLevelPic0_mk ModularCurve.coe_frobeniusGeomLevelEquiv_apply ModularCurve.coe_frobeniusPushforwardGeomLevelDegZero ModularCurve.heckeFibreGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusGeomLevel_apply_coe ModularCurve.frobeniusPullbackGeomLevelPic0OfIsCurveOver_mk ModularCurve.coe_heckeFibreGeomLevelDegZero ModularCurve.coe_frobeniusPullbackGeomLevelDegZero ModularCurve.frobeniusPullbackGeomLevelPic0_mk ModularCurve.frobeniusPullbackGeomLevel_single ModularCurve.heckeFibreGeomLevelPic0_mk ModularCurve.frobeniusPushforwardGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusPushforwardGeomLevel_single ModularCurve.qExpandAlgC_apply AlgebraicCurve.Divisor.mapRestrict_single AlgebraicCurve.Divisor.pushforward_single AlgebraicCurve.Place.coe_restrictInclusion AlgebraicCurve.Place.mem_fiber AlgebraicCurve.Place.restrict_toValuationSubring AlgebraicCurve.Divisor.degree_pushforward AlgebraicCurve.Place.restrictResidueMap_residue AlgebraicCurve.Pic0.coe_pushforwardDegZeroHom AlgebraicCurve.Pic0.coe_pullbackDegZeroHom AlgebraicCurve.Divisor.degree_pushforwardAlong AlgebraicCurve.Pic0.coe_degZeroCorrespondence AlgebraicCurve.Place.mem_fiberAlong AlgebraicCurve.SemilinearAut.toRingAut_inv AlgebraicCurve.SemilinearAut.smul_def AlgebraicCurve.SemilinearAut.smul_single AlgebraicCurve.SemilinearAut.smul_toValuationSubring AlgebraicCurve.SemilinearAut.baseAut_inv AlgebraicCurve.SemilinearAut.baseAut_ofAlgAut
attribute [-simp] AlgebraicCurve.SemilinearAut.toRingAut_ofAlgAut AlgebraicCurve.SemilinearAut.torsionRep_apply AlgebraicCurve.SemilinearAut.toRingAut_one AlgebraicCurve.SemilinearAut.deg_smul AlgebraicCurve.SemilinearAut.degree_smul AlgebraicCurve.SemilinearAut.coe_degZeroSMulHom AlgebraicCurve.SemilinearAut.baseAut_mul AlgebraicCurve.SemilinearAut.coe_smulValuationSubringEquiv_apply AlgebraicCurve.SemilinearAut.baseAut_one AlgebraicCurve.SemilinearAut.ofAlgAut_smul AlgebraicCurve.SemilinearAut.coe_torsion_smul AlgebraicCurve.SemilinearAut.toRingAut_mul AlgebraicCurve.coe_frobeniusPushforwardDegZero AlgebraicCurve.IsFrobeniusEndo.coe_frobeniusPullbackDegZero ModularCurve.reduceBivariateMod_C_X ModularCurve.laurentMap_coeff ModularCurve.reduceBivariateMod_X ModularCurve.laurentMap_single ModularCurve.evalAtJInt_X ModularCurve.evalAtJMod_X ModularCurve.jExpansionAtQPowZMod_one ModularCurve.aeval_heckeGen ModularCurve.coe_mTorsionGaloisRep_apply ModularCurve.eisensteinSystem_of_dvd ModularCurve.eisensteinSystem_of_not_dvd FreyPackage.mk.sizeOf_spec FreyPackage.mk.injEq WeierstrassCurve.Affine.Point.galoisRepModuleEnd_apply ModularCurve.jValuesToDivisor_single ModularCurve.specializeModuli_single ModularCurve.specializePlace_def ModularCurve.gamma0PairMap_gen ModularCurve.moduliPointMapRingHom_mk ModularCurve.Gamma0Pair.mk.injEq ModularCurve.ModuliPoint.j_mk ModularCurve.Gamma0Pair.mk.sizeOf_spec ModularCurve.gamma0PairMap_toCurve WeierstrassCurve.Affine.variableChangeY_vcYInv WeierstrassCurve.Affine.vcXInv_variableChangeX WeierstrassCurve.Affine.Point.vcFun_zero
attribute [-simp] WeierstrassCurve.Affine.variableChangeX_vcXInv WeierstrassCurve.Affine.vcYInv_variableChangeY WeierstrassCurve.Affine.Point.vcInvFun_zero WeierstrassCurve.ratPointHom_apply WeierstrassCurve.ratPointMap_zero AlgebraicCurve.mulAdele_apply AlgebraicCurve.residuePairing_apply_coe AlgebraicCurve.mem_adeleBdd AlgebraicCurve.weilSmul_one AlgebraicCurve.diagonalHom_apply AlgebraicCurve.weilSmul_apply AlgebraicCurve.adeleSpaceMul_coe AlgebraicCurve.mulAdele_one

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry AlgebraicCurve
open scoped Manifold ContDiff Topology
theorem AlgebraicCurve.CurveModel.isOpen_and_differentiableAt_appLE_pointEquivPlace_symm_of_meromorphicOrderAt_eq_ord
    (F : Type) [Field F] [Algebra ℂ F]
    (hfg : ∃ x : F, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F)
    [IsCurveOver ℂ F]
    [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]
    [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] [CompactSpace (Place ℂ F)]
    [T2Space (Place ℂ F)] [ConnectedSpace (Place ℂ F)]
    (hF : ∀ f : F, f ≠ 0 → ∀ v : Place ℂ F,
      MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      meromorphicOrderAt
          (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ))
    (M : CurveModel ℂ F)
    (U : M.C.Opens) (t : Γ(M.C, U)) :
    IsOpen {v : Place ℂ F | ⊤ ≤ (M.pointEquivPlace.symm v).1 ⁻¹ᵁ U} ∧
      ∃ G : Place ℂ F → ℂ,
        (∀ (v : Place ℂ F) (h : ⊤ ≤ (M.pointEquivPlace.symm v).1 ⁻¹ᵁ U),
          G v = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (((M.pointEquivPlace.symm v).1.appLE U ⊤ h) t)) ∧
        ∀ v : Place ℂ F, ⊤ ≤ (M.pointEquivPlace.symm v).1 ⁻¹ᵁ U →
          DifferentiableAt ℂ (fun z : ℂ => G ((extChartAt 𝓘(ℂ, ℂ) v).symm z)) (extChartAt 𝓘(ℂ, ℂ) v v) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicCurve_CurveModel_isOpen_and_differentiableAt_appLE_pointEquivPlace_symm_of_meromorphicOrderAt_eq_ord.solution
end
section
namespace FermatProofs.S_AlgebraicCurve_CurveModel_exists_differentiableOn_lift_pointEquiv_comp_of_differentiableOn_appLE_of_isSeparated
attribute [-instance] AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.instFundamentalIdentityOfSumRamificationInertia AlgebraicCurve.Place.instIsScalarTowerResidueFieldRestrictPushforward AlgebraicCurve.Place.instAlgebraResidueFieldRestrictPushforward AlgebraicCurve.Place.instIsLocalHomRestrictInclusion ModularCurve.Gamma0Pair.isElliptic
attribute [-simp] AlgebraicCurve.Place.congrEquiv_symm_apply AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply AlgebraicCurve.RationalFunctionField.deg_placeOfPoint ModularCurve.coe_nodeEquivOfPlaces_apply ModularCurve.widthOfPlaces_mk ModularCurve.smulNodePairEmb_apply ModularCurve.card_nodePairsOfPlaces ModularCurve.smulNodePair_snd ModularCurve.smulNodePair_fst ModularCurve.coe_nodeEquivOfPlaces_symm_apply ModularCurve.coe_jGeomGen ModularCurve.coe_jNGeomGen ModularCurve.coe_uniformizerMod ModularCurve.qSeriesBar_jInvariantElement ModularCurve.qInftyPlaceMod_toValuationSubring ModularCurve.qInftyPlaceBar_toValuationSubring ModularCurve.qSeriesBar_zero ModularCurve.qSeriesBar_add ModularCurve.cuspInftyFull_toValuationSubring ModularCurve.qInftyPlaceRat_toValuationSubring ModularCurve.qSeriesBar_mul ModularCurve.qSeriesBar_div ModularCurve.qSeriesBar_eq_zero_iff ModularCurve.coe_uniformizerBar ModularCurve.qSeriesBar_pow ModularCurve.cuspInfty_toValuationSubring ModularCurve.qSeriesBar_one ModularCurve.qSeriesBar_inv ModularCurve.qSeriesBar_sub ModularCurve.qSeriesBar_neg ModularCurve.jExpansionAtQPowOverField_one AlgebraicCurve.IsFrobeniusEndo.frobNormRingHom_apply ModularCurve.frobeniusPushforwardGeomLevelPic0_mk ModularCurve.coe_frobeniusGeomLevelEquiv_apply ModularCurve.coe_frobeniusPushforwardGeomLevelDegZero ModularCurve.heckeFibreGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusGeomLevel_apply_coe
attribute [-simp] ModularCurve.frobeniusPullbackGeomLevelPic0OfIsCurveOver_mk ModularCurve.coe_heckeFibreGeomLevelDegZero ModularCurve.coe_frobeniusPullbackGeomLevelDegZero ModularCurve.frobeniusPullbackGeomLevelPic0_mk ModularCurve.frobeniusPullbackGeomLevel_single ModularCurve.heckeFibreGeomLevelPic0_mk ModularCurve.frobeniusPushforwardGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusPushforwardGeomLevel_single ModularCurve.qExpandAlgC_apply AlgebraicCurve.Divisor.mapRestrict_single AlgebraicCurve.Divisor.pushforward_single AlgebraicCurve.Place.coe_restrictInclusion AlgebraicCurve.Place.mem_fiber AlgebraicCurve.Place.restrict_toValuationSubring AlgebraicCurve.Divisor.degree_pushforward AlgebraicCurve.Place.restrictResidueMap_residue AlgebraicCurve.Pic0.coe_pushforwardDegZeroHom AlgebraicCurve.Pic0.coe_pullbackDegZeroHom AlgebraicCurve.Divisor.degree_pushforwardAlong AlgebraicCurve.Pic0.coe_degZeroCorrespondence AlgebraicCurve.Place.mem_fiberAlong AlgebraicCurve.coe_frobeniusPushforwardDegZero AlgebraicCurve.IsFrobeniusEndo.coe_frobeniusPullbackDegZero ModularCurve.reduceBivariateMod_C_X ModularCurve.laurentMap_coeff ModularCurve.reduceBivariateMod_X ModularCurve.laurentMap_single ModularCurve.evalAtJInt_X ModularCurve.evalAtJMod_X ModularCurve.jExpansionAtQPowZMod_one ModularCurve.jValuesToDivisor_single ModularCurve.specializeModuli_single ModularCurve.specializePlace_def ModularCurve.gamma0PairMap_gen ModularCurve.moduliPointMapRingHom_mk ModularCurve.Gamma0Pair.mk.injEq ModularCurve.ModuliPoint.j_mk ModularCurve.Gamma0Pair.mk.sizeOf_spec ModularCurve.gamma0PairMap_toCurve WeierstrassCurve.Affine.variableChangeY_vcYInv
attribute [-simp] WeierstrassCurve.Affine.vcXInv_variableChangeX WeierstrassCurve.Affine.Point.vcFun_zero WeierstrassCurve.Affine.variableChangeX_vcXInv WeierstrassCurve.Affine.vcYInv_variableChangeY WeierstrassCurve.Affine.Point.vcInvFun_zero WeierstrassCurve.ratPointHom_apply WeierstrassCurve.ratPointMap_zero AlgebraicCurve.mulAdele_apply AlgebraicCurve.residuePairing_apply_coe AlgebraicCurve.mem_adeleBdd AlgebraicCurve.weilSmul_one AlgebraicCurve.diagonalHom_apply AlgebraicCurve.weilSmul_apply AlgebraicCurve.adeleSpaceMul_coe AlgebraicCurve.mulAdele_one

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry NeronModelInfra AlgebraicCurve CerednikDrinfeld.QM Topology
open scoped Manifold ContDiff

theorem solution
    {G : Scheme.{0}} {f : G ⟶ Spec (CommRingCat.of ℂ)} [IsSeparated f] {g : ℕ}
    (Λ : Submodule ℤ (Fin g → ℂ))
    (e : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f ≃ ((Fin g → ℂ) ⧸ Λ.toAddSubgroup))
    (hL1 : ∃ b₀ : Module.Basis (Fin (2 * g)) ℝ (Fin g → ℂ), Λ = Submodule.span ℤ (Set.range b₀))
    (hAN : ∀ (U : G.Opens) (φ : Γ(G, U)),
      IsOpen {v : Fin g → ℂ | ⊤ ≤ (e.symm (v : (Fin g → ℂ) ⧸ Λ.toAddSubgroup)).1 ⁻¹ᵁ U} ∧
      ∃ F : (Fin g → ℂ) → ℂ,
        DifferentiableOn ℂ F {v : Fin g → ℂ | ⊤ ≤ (e.symm (v : (Fin g → ℂ) ⧸ Λ.toAddSubgroup)).1 ⁻¹ᵁ U} ∧
        ∀ (v : Fin g → ℂ) (h : ⊤ ≤ (e.symm (v : (Fin g → ℂ) ⧸ Λ.toAddSubgroup)).1 ⁻¹ᵁ U),
          F v = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((((e.symm (v : (Fin g → ℂ) ⧸ Λ.toAddSubgroup)).1.appLE U ⊤ h) φ)))
    (hCOV : ∀ v₀ : Fin g → ℂ,
      ∃ (U : G.Opens) (t : Fin g → Γ(G, U)) (ε : ℝ) (D : (Fin g → ℂ) ≃L[ℂ] (Fin g → ℂ))
        (F : (Fin g → ℂ) → (Fin g → ℂ)),
        0 < ε ∧
        (∀ v ∈ Metric.ball v₀ ε, ⊤ ≤ (e.symm (v : (Fin g → ℂ) ⧸ Λ.toAddSubgroup)).1 ⁻¹ᵁ U) ∧
        (∀ (v : Fin g → ℂ) (h : ⊤ ≤ (e.symm (v : (Fin g → ℂ) ⧸ Λ.toAddSubgroup)).1 ⁻¹ᵁ U), v ∈ Metric.ball v₀ ε →
          F v = fun i : Fin g => (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((((e.symm (v : (Fin g → ℂ) ⧸ Λ.toAddSubgroup)).1.appLE U ⊤ h) (t i)))) ∧
        HasFDerivAt F (D : (Fin g → ℂ) →L[ℂ] (Fin g → ℂ)) v₀)
    (F : Type) [Field F] [Algebra ℂ F]
    (hfg : ∃ x : F, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F)
    [IsCurveOver ℂ F]
    [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]
    [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] [CompactSpace (Place ℂ F)]
    [T2Space (Place ℂ F)] [ConnectedSpace (Place ℂ F)]
    (hF : ∀ f : F, f ≠ 0 → ∀ v : Place ℂ F,
      MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      meromorphicOrderAt
          (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ))
    (M : CurveModel ℂ F)
    (ν : M.C ⟶ G) (hν : ν ≫ f = M.toBase)
    (v₀ : Place ℂ F) (w₀ : Fin g → ℂ)
    (hw₀ : e (mapPt ν hν (M.pointEquivPlace.symm v₀)) = (w₀ : (Fin g → ℂ) ⧸ Λ.toAddSubgroup)) :
    ∃ (ε : ℝ) (vl : ℂ → (Fin g → ℂ)), 0 < ε ∧
      Metric.ball (extChartAt 𝓘(ℂ, ℂ) v₀ v₀) ε ⊆ (extChartAt 𝓘(ℂ, ℂ) v₀).target ∧
      DifferentiableOn ℂ vl (Metric.ball (extChartAt 𝓘(ℂ, ℂ) v₀ v₀) ε) ∧
      vl (extChartAt 𝓘(ℂ, ℂ) v₀ v₀) = w₀ ∧
      ∀ z ∈ Metric.ball (extChartAt 𝓘(ℂ, ℂ) v₀ v₀) ε,
        e (mapPt ν hν (M.pointEquivPlace.symm ((extChartAt 𝓘(ℂ, ℂ) v₀).symm z))) =
          (vl z : (Fin g → ℂ) ⧸ Λ.toAddSubgroup) := by
  classical
  set c₀ : ℂ := extChartAt 𝓘(ℂ, ℂ) v₀ v₀ with hc₀
  have hsymm0 : (extChartAt 𝓘(ℂ, ℂ) v₀).symm c₀ = v₀ := by rw [hc₀]; exact extChartAt_to_inv (I := 𝓘(ℂ, ℂ)) v₀

  set Pz : ℂ → SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f :=
    fun z => mapPt ν hν (M.pointEquivPlace.symm ((extChartAt 𝓘(ℂ, ℂ) v₀).symm z)) with hPz
  have hP0 : e (Pz c₀) = (w₀ : (Fin g → ℂ) ⧸ Λ.toAddSubgroup) := by rw [hPz]; simp only [hsymm0]; exact hw₀

  obtain ⟨U₁, t, ε₁, D, Φ, hε₁, hball, hΦval, hΦD⟩ := hCOV w₀

  have h2 : ∃ (ginv : (Fin g → ℂ) → (Fin g → ℂ)) (r : ℝ), 0 < r ∧ r ≤ ε₁ ∧
      (∀ x ∈ Metric.ball w₀ r, ginv (Φ x) = x) ∧ ginv (Φ w₀) = w₀ ∧
      (∀ᶠ y in 𝓝 (Φ w₀), DifferentiableAt ℂ ginv y) := by
    have hΦdiff : DifferentiableOn ℂ Φ (Metric.ball w₀ ε₁) := by
      refine differentiableOn_pi.2 fun i => ?_
      obtain ⟨-, Fi, hFidiff, hFival⟩ := hAN U₁ (t i)
      have hcongr : ∀ x ∈ Metric.ball w₀ ε₁, (fun x => Φ x i) x = Fi x := by
        intro x hx
        simp only [hΦval x (hball x hx) hx, hFival x (hball x hx)]
      exact (hFidiff.mono (fun x hx => hball x hx)).congr hcongr
    have hC1 : ContDiffOn ℂ 1 Φ (Metric.ball w₀ ε₁) :=
      Complex.contDiffOn_one_of_differentiableOn_pi Metric.isOpen_ball hΦdiff
    have hyp102 : ContDiffAt ℂ 1 Φ w₀ := hC1.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε₁))
    have h10 : (1 : WithTop ℕ∞) ≠ 0 := one_ne_zero
    have hstrict : HasStrictFDerivAt Φ (D : (Fin g → ℂ) →L[ℂ] (Fin g → ℂ)) w₀ := hyp102.hasStrictFDerivAt' hΦD h10
    refine ⟨hyp102.localInverse hΦD h10, ?_⟩
    have hg0 : hyp102.localInverse hΦD h10 (Φ w₀) = w₀ := hyp102.localInverse_apply_image hΦD h10
    have hleft : ∀ᶠ x in 𝓝 w₀, hyp102.localInverse hΦD h10 (Φ x) = x := hstrict.eventually_left_inverse
    have hginvC1 : ContDiffAt ℂ 1 (hyp102.localInverse hΦD h10) (Φ w₀) := hyp102.to_localInverse hΦD h10
    have hgdiff : ∀ᶠ y in 𝓝 (Φ w₀), DifferentiableAt ℂ (hyp102.localInverse hΦD h10) y := by
      filter_upwards [hginvC1.eventually (by simp)] with y hy
      exact hy.differentiableAt h10
    obtain ⟨r₀, hr₀, hsub⟩ := Metric.mem_nhds_iff.1 hleft
    exact ⟨min r₀ ε₁, lt_min hr₀ hε₁, min_le_right _ _,
      fun x hx => hsub (Metric.ball_subset_ball (min_le_left _ _) hx), hg0, hgdiff⟩

  have h1 : ∃ (hc : ℂ → (Fin g → ℂ)) (ρ₁ : ℝ), 0 < ρ₁ ∧
      Metric.ball c₀ ρ₁ ⊆ (extChartAt 𝓘(ℂ, ℂ) v₀).target ∧
      DifferentiableOn ℂ hc (Metric.ball c₀ ρ₁) ∧
      ∀ z ∈ Metric.ball c₀ ρ₁, ∃ hz : ⊤ ≤ (Pz z).1 ⁻¹ᵁ U₁,
        hc z = fun i : Fin g => (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (((Pz z).1.appLE U₁ ⊤ hz) (t i)) := by
    have hpre1 : ∀ z, (Pz z).1 ⁻¹ᵁ U₁ =
        (M.pointEquivPlace.symm ((extChartAt 𝓘(ℂ, ℂ) v₀).symm z)).1 ⁻¹ᵁ (ν ⁻¹ᵁ U₁) := fun z => rfl
    have hbase : e.symm (w₀ : (Fin g → ℂ) ⧸ Λ.toAddSubgroup) = Pz c₀ := by rw [← hP0, Equiv.symm_apply_apply]
    obtain ⟨hyp279, -⟩ :=
      AlgebraicCurve.CurveModel.isOpen_and_differentiableAt_appLE_pointEquivPlace_symm_of_meromorphicOrderAt_eq_ord
        F hfg hF M (ν ⁻¹ᵁ U₁) (0 : Γ(M.C, ν ⁻¹ᵁ U₁))
    have hv0S1 : ⊤ ≤ (M.pointEquivPlace.symm v₀).1 ⁻¹ᵁ (ν ⁻¹ᵁ U₁) := by
      have := hball w₀ (Metric.mem_ball_self hε₁)
      rw [hbase, hpre1, hsymm0] at this; exact this
    have hGi : ∀ i : Fin g, ∃ Gi : Place ℂ F → ℂ,
        (∀ (v : Place ℂ F) (h : ⊤ ≤ (M.pointEquivPlace.symm v).1 ⁻¹ᵁ (ν ⁻¹ᵁ U₁)),
          Gi v = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (((M.pointEquivPlace.symm v).1.appLE (ν ⁻¹ᵁ U₁) ⊤ h) (ν.app U₁ (t i)))) ∧
        ∀ v : Place ℂ F, ⊤ ≤ (M.pointEquivPlace.symm v).1 ⁻¹ᵁ (ν ⁻¹ᵁ U₁) →
          DifferentiableAt ℂ (fun z : ℂ => Gi ((extChartAt 𝓘(ℂ, ℂ) v).symm z)) (extChartAt 𝓘(ℂ, ℂ) v v) := fun i =>
      (AlgebraicCurve.CurveModel.isOpen_and_differentiableAt_appLE_pointEquivPlace_symm_of_meromorphicOrderAt_eq_ord
        F hfg hF M (ν ⁻¹ᵁ U₁) (ν.app U₁ (t i))).2
    choose Gi hGival hGidiff using hGi
    have hN : ((extChartAt 𝓘(ℂ, ℂ) v₀).symm ⁻¹'
        ({v | ⊤ ≤ (M.pointEquivPlace.symm v).1 ⁻¹ᵁ (ν ⁻¹ᵁ U₁)} ∩ (extChartAt 𝓘(ℂ, ℂ) v₀).source)) ∩
        (extChartAt 𝓘(ℂ, ℂ) v₀).target ∈ 𝓝 c₀ := by
      refine Filter.inter_mem ?_ ?_
      · apply (continuousAt_extChartAt_symm (I := 𝓘(ℂ, ℂ)) v₀).preimage_mem_nhds
        rw [hsymm0]
        exact Filter.inter_mem (hyp279.mem_nhds hv0S1) (extChartAt_source_mem_nhds (I := 𝓘(ℂ, ℂ)) v₀)
      · rw [hc₀]; exact extChartAt_target_mem_nhds (I := 𝓘(ℂ, ℂ)) v₀
    obtain ⟨ρ₁, hρ₁, hsub⟩ := Metric.mem_nhds_iff.1 hN
    refine ⟨fun z i => Gi i ((extChartAt 𝓘(ℂ, ℂ) v₀).symm z), ρ₁, hρ₁, fun z hz => (hsub hz).2, ?_, ?_⟩
    ·
      intro z₁ hz₁
      obtain ⟨⟨hv₁S, hv₁src⟩, hz₁tgt⟩ := hsub hz₁
      apply DifferentiableAt.differentiableWithinAt
      refine differentiableAt_pi.2 fun i => ?_
      set v₁ : Place ℂ F := (extChartAt 𝓘(ℂ, ℂ) v₀).symm z₁ with hv₁
      have hA1 : DifferentiableAt ℂ (fun z : ℂ => Gi i ((extChartAt 𝓘(ℂ, ℂ) v₁).symm z)) (extChartAt 𝓘(ℂ, ℂ) v₁ v₁) :=
        hGidiff i v₁ hv₁S

      have hy : z₁ ∈ ((extChartAt 𝓘(ℂ, ℂ) v₀).symm ≫ extChartAt 𝓘(ℂ, ℂ) v₁).source := by
        rw [PartialEquiv.trans_source, PartialEquiv.symm_source]
        refine ⟨hz₁tgt, ?_⟩
        show (extChartAt 𝓘(ℂ, ℂ) v₀).symm z₁ ∈ (extChartAt 𝓘(ℂ, ℂ) v₁).source
        exact mem_extChartAt_source (I := 𝓘(ℂ, ℂ)) v₁
      have hτ : ContDiffWithinAt ℂ ω (extChartAt 𝓘(ℂ, ℂ) v₁ ∘ (extChartAt 𝓘(ℂ, ℂ) v₀).symm) (Set.range 𝓘(ℂ, ℂ)) z₁ :=
        contDiffWithinAt_ext_coord_change (I := 𝓘(ℂ, ℂ)) v₁ v₀ hy
      have hτ' : DifferentiableAt ℂ (extChartAt 𝓘(ℂ, ℂ) v₁ ∘ (extChartAt 𝓘(ℂ, ℂ) v₀).symm) z₁ := by
        have h' : ContDiffAt ℂ ω (extChartAt 𝓘(ℂ, ℂ) v₁ ∘ (extChartAt 𝓘(ℂ, ℂ) v₀).symm) z₁ :=
          hτ.contDiffAt (by simp)
        exact h'.differentiableAt (by simp)
      have heq : (fun z : ℂ => Gi i ((extChartAt 𝓘(ℂ, ℂ) v₀).symm z)) =ᶠ[𝓝 z₁]
          ((fun z : ℂ => Gi i ((extChartAt 𝓘(ℂ, ℂ) v₁).symm z)) ∘ (extChartAt 𝓘(ℂ, ℂ) v₁ ∘ (extChartAt 𝓘(ℂ, ℂ) v₀).symm)) := by
        have hn : (extChartAt 𝓘(ℂ, ℂ) v₀).symm ⁻¹' (extChartAt 𝓘(ℂ, ℂ) v₁).source ∈ 𝓝 z₁ :=
          (continuousAt_extChartAt_symm'' (I := 𝓘(ℂ, ℂ)) hz₁tgt).preimage_mem_nhds
            ((isOpen_extChartAt_source (I := 𝓘(ℂ, ℂ)) v₁).mem_nhds (mem_extChartAt_source (I := 𝓘(ℂ, ℂ)) v₁))
        filter_upwards [hn] with z hz
        simp only [Function.comp_apply]
        rw [(extChartAt 𝓘(ℂ, ℂ) v₁).left_inv hz]
      refine (Filter.EventuallyEq.differentiableAt_iff heq).2 ?_
      exact DifferentiableAt.comp z₁ hA1 hτ'
    · intro z hz
      obtain ⟨⟨hzS, -⟩, -⟩ := hsub hz
      have hz' : ⊤ ≤ (Pz z).1 ⁻¹ᵁ U₁ := by rw [hpre1]; exact hzS
      refine ⟨hz', ?_⟩
      funext i
      show Gi i ((extChartAt 𝓘(ℂ, ℂ) v₀).symm z) = _
      rw [hGival i _ hzS]
      congr 1
  obtain ⟨ginv, r, hr, hrε, hleft, hg0, hgdiff⟩ := h2
  obtain ⟨hc, ρ₁, hρ₁, htarget, hhdiff, hhval⟩ := h1

  have h3 : ∃ ρ₂ : ℝ, 0 < ρ₂ ∧ ∀ z ∈ Metric.ball c₀ ρ₂, ∃ w ∈ Metric.ball w₀ r,
      e (Pz z) = (w : (Fin g → ℂ) ⧸ Λ.toAddSubgroup) := by
    obtain ⟨U₂, fs, ε₂, h₀, hε₂, hTN⟩ :=
      AlgebraicGeometry.exists_finset_forall_pointEquiv_eq_coe_mem_ball_of_differentiableOn_appLE_of_isSeparated
        Λ e hL1 hAN w₀ r hr

    have hbase : e.symm (w₀ : (Fin g → ℂ) ⧸ Λ.toAddSubgroup) = Pz c₀ := by rw [← hP0, Equiv.symm_apply_apply]

    have hpre : ∀ z, (Pz z).1 ⁻¹ᵁ U₂ = (M.pointEquivPlace.symm ((extChartAt 𝓘(ℂ, ℂ) v₀).symm z)).1 ⁻¹ᵁ (ν ⁻¹ᵁ U₂) := by
      intro z; rfl

    obtain ⟨hyp281, -⟩ :=
      AlgebraicCurve.CurveModel.isOpen_and_differentiableAt_appLE_pointEquivPlace_symm_of_meromorphicOrderAt_eq_ord
        F hfg hF M (ν ⁻¹ᵁ U₂) (0 : Γ(M.C, ν ⁻¹ᵁ U₂))
    have hv0S2 : ⊤ ≤ (M.pointEquivPlace.symm v₀).1 ⁻¹ᵁ (ν ⁻¹ᵁ U₂) := by
      have := h₀; rw [hbase, hpre, hsymm0] at this; exact this

    have hφ : ∀ φ : Γ(G, U₂), ∃ Gφ : Place ℂ F → ℂ,
        (∀ (v : Place ℂ F) (h : ⊤ ≤ (M.pointEquivPlace.symm v).1 ⁻¹ᵁ (ν ⁻¹ᵁ U₂)),
          Gφ v = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (((M.pointEquivPlace.symm v).1.appLE (ν ⁻¹ᵁ U₂) ⊤ h) (ν.app U₂ φ))) ∧
        ContinuousAt (fun z : ℂ => Gφ ((extChartAt 𝓘(ℂ, ℂ) v₀).symm z)) c₀ := by
      intro φ
      obtain ⟨-, Gφ, hIntegrand_simpleReflection_value, hGdiff⟩ :=
        AlgebraicCurve.CurveModel.isOpen_and_differentiableAt_appLE_pointEquivPlace_symm_of_meromorphicOrderAt_eq_ord
          F hfg hF M (ν ⁻¹ᵁ U₂) (ν.app U₂ φ)
      exact ⟨Gφ, hIntegrand_simpleReflection_value, by rw [hc₀]; exact (hGdiff v₀ hv0S2).continuousAt⟩
    choose Gφ hGφval hGφcont using hφ

    have hN : ((extChartAt 𝓘(ℂ, ℂ) v₀).symm ⁻¹' {v | ⊤ ≤ (M.pointEquivPlace.symm v).1 ⁻¹ᵁ (ν ⁻¹ᵁ U₂)}) ∩
        (⋂ φ ∈ fs, {z : ℂ | ‖Gφ φ ((extChartAt 𝓘(ℂ, ℂ) v₀).symm z) - Gφ φ v₀‖ < ε₂}) ∈ 𝓝 c₀ := by
      refine Filter.inter_mem ?_ ?_
      · apply (continuousAt_extChartAt_symm (I := 𝓘(ℂ, ℂ)) v₀).preimage_mem_nhds
        rw [hsymm0]; exact hyp281.mem_nhds hv0S2
      · refine (Filter.biInter_finset_mem fs).2 fun φ _ => ?_
        have hct := hGφcont φ
        have : (fun z : ℂ => Gφ φ ((extChartAt 𝓘(ℂ, ℂ) v₀).symm z)) ⁻¹' Metric.ball (Gφ φ v₀) ε₂ ∈ 𝓝 c₀ := by
          apply hct.preimage_mem_nhds
          apply Metric.isOpen_ball.mem_nhds
          simp only [Metric.mem_ball, hsymm0, dist_self]; exact hε₂
        refine Filter.mem_of_superset this ?_
        intro z hz; simpa [Metric.mem_ball, dist_eq_norm] using hz
    obtain ⟨ρ₂, hρ₂, hsub⟩ := Metric.mem_nhds_iff.1 hN
    refine ⟨ρ₂, hρ₂, fun z hz => ?_⟩
    obtain ⟨hzS, hzV⟩ := hsub hz
    have hzS' : ⊤ ≤ (M.pointEquivPlace.symm ((extChartAt 𝓘(ℂ, ℂ) v₀).symm z)).1 ⁻¹ᵁ (ν ⁻¹ᵁ U₂) := hzS
    have hzP : ⊤ ≤ (Pz z).1 ⁻¹ᵁ U₂ := by rw [hpre]; exact hzS'
    refine hTN (Pz z) hzP ?_
    intro φ hφfs
    have hzφ : ‖Gφ φ ((extChartAt 𝓘(ℂ, ℂ) v₀).symm z) - Gφ φ v₀‖ < ε₂ := by
      have := Set.mem_iInter₂.1 hzV φ hφfs; exact this

    have hval1 : (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (((Pz z).1.appLE U₂ ⊤ hzP) φ) =
        Gφ φ ((extChartAt 𝓘(ℂ, ℂ) v₀).symm z) := by
      rw [hGφval φ _ hzS']
      congr 1
    have hval0 : (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((((e.symm (w₀ : (Fin g → ℂ) ⧸ Λ.toAddSubgroup))).1.appLE U₂ ⊤ h₀) φ) =
        Gφ φ v₀ := by
      have key : ∀ (Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f) (hQ : ⊤ ≤ Q.1 ⁻¹ᵁ U₂),
          Q = Pz c₀ → (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((Q.1.appLE U₂ ⊤ hQ) φ) = Gφ φ v₀ := by
        rintro Q hQ rfl
        have hc0S : ⊤ ≤ (M.pointEquivPlace.symm ((extChartAt 𝓘(ℂ, ℂ) v₀).symm c₀)).1 ⁻¹ᵁ (ν ⁻¹ᵁ U₂) := by
          rw [hsymm0]; exact hv0S2
        rw [show Gφ φ v₀ = Gφ φ ((extChartAt 𝓘(ℂ, ℂ) v₀).symm c₀) by rw [hsymm0], hGφval φ _ hc0S]
        congr 1
      exact key _ _ hbase
    rw [hval1, hval0]; exact hzφ
  obtain ⟨ρ₂, hρ₂, hnear⟩ := h3

  have hh0 : hc c₀ = Φ w₀ := by
    obtain ⟨hz, hcz⟩ := hhval c₀ (Metric.mem_ball_self hρ₁)
    rw [hcz, hΦval w₀ (hball w₀ (Metric.mem_ball_self hε₁)) (Metric.mem_ball_self hε₁)]
    have key : ∀ (Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f) (hQ : ⊤ ≤ Q.1 ⁻¹ᵁ U₁),
        Q = Pz c₀ → (fun i : Fin g => (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((Q.1.appLE U₁ ⊤ hQ) (t i))) =
          fun i : Fin g => (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (((Pz c₀).1.appLE U₁ ⊤ hz) (t i)) := by
      rintro Q hQ rfl; rfl
    exact (key _ _ (by rw [← e.symm_apply_apply (Pz c₀), hP0])).symm

  have hhcont : ContinuousAt hc c₀ := (hhdiff.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ₁))).continuousAt
  have hρ₃ : ∃ ρ₃ : ℝ, 0 < ρ₃ ∧ ∀ z ∈ Metric.ball c₀ ρ₃, DifferentiableAt ℂ ginv (hc z) := by
    have : hc ⁻¹' {y | DifferentiableAt ℂ ginv y} ∈ 𝓝 c₀ := hhcont.preimage_mem_nhds (by rw [hh0]; exact hgdiff)
    obtain ⟨ρ₃, hρ₃, hsub⟩ := Metric.mem_nhds_iff.1 this
    exact ⟨ρ₃, hρ₃, fun z hz => hsub hz⟩
  obtain ⟨ρ₃, hρ₃, hgd⟩ := hρ₃
  set ε : ℝ := min ρ₁ (min ρ₂ ρ₃) with hεdef
  have hε : 0 < ε := lt_min hρ₁ (lt_min hρ₂ hρ₃)
  have hε1 : Metric.ball c₀ ε ⊆ Metric.ball c₀ ρ₁ := Metric.ball_subset_ball (min_le_left _ _)
  have hε2 : Metric.ball c₀ ε ⊆ Metric.ball c₀ ρ₂ := Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))
  have hε3 : Metric.ball c₀ ε ⊆ Metric.ball c₀ ρ₃ := Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨ε, fun z => ginv (hc z), hε, hε1.trans htarget, ?_, ?_, ?_⟩
  ·
    intro z hz
    have h1' : DifferentiableAt ℂ hc z := hhdiff.differentiableAt (Metric.isOpen_ball.mem_nhds (hε1 hz))
    exact ((hgd z (hε3 hz)).comp z h1').differentiableWithinAt
  ·
    show ginv (hc c₀) = w₀
    rw [hh0, hg0]
  ·
    intro z hz
    obtain ⟨w, hw, hew⟩ := hnear z (hε2 hz)
    obtain ⟨hzU, hcz⟩ := hhval z (hε1 hz)
    have hwε : w ∈ Metric.ball w₀ ε₁ := Metric.ball_subset_ball hrε hw
    have hΦw : Φ w = hc z := by
      rw [hcz, hΦval w (hball w hwε) hwε]
      have key : ∀ (Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f) (hQ : ⊤ ≤ Q.1 ⁻¹ᵁ U₁),
          Q = Pz z → (fun i : Fin g => (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((Q.1.appLE U₁ ⊤ hQ) (t i))) =
            fun i : Fin g => (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (((Pz z).1.appLE U₁ ⊤ hzU) (t i)) := by
        rintro Q hQ rfl; rfl
      exact key _ _ (by rw [← e.symm_apply_apply (Pz z), hew])
    show e (Pz z) = ((ginv (hc z)) : (Fin g → ℂ) ⧸ Λ.toAddSubgroup)
    rw [← hΦw, hleft w hw, hew]
end S_AlgebraicCurve_CurveModel_exists_differentiableOn_lift_pointEquiv_comp_of_differentiableOn_appLE_of_isSeparated
end FermatProofs
end
section
attribute [-instance] AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.instFundamentalIdentityOfSumRamificationInertia AlgebraicCurve.Place.instIsScalarTowerResidueFieldRestrictPushforward AlgebraicCurve.Place.instAlgebraResidueFieldRestrictPushforward AlgebraicCurve.Place.instIsLocalHomRestrictInclusion ModularCurve.Gamma0Pair.isElliptic
attribute [-simp] AlgebraicCurve.Place.congrEquiv_symm_apply AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply AlgebraicCurve.RationalFunctionField.deg_placeOfPoint ModularCurve.coe_nodeEquivOfPlaces_apply ModularCurve.widthOfPlaces_mk ModularCurve.smulNodePairEmb_apply ModularCurve.card_nodePairsOfPlaces ModularCurve.smulNodePair_snd ModularCurve.smulNodePair_fst ModularCurve.coe_nodeEquivOfPlaces_symm_apply ModularCurve.coe_jGeomGen ModularCurve.coe_jNGeomGen ModularCurve.coe_uniformizerMod ModularCurve.qSeriesBar_jInvariantElement ModularCurve.qInftyPlaceMod_toValuationSubring ModularCurve.qInftyPlaceBar_toValuationSubring ModularCurve.qSeriesBar_zero ModularCurve.qSeriesBar_add ModularCurve.cuspInftyFull_toValuationSubring ModularCurve.qInftyPlaceRat_toValuationSubring ModularCurve.qSeriesBar_mul ModularCurve.qSeriesBar_div ModularCurve.qSeriesBar_eq_zero_iff ModularCurve.coe_uniformizerBar ModularCurve.qSeriesBar_pow ModularCurve.cuspInfty_toValuationSubring ModularCurve.qSeriesBar_one ModularCurve.qSeriesBar_inv ModularCurve.qSeriesBar_sub ModularCurve.qSeriesBar_neg ModularCurve.jExpansionAtQPowOverField_one AlgebraicCurve.IsFrobeniusEndo.frobNormRingHom_apply ModularCurve.frobeniusPushforwardGeomLevelPic0_mk ModularCurve.coe_frobeniusGeomLevelEquiv_apply ModularCurve.coe_frobeniusPushforwardGeomLevelDegZero ModularCurve.heckeFibreGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusGeomLevel_apply_coe
attribute [-simp] ModularCurve.frobeniusPullbackGeomLevelPic0OfIsCurveOver_mk ModularCurve.coe_heckeFibreGeomLevelDegZero ModularCurve.coe_frobeniusPullbackGeomLevelDegZero ModularCurve.frobeniusPullbackGeomLevelPic0_mk ModularCurve.frobeniusPullbackGeomLevel_single ModularCurve.heckeFibreGeomLevelPic0_mk ModularCurve.frobeniusPushforwardGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusPushforwardGeomLevel_single ModularCurve.qExpandAlgC_apply AlgebraicCurve.Divisor.mapRestrict_single AlgebraicCurve.Divisor.pushforward_single AlgebraicCurve.Place.coe_restrictInclusion AlgebraicCurve.Place.mem_fiber AlgebraicCurve.Place.restrict_toValuationSubring AlgebraicCurve.Divisor.degree_pushforward AlgebraicCurve.Place.restrictResidueMap_residue AlgebraicCurve.Pic0.coe_pushforwardDegZeroHom AlgebraicCurve.Pic0.coe_pullbackDegZeroHom AlgebraicCurve.Divisor.degree_pushforwardAlong AlgebraicCurve.Pic0.coe_degZeroCorrespondence AlgebraicCurve.Place.mem_fiberAlong AlgebraicCurve.coe_frobeniusPushforwardDegZero AlgebraicCurve.IsFrobeniusEndo.coe_frobeniusPullbackDegZero ModularCurve.reduceBivariateMod_C_X ModularCurve.laurentMap_coeff ModularCurve.reduceBivariateMod_X ModularCurve.laurentMap_single ModularCurve.evalAtJInt_X ModularCurve.evalAtJMod_X ModularCurve.jExpansionAtQPowZMod_one ModularCurve.jValuesToDivisor_single ModularCurve.specializeModuli_single ModularCurve.specializePlace_def ModularCurve.gamma0PairMap_gen ModularCurve.moduliPointMapRingHom_mk ModularCurve.Gamma0Pair.mk.injEq ModularCurve.ModuliPoint.j_mk ModularCurve.Gamma0Pair.mk.sizeOf_spec ModularCurve.gamma0PairMap_toCurve WeierstrassCurve.Affine.variableChangeY_vcYInv
attribute [-simp] WeierstrassCurve.Affine.vcXInv_variableChangeX WeierstrassCurve.Affine.Point.vcFun_zero WeierstrassCurve.Affine.variableChangeX_vcXInv WeierstrassCurve.Affine.vcYInv_variableChangeY WeierstrassCurve.Affine.Point.vcInvFun_zero WeierstrassCurve.ratPointHom_apply WeierstrassCurve.ratPointMap_zero AlgebraicCurve.mulAdele_apply AlgebraicCurve.residuePairing_apply_coe AlgebraicCurve.mem_adeleBdd AlgebraicCurve.weilSmul_one AlgebraicCurve.diagonalHom_apply AlgebraicCurve.weilSmul_apply AlgebraicCurve.adeleSpaceMul_coe AlgebraicCurve.mulAdele_one

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry NeronModelInfra AlgebraicCurve CerednikDrinfeld.QM
open scoped Manifold ContDiff Topology
theorem AlgebraicCurve.CurveModel.exists_differentiableOn_lift_pointEquiv_comp_of_differentiableOn_appLE_of_isSeparated
    {G : Scheme.{0}} {f : G ⟶ Spec (CommRingCat.of ℂ)} [IsSeparated f] {g : ℕ}
    (Λ : Submodule ℤ (Fin g → ℂ))
    (e : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f ≃ ((Fin g → ℂ) ⧸ Λ.toAddSubgroup))
    (hL1 : ∃ b₀ : Module.Basis (Fin (2 * g)) ℝ (Fin g → ℂ), Λ = Submodule.span ℤ (Set.range b₀))
    (hAN : ∀ (U : G.Opens) (φ : Γ(G, U)),
      IsOpen {v : Fin g → ℂ | ⊤ ≤ (e.symm (v : (Fin g → ℂ) ⧸ Λ.toAddSubgroup)).1 ⁻¹ᵁ U} ∧
      ∃ F : (Fin g → ℂ) → ℂ,
        DifferentiableOn ℂ F {v : Fin g → ℂ | ⊤ ≤ (e.symm (v : (Fin g → ℂ) ⧸ Λ.toAddSubgroup)).1 ⁻¹ᵁ U} ∧
        ∀ (v : Fin g → ℂ) (h : ⊤ ≤ (e.symm (v : (Fin g → ℂ) ⧸ Λ.toAddSubgroup)).1 ⁻¹ᵁ U),
          F v = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((((e.symm (v : (Fin g → ℂ) ⧸ Λ.toAddSubgroup)).1.appLE U ⊤ h) φ)))
    (hCOV : ∀ v₀ : Fin g → ℂ,
      ∃ (U : G.Opens) (t : Fin g → Γ(G, U)) (ε : ℝ) (D : (Fin g → ℂ) ≃L[ℂ] (Fin g → ℂ))
        (F : (Fin g → ℂ) → (Fin g → ℂ)),
        0 < ε ∧
        (∀ v ∈ Metric.ball v₀ ε, ⊤ ≤ (e.symm (v : (Fin g → ℂ) ⧸ Λ.toAddSubgroup)).1 ⁻¹ᵁ U) ∧
        (∀ (v : Fin g → ℂ) (h : ⊤ ≤ (e.symm (v : (Fin g → ℂ) ⧸ Λ.toAddSubgroup)).1 ⁻¹ᵁ U), v ∈ Metric.ball v₀ ε →
          F v = fun i : Fin g => (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((((e.symm (v : (Fin g → ℂ) ⧸ Λ.toAddSubgroup)).1.appLE U ⊤ h) (t i)))) ∧
        HasFDerivAt F (D : (Fin g → ℂ) →L[ℂ] (Fin g → ℂ)) v₀)
    (F : Type) [Field F] [Algebra ℂ F]
    (hfg : ∃ x : F, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F)
    [IsCurveOver ℂ F]
    [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]
    [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] [CompactSpace (Place ℂ F)]
    [T2Space (Place ℂ F)] [ConnectedSpace (Place ℂ F)]
    (hF : ∀ f : F, f ≠ 0 → ∀ v : Place ℂ F,
      MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      meromorphicOrderAt
          (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ))
    (M : CurveModel ℂ F)
    (ν : M.C ⟶ G) (hν : ν ≫ f = M.toBase)
    (v₀ : Place ℂ F) (w₀ : Fin g → ℂ)
    (hw₀ : e (mapPt ν hν (M.pointEquivPlace.symm v₀)) = (w₀ : (Fin g → ℂ) ⧸ Λ.toAddSubgroup)) :
    ∃ (ε : ℝ) (vl : ℂ → (Fin g → ℂ)), 0 < ε ∧
      Metric.ball (extChartAt 𝓘(ℂ, ℂ) v₀ v₀) ε ⊆ (extChartAt 𝓘(ℂ, ℂ) v₀).target ∧
      DifferentiableOn ℂ vl (Metric.ball (extChartAt 𝓘(ℂ, ℂ) v₀ v₀) ε) ∧
      vl (extChartAt 𝓘(ℂ, ℂ) v₀ v₀) = w₀ ∧
      ∀ z ∈ Metric.ball (extChartAt 𝓘(ℂ, ℂ) v₀ v₀) ε,
        e (mapPt ν hν (M.pointEquivPlace.symm ((extChartAt 𝓘(ℂ, ℂ) v₀).symm z))) =
          (vl z : (Fin g → ℂ) ⧸ Λ.toAddSubgroup) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicCurve_CurveModel_exists_differentiableOn_lift_pointEquiv_comp_of_differentiableOn_appLE_of_isSeparated.solution
end
