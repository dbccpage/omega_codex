import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.Dimension.QuotientTranscendenceDegree
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.DimensionTheory.HeightUnderIntegralExtension
section
namespace FermatProofs.S_AlgHom_injective_of_finite_of_isFractionRing

set_option autoImplicit false

universe u

theorem solution {k A B K : Type u} [Field k]
    [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A]
    [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B]
    [Field K] [Algebra k K] [Algebra A K] [IsFractionRing A K] [IsScalarTower k A K]
    [Algebra B K] [IsFractionRing B K] [IsScalarTower k B K]
    (φ : A →ₐ[k] B) (hφ : φ.toRingHom.Finite) : Function.Injective φ := by

  haveI : FaithfulSMul k A := (faithfulSMul_iff_algebraMap_injective k A).mpr (algebraMap k A).injective
  haveI : FaithfulSMul k B := (faithfulSMul_iff_algebraMap_injective k B).mpr (algebraMap k B).injective
  haveI : FaithfulSMul A K := (faithfulSMul_iff_algebraMap_injective A K).mpr (IsFractionRing.injective A K)
  haveI : FaithfulSMul B K := (faithfulSMul_iff_algebraMap_injective B K).mpr (IsFractionRing.injective B K)
  have algAK : Algebra.IsAlgebraic A K := IsLocalization.isAlgebraic K (nonZeroDivisors A)
  have algBK : Algebra.IsAlgebraic B K := IsLocalization.isAlgebraic K (nonZeroDivisors B)
  have h1 := trdeg_add_eq k A (A := K)
  have h2 := trdeg_add_eq k B (A := K)
  rw [trdeg_eq_zero_iff.mpr algAK, add_zero] at h1
  rw [trdeg_eq_zero_iff.mpr algBK, add_zero] at h2
  have hAB : Algebra.trdeg k A = Algebra.trdeg k B := h1.trans h2.symm

  by_contra hnot
  set I : Ideal A := RingHom.ker φ.toRingHom with hIdef
  have hI : I ≠ ⊥ := by
    intro hbot
    apply hnot
    intro x y hxy
    have : x - y ∈ I := by rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, hxy, sub_self]
    rw [hbot, Ideal.mem_bot, sub_eq_zero] at this
    exact this
  have hI' : I ≠ ⊤ := RingHom.ker_ne_top φ.toRingHom
  haveI : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI'

  letI algAB : Algebra A B := φ.toRingHom.toAlgebra
  haveI : Module.Finite A B := hφ
  letI : Algebra (A ⧸ I) B := (RingHom.kerLift φ.toRingHom).toAlgebra
  haveI : IsScalarTower A (A ⧸ I) B :=
    IsScalarTower.of_algebraMap_eq (fun a => (RingHom.kerLift_mk φ.toRingHom a).symm)
  haveI : IsScalarTower k (A ⧸ I) B := IsScalarTower.of_algebraMap_eq (fun x => by
    change algebraMap k B x = RingHom.kerLift φ.toRingHom (Ideal.Quotient.mk I (algebraMap k A x))
    rw [RingHom.kerLift_mk]
    exact (φ.commutes x).symm)
  haveI : FaithfulSMul (A ⧸ I) B :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (RingHom.kerLift_injective φ.toRingHom)
  haveI : FaithfulSMul k (A ⧸ I) :=
    (faithfulSMul_iff_algebraMap_injective k _).mpr (algebraMap k (A ⧸ I)).injective
  haveI : Module.Finite (A ⧸ I) B := Module.Finite.of_restrictScalars_finite A (A ⧸ I) B
  have algB : Algebra.IsAlgebraic (A ⧸ I) B := Algebra.IsIntegral.isAlgebraic
  have h3 := trdeg_add_eq k (A ⧸ I) (A := B)
  rw [trdeg_eq_zero_iff.mpr algB, add_zero] at h3
  have hlt : Algebra.trdeg k (A ⧸ I) < Algebra.trdeg k A := Algebra.trdeg_quotient_lt (K := k) I hI hI'
  rw [h3, ← hAB] at hlt
  exact lt_irrefl _ hlt
end S_AlgHom_injective_of_finite_of_isFractionRing
end FermatProofs
end
section

universe u
theorem AlgHom.injective_of_finite_of_isFractionRing {k A B K : Type u} [Field k]
    [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A]
    [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B]
    [Field K] [Algebra k K] [Algebra A K] [IsFractionRing A K] [IsScalarTower k A K]
    [Algebra B K] [IsFractionRing B K] [IsScalarTower k B K]
    (φ : A →ₐ[k] B) (hφ : φ.toRingHom.Finite) : Function.Injective φ := by p2m_exact_reverting @_root_.FermatProofs.S_AlgHom_injective_of_finite_of_isFractionRing.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_ringKrullDim_stalk_eq_of_isFinite_endomorphism

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry

namespace FiniteEndomorphismStalkDim

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of k)}

noncomputable def secAlg (f : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) : k →+* Γ(X, U) :=
  (f.appLE ⊤ U le_top).hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom

theorem app_comp_secAlg (h : X ⟶ X) (hov : h ≫ f = f) (U : X.Opens) :
    (h.app U).hom.comp (secAlg f U) = secAlg f (h ⁻¹ᵁ U) := by
  unfold secAlg
  rw [← RingHom.comp_assoc]
  congr 1
  have : f.appLE ⊤ U le_top ≫ h.app U = f.appLE ⊤ (h ⁻¹ᵁ U) le_top := by
    rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
    conv_rhs => rw [← hov]
  exact congrArg (fun g => g.hom) this

theorem germ_comp_secAlg (U : X.Opens) (x : X) (hx : x ∈ U) :
    (X.presheaf.germ U x hx).hom.comp (secAlg f U) =
      ((Spec (CommRingCat.of k)).presheaf.germ ⊤ (f.base x) trivial ≫ f.stalkMap x).hom.comp
        (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom := by
  unfold secAlg
  rw [← RingHom.comp_assoc]
  congr 1
  have := Scheme.Hom.germ_stalkMap f ⊤ x trivial

  have h2 : f.appLE ⊤ U le_top ≫ X.presheaf.germ U x hx =
      (Spec (CommRingCat.of k)).presheaf.germ ⊤ (f.base x) trivial ≫ f.stalkMap x := by
    rw [Scheme.Hom.appLE, Category.assoc, X.presheaf.germ_res, ← this]
  exact congrArg (fun g => g.hom) h2

theorem main [LocallyOfFiniteType f] [IsIntegral X]
    (h : X ⟶ X) (hov : h ≫ f = f) [IsFinite h] (x : X) :
    ringKrullDim (X.presheaf.stalk x) = ringKrullDim (X.presheaf.stalk (h.base x)) := by

  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (X := X) (x := h.base x) (U := ⊤) trivial
  have hV : IsAffineOpen (h ⁻¹ᵁ U) := hU.preimage h
  have hxV : x ∈ h ⁻¹ᵁ U := hxU
  haveI : Nonempty U := ⟨⟨h.base x, hxU⟩⟩
  haveI : Nonempty (h ⁻¹ᵁ U) := ⟨⟨x, hxV⟩⟩

  let A : Type u := Γ(X, U)
  let B : Type u := Γ(X, h ⁻¹ᵁ U)
  letI : Algebra k A := (secAlg f U).toAlgebra
  letI : Algebra k B := (secAlg f (h ⁻¹ᵁ U)).toAlgebra
  letI : Algebra A B := (h.app U).hom.toAlgebra
  haveI : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq' (app_comp_secAlg h hov U).symm

  have hftA : (secAlg f U).FiniteType :=
    (f.finiteType_appLE (U := ⊤) (isAffineOpen_top _) hU le_top).comp
      (RingHom.FiniteType.of_surjective _ (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv.symm.surjective)
  have hftB : (secAlg f (h ⁻¹ᵁ U)).FiniteType :=
    (f.finiteType_appLE (U := ⊤) (isAffineOpen_top _) hV le_top).comp
      (RingHom.FiniteType.of_surjective _ (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv.symm.surjective)
  haveI : Algebra.FiniteType k A := hftA
  haveI : Algebra.FiniteType k B := hftB

  haveI : Module.Finite A B := IsFinite.finite_app h U hU
  haveI : Algebra.IsIntegral A B := Algebra.IsIntegral.of_finite A B

  let K : Type u := X.functionField
  haveI : IsFractionRing A K := functionField_isFractionRing_of_isAffineOpen X U hU
  haveI : IsFractionRing B K := functionField_isFractionRing_of_isAffineOpen X (h ⁻¹ᵁ U) hV
  letI : Algebra k K := ((algebraMap A K).comp (secAlg f U)).toAlgebra
  haveI : IsScalarTower k A K := IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsScalarTower k B K := by
    apply IsScalarTower.of_algebraMap_eq'
    show (algebraMap A K).comp (secAlg f U) = (algebraMap B K).comp (secAlg f (h ⁻¹ᵁ U))

    show (X.presheaf.germ U (genericPoint X) _).hom.comp (secAlg f U) =
      (X.presheaf.germ (h ⁻¹ᵁ U) (genericPoint X) _).hom.comp (secAlg f (h ⁻¹ᵁ U))
    rw [germ_comp_secAlg, germ_comp_secAlg]
  have hcommutes : ∀ r : k, (h.app U).hom (algebraMap k A r) = algebraMap k B r := fun r => by
    show ((h.app U).hom.comp (secAlg f U)) r = secAlg f (h ⁻¹ᵁ U) r
    rw [app_comp_secAlg h hov U]
  have hinj : Function.Injective (algebraMap A B) := by
    let φ : A →ₐ[k] B := { (h.app U).hom with commutes' := hcommutes }
    exact AlgHom.injective_of_finite_of_isFractionRing (K := K) φ (IsFinite.finite_app h U hU)
  haveI : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).mpr hinj

  let q : Ideal B := (hV.primeIdealOf ⟨x, hxV⟩).asIdeal
  let p : Ideal A := (hU.primeIdealOf ⟨h.base x, hxU⟩).asIdeal
  have hpq : q.under A = p := by
    have hc := IsAffineOpen.comap_primeIdealOf_appLE (f := h) U hU (h ⁻¹ᵁ U) hV le_rfl hxV
    rw [← Scheme.Hom.app_eq_appLE] at hc
    exact congrArg PrimeSpectrum.asIdeal hc
  let xV : (h ⁻¹ᵁ U) := ⟨x, hxV⟩
  let yU : U := ⟨h.base x, hxU⟩
  letI : Algebra B (X.presheaf.stalk (xV : X)) := TopCat.Presheaf.algebra_section_stalk X.presheaf xV
  letI : Algebra A (X.presheaf.stalk (yU : X)) := TopCat.Presheaf.algebra_section_stalk X.presheaf yU
  haveI : IsLocalization.AtPrime (X.presheaf.stalk (xV : X)) q := hV.isLocalization_stalk xV
  haveI : IsLocalization.AtPrime (X.presheaf.stalk (yU : X)) p := hU.isLocalization_stalk yU
  show ringKrullDim (X.presheaf.stalk (xV : X)) = ringKrullDim (X.presheaf.stalk (yU : X))
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height q (X.presheaf.stalk (xV : X)),
    IsLocalization.AtPrime.ringKrullDim_eq_height p (X.presheaf.stalk (yU : X)),
    Ideal.height_eq_height_under_of_finiteType_of_isIntegral k A B q, hpq]

end FiniteEndomorphismStalkDim

theorem solution
    {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of k)}
    [LocallyOfFiniteType f] [IsIntegral X]
    (h : X ⟶ X) (hov : h ≫ f = f) [IsFinite h] (x : X) :
    ringKrullDim (X.presheaf.stalk x) = ringKrullDim (X.presheaf.stalk (h.base x)) :=
  FiniteEndomorphismStalkDim.main h hov x
end S_AlgebraicGeometry_ringKrullDim_stalk_eq_of_isFinite_endomorphism
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry

theorem AlgebraicGeometry.ringKrullDim_stalk_eq_of_isFinite_endomorphism
    {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of k)}
    [LocallyOfFiniteType f] [IsIntegral X]
    (h : X ⟶ X) (hov : h ≫ f = f) [IsFinite h] (x : X) :
    ringKrullDim (X.presheaf.stalk x) = ringKrullDim (X.presheaf.stalk (h.base x)) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_ringKrullDim_stalk_eq_of_isFinite_endomorphism.solution
end
