import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.Etale.OfUnramifiedStandardSmooth
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.CommutativeRings.PolynomialRingStandardSmooth
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.Etale.NormalLocalization
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.IntegralReduced.ReducedOfSmooth
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Homomorphisms.JacobianFiniteOfFiniteKernel
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.QuasiFinite.FiniteFlatSurjective
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.EndomorphismDegree.JacobianMultiplicativeOfFiniteFlat
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativePicardZero
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.RelativeGroupLaw
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativeGroupLawKernel
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.NeronModels.EndomorphismExtension
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.EndomorphismDegree
section
namespace FermatProofs.S_Algebra_IsStandardSmoothOfRelativeDimension_exists_etale_aeval

set_option autoImplicit false

open MvPolynomial

namespace FrobRankC3

attribute [local instance] Fintype.ofFinite

theorem main {R : Type*} {S : Type*} [CommRing R] [CommRing S] [Algebra R S] (n : ℕ)
    [Algebra.IsStandardSmoothOfRelativeDimension n R S] :
    ∃ x : Fin n → S, (MvPolynomial.aeval x : MvPolynomial (Fin n) R →ₐ[R] S).toRingHom.Etale := by
  classical

  have hA : Algebra.IsStandardSmoothOfRelativeDimension n R (MvPolynomial (Fin n) R) := by
    have := MvPolynomial.isStandardSmoothOfRelativeDimension_natCard R (Fin n)
    rwa [Nat.card_eq_fintype_card, Fintype.card_fin] at this
  rcases subsingleton_or_nontrivial S with hS | hS
  · refine ⟨fun _ => 0, ?_⟩
    letI : Algebra (MvPolynomial (Fin n) R) S :=
      (MvPolynomial.aeval (fun _ => (0 : S)) : MvPolynomial (Fin n) R →ₐ[R] S).toRingHom.toAlgebra
    change Algebra.Etale (MvPolynomial (Fin n) R) S
    infer_instance

  obtain ⟨ι, σ, _, _, P, hP⟩ := ‹Algebra.IsStandardSmoothOfRelativeDimension n R S›
  let τ : Set ι := (Set.range P.map)ᶜ
  have hτ : Fintype.card τ = n := by
    rw [← hP]
    simp only [τ, Fintype.card_compl_set, Algebra.Presentation.dimension, Nat.card_eq_fintype_card,
      Set.card_range_of_injective P.map_inj]
  let e : Fin n ≃ τ := (Fintype.equivFinOfCardEq hτ).symm
  let x : Fin n → S := fun j => P.val (e j : ι)
  refine ⟨x, ?_⟩
  set A := MvPolynomial (Fin n) R with hAdef
  letI : Algebra A S := (MvPolynomial.aeval x : A →ₐ[R] S).toRingHom.toAlgebra
  have halg : ∀ a : A, algebraMap A S a = MvPolynomial.aeval x a := fun _ => rfl
  haveI : IsScalarTower R A S := IsScalarTower.of_algebraMap_eq fun r => by
    rw [halg, MvPolynomial.algebraMap_eq, MvPolynomial.aeval_C]
  change Algebra.Etale A S

  have hrange : LinearMap.range (KaehlerDifferential.mapBaseChange R A S) = ⊤ := by
    rw [eq_top_iff, ← P.basisKaehler.span_eq, Submodule.span_le]
    rintro _ ⟨t, rfl⟩
    refine ⟨(1 : S) ⊗ₜ KaehlerDifferential.D R A (X (e.symm t)), ?_⟩
    rw [KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D, halg,
      MvPolynomial.aeval_X, P.basisKaehler_apply]
    simp [x]
  haveI : Algebra.FormallyUnramified A S := by
    refine ⟨⟨fun ω₁ ω₂ => ?_⟩⟩
    have hzero : ∀ ω : Ω[S⁄A], ω = 0 := by
      intro ω
      obtain ⟨η, rfl⟩ := KaehlerDifferential.map_surjective R A S ω
      have hη : η ∈ LinearMap.ker (KaehlerDifferential.map R A S S) := by
        rw [(KaehlerDifferential.exact_mapBaseChange_map R A S).linearMap_ker_eq, hrange]
        trivial
      exact hη
    rw [hzero ω₁, hzero ω₂]
  exact Algebra.Etale.of_formallyUnramified_of_isStandardSmoothOfRelativeDimension (R := R) n

end FrobRankC3

universe u v

theorem solution
    {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S] (n : ℕ)
    [Algebra.IsStandardSmoothOfRelativeDimension n R S] :
    ∃ x : Fin n → S,
      (MvPolynomial.aeval x : MvPolynomial (Fin n) R →ₐ[R] S).toRingHom.Etale :=
  FrobRankC3.main n
end S_Algebra_IsStandardSmoothOfRelativeDimension_exists_etale_aeval
end FermatProofs
end
section

set_option autoImplicit false

universe u v

theorem Algebra.IsStandardSmoothOfRelativeDimension.exists_etale_aeval
    {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S] (n : ℕ)
    [Algebra.IsStandardSmoothOfRelativeDimension n R S] :
    ∃ x : Fin n → S,
      (MvPolynomial.aeval x : MvPolynomial (Fin n) R →ₐ[R] S).toRingHom.Etale := by p2m_exact_reverting @_root_.FermatProofs.S_Algebra_IsStandardSmoothOfRelativeDimension_exists_etale_aeval.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_not_isDomain_stalk_of_mem_irreducibleComponents_of_ne

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

theorem solution
    (Y : Scheme.{u}) (y : ↥Y) (Z₁ Z₂ : Set ↥Y)
    (hZ₁ : Z₁ ∈ irreducibleComponents ↥Y) (hZ₂ : Z₂ ∈ irreducibleComponents ↥Y)
    (hne : Z₁ ≠ Z₂) (hy₁ : y ∈ Z₁) (hy₂ : y ∈ Z₂) :
    ¬ IsDomain (Y.presheaf.stalk y) := by
  intro hdom

  haveI : IrreducibleSpace ↥(Spec (Y.presheaf.stalk y)) :=
    inferInstanceAs (IrreducibleSpace (PrimeSpectrum (Y.presheaf.stalk y)))
  have hS : IsIrreducible {x : ↥Y | x ⤳ y} := by
    rw [← Scheme.range_fromSpecStalk, ← Set.image_univ]
    exact IsIrreducible.image (IrreducibleSpace.isIrreducible_univ _) _ (Y.fromSpecStalk y).continuous.continuousOn
  have hS' : IsIrreducible (closure {x : ↥Y | x ⤳ y}) := hS.closure

  have key : ∀ Z ∈ irreducibleComponents ↥Y, y ∈ Z → Z = closure {x : ↥Y | x ⤳ y} := by
    intro Z hZ hyZ
    obtain ⟨ξ, hξ⟩ := QuasiSober.sober hZ.1 (isClosed_of_mem_irreducibleComponents Z hZ)
    have hξy : ξ ⤳ y := by
      rw [specializes_iff_mem_closure, hξ.def]
      exact hyZ
    have hZle : Z ⊆ closure {x : ↥Y | x ⤳ y} := by
      rw [← hξ.def]
      exact closure_mono (Set.singleton_subset_iff.2 hξy)
    exact Set.Subset.antisymm hZle (hZ.2 hS' hZle)
  exact hne ((key Z₁ hZ₁ hy₁).trans (key Z₂ hZ₂ hy₂).symm)
end S_AlgebraicGeometry_not_isDomain_stalk_of_mem_irreducibleComponents_of_ne
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

theorem AlgebraicGeometry.not_isDomain_stalk_of_mem_irreducibleComponents_of_ne
    (Y : Scheme.{u}) (y : ↥Y) (Z₁ Z₂ : Set ↥Y)
    (hZ₁ : Z₁ ∈ irreducibleComponents ↥Y) (hZ₂ : Z₂ ∈ irreducibleComponents ↥Y)
    (hne : Z₁ ≠ Z₂) (hy₁ : y ∈ Z₁) (hy₂ : y ∈ Z₂) :
    ¬ IsDomain (Y.presheaf.stalk y) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_not_isDomain_stalk_of_mem_irreducibleComponents_of_ne.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_exists_component_isIntegral_and_stabilizer_of_smoothOfRelativeDimension

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry

universe u

namespace SmoothComponentStabilizer

theorem isDomain_stalk {k : Type u} [Field k] (M : Scheme.{u}) (πM : M ⟶ Spec (CommRingCat.of k)) (n : ℕ)
    [SmoothOfRelativeDimension n πM] (y : M) : IsDomain (M.presheaf.stalk y) := by
  obtain ⟨U, hU, V, hV, hy, e, hf⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := n) (f := πM) y

  obtain rfl : U = ⊤ := by
    apply TopologicalSpace.Opens.ext
    apply Set.eq_univ_of_forall
    intro p
    have hp : πM.base y ∈ (U : Set _) := e hy
    have : p = πM.base y := Subsingleton.elim _ _
    rw [this]; exact hp

  let R : Type u := Γ(Spec (CommRingCat.of k), ⊤)
  let S : Type u := Γ(M, V)
  let eR : R ≃+* k := (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv
  haveI : IsDomain R := eR.toMulEquiv.isDomain_iff.mpr inferInstance
  haveI : UniqueFactorizationMonoid R := MulEquiv.uniqueFactorizationMonoid eR.symm.toMulEquiv inferInstance
  letI algRS : Algebra R S := (πM.appLE ⊤ V e).hom.toAlgebra
  haveI : Algebra.IsStandardSmoothOfRelativeDimension n R S := hf
  obtain ⟨xs, hxs⟩ := Algebra.IsStandardSmoothOfRelativeDimension.exists_etale_aeval (R := R) (S := S) n
  let P : Type u := MvPolynomial (Fin n) R
  letI algPS : Algebra P S := (MvPolynomial.aeval xs : P →ₐ[R] S).toRingHom.toAlgebra
  haveI : Algebra.Etale P S := hxs
  haveI : IsIntegrallyClosed P := inferInstance
  letI algSy : Algebra S (M.presheaf.stalk y) := TopCat.Presheaf.algebra_section_stalk M.presheaf ⟨y, hy⟩
  haveI hloc : IsLocalization.AtPrime (M.presheaf.stalk y) (hV.primeIdealOf ⟨y, hy⟩).asIdeal :=
    hV.isLocalization_stalk ⟨y, hy⟩
  exact (Algebra.Etale.isDomain_and_isIntegrallyClosed_of_isLocalization_atPrime P S
    (hV.primeIdealOf ⟨y, hy⟩).asIdeal (M.presheaf.stalk y)).1

theorem eq_of_mem_irreducibleComponents {k : Type u} [Field k] (M : Scheme.{u}) (πM : M ⟶ Spec (CommRingCat.of k)) (n : ℕ)
    [SmoothOfRelativeDimension n πM] (y : M) (Z₁ Z₂ : Set M)
    (h₁ : Z₁ ∈ irreducibleComponents (M : Type u)) (h₂ : Z₂ ∈ irreducibleComponents (M : Type u))
    (hy₁ : y ∈ Z₁) (hy₂ : y ∈ Z₂) : Z₁ = Z₂ := by
  by_contra hne
  exact AlgebraicGeometry.not_isDomain_stalk_of_mem_irreducibleComponents_of_ne M y Z₁ Z₂ h₁ h₂ hne hy₁ hy₂
    (isDomain_stalk M πM n y)

theorem isOpen_of_mem_irreducibleComponents {k : Type u} [Field k] (M : Scheme.{u}) (πM : M ⟶ Spec (CommRingCat.of k)) (n : ℕ)
    [SmoothOfRelativeDimension n πM] (Z : Set M) (hZ : Z ∈ irreducibleComponents (M : Type u)) : IsOpen Z := by
  haveI : Smooth πM := SmoothOfRelativeDimension.smooth (n := n) (f := πM)
  haveI : IsLocallyNoetherian M := LocallyOfFiniteType.isLocallyNoetherian πM
  rw [isOpen_iff_forall_mem_open]
  intro z hz
  obtain ⟨V, hV, hzV, -⟩ := exists_isAffineOpen_mem_and_subset (X := M) (x := z) (U := ⊤) trivial
  haveI : IsNoetherianRing Γ(M, V) := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  haveI : TopologicalSpace.NoetherianSpace V := noetherianSpace_of_isAffineOpen V hV
  have hfin : (irreducibleComponents (V : Type u)).Finite := TopologicalSpace.NoetherianSpace.finite_irreducibleComponents

  let Bad : Set (Set V) := {T | T ∈ irreducibleComponents (V : Type u) ∧ ¬ ((Subtype.val : V → M) '' T ⊆ Z)}
  have hBadfin : Bad.Finite := hfin.subset (fun T hT => hT.1)
  have hBadcl : IsClosed (⋃ T ∈ Bad, T) := hBadfin.isClosed_biUnion (fun T hT => isClosed_of_mem_irreducibleComponents T hT.1)

  have hkey : ∀ T ∈ irreducibleComponents (V : Type u), ∀ w : V, w ∈ T → (w : M) ∈ Z → (Subtype.val : V → M) '' T ⊆ Z := by
    intro T hT w hwT hwZ
    obtain ⟨Z', hZ', hTZ'⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible _
      (hT.1.image Subtype.val continuous_subtype_val.continuousOn)
    have : Z' = Z := eq_of_mem_irreducibleComponents M πM n (w : M) Z' Z hZ' hZ (hTZ' ⟨w, hwT, rfl⟩) hwZ
    rw [← this]; exact hTZ'
  refine ⟨(Subtype.val : V → M) '' (⋃ T ∈ Bad, T)ᶜ, ?_, ?_, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    have hwT : w ∈ irreducibleComponent w := mem_irreducibleComponent
    have hT := irreducibleComponent_mem_irreducibleComponents w
    by_contra hwZ
    apply hw
    refine Set.mem_biUnion (x := irreducibleComponent w) ⟨hT, ?_⟩ hwT
    intro hsub
    exact hwZ (hsub ⟨w, hwT, rfl⟩)
  · exact V.2.isOpenEmbedding_subtypeVal.isOpenMap _ hBadcl.isOpen_compl
  · refine ⟨⟨z, hzV⟩, ?_, rfl⟩
    intro hmem
    simp only [Set.mem_iUnion, exists_prop] at hmem
    obtain ⟨T, hTBad, hzT⟩ := hmem
    exact hTBad.2 (hkey T hTBad.1 ⟨z, hzV⟩ hzT hz)

theorem inv_preimage_eq {C : Scheme.{u}} (U : C.Opens) (f : Aut C) (hf : f.hom ⁻¹ᵁ U = U) : f.inv ⁻¹ᵁ U = U := by
  conv_lhs => rw [← hf]
  rw [← Scheme.Hom.comp_preimage, Iso.inv_hom_id, Scheme.Hom.id_preimage]

end SmoothComponentStabilizer

open SmoothComponentStabilizer in

theorem solution
    {k : Type u} [Field k] (M : Scheme.{u}) (πM : M ⟶ Spec (CommRingCat.of k)) (n : ℕ)
    [SmoothOfRelativeDimension n πM]
    (x : M) (G : Type u) [Group G] (ρ : G →* Aut M) :
    ∃ (C₀ : M.Opens) (G₀ : Subgroup G),
      IsClosed (C₀ : Set M) ∧ _root_.IsConnected (C₀ : Set M) ∧ x ∈ C₀ ∧ IsIntegral (C₀ : Scheme.{u}) ∧
      (∀ g : G, g ∈ G₀ ↔ (ρ g).hom ⁻¹ᵁ C₀ = C₀) ∧
      (∀ g : G, (ρ g).hom.base x ∈ C₀ → g ∈ G₀) := by
  let Z : Set M := irreducibleComponent x
  have hZ : Z ∈ irreducibleComponents (M : Type u) := irreducibleComponent_mem_irreducibleComponents x
  have hZopen : IsOpen Z := isOpen_of_mem_irreducibleComponents M πM n Z hZ
  let C₀ : M.Opens := ⟨Z, hZopen⟩
  let G₀ : Subgroup G :=
    { carrier := {g | (ρ g).hom ⁻¹ᵁ C₀ = C₀}
      one_mem' := by
        show (ρ 1).hom ⁻¹ᵁ C₀ = C₀
        rw [map_one]
        exact Scheme.Hom.id_preimage C₀
      mul_mem' := fun {a b} ha hb => by
        show (ρ (a * b)).hom ⁻¹ᵁ C₀ = C₀
        rw [map_mul, Aut.Aut_mul_def, Iso.trans_hom, Scheme.Hom.comp_preimage]
        change (ρ b).hom ⁻¹ᵁ ((ρ a).hom ⁻¹ᵁ C₀) = C₀
        rw [ha, hb]
      inv_mem' := fun {a} ha => by
        show (ρ a⁻¹).hom ⁻¹ᵁ C₀ = C₀
        rw [map_inv, Aut.Aut_inv_def]
        exact inv_preimage_eq C₀ (ρ a) ha }
  refine ⟨C₀, G₀, isClosed_irreducibleComponent, isIrreducible_irreducibleComponent.isConnected,
    mem_irreducibleComponent, ?_, fun g => Iff.rfl, ?_⟩
  ·
    haveI : Smooth πM := SmoothOfRelativeDimension.smooth (n := n) (f := πM)
    haveI : IsReduced M := AlgebraicGeometry.isReduced_of_smooth_of_field πM
    haveI : IsReduced (C₀ : Scheme.{u}) := isReduced_of_isOpenImmersion C₀.ι
    haveI : IrreducibleSpace (C₀ : Scheme.{u}) := Subtype.irreducibleSpace isIrreducible_irreducibleComponent
    exact isIntegral_of_irreducibleSpace_of_isReduced _
  · intro g hg
    show (ρ g).hom ⁻¹ᵁ C₀ = C₀

    let φ := Scheme.homeoOfIso (ρ g)
    have hpre : φ ⁻¹' Z ∈ irreducibleComponents (M : Type u) :=
      preimage_mem_irreducibleComponents hZ φ.isOpenEmbedding
        (by rw [φ.range_coe, Set.inter_univ]; exact hZ.1.nonempty)
    have hxpre : x ∈ φ ⁻¹' Z := hg
    have heq : φ ⁻¹' Z = Z :=
      eq_of_mem_irreducibleComponents M πM n x _ _ hpre hZ hxpre mem_irreducibleComponent
    apply TopologicalSpace.Opens.ext
    exact heq

end S_AlgebraicGeometry_exists_component_isIntegral_and_stabilizer_of_smoothOfRelativeDimension
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry

universe u

theorem AlgebraicGeometry.exists_component_isIntegral_and_stabilizer_of_smoothOfRelativeDimension
    {k : Type u} [Field k] (M : Scheme.{u}) (πM : M ⟶ Spec (CommRingCat.of k)) (n : ℕ)
    [SmoothOfRelativeDimension n πM]
    (x : M) (G : Type u) [Group G] (ρ : G →* Aut M) :
    ∃ (C₀ : M.Opens) (G₀ : Subgroup G),
      IsClosed (C₀ : Set M) ∧ _root_.IsConnected (C₀ : Set M) ∧ x ∈ C₀ ∧ IsIntegral (C₀ : Scheme.{u}) ∧
      (∀ g : G, g ∈ G₀ ↔ (ρ g).hom ⁻¹ᵁ C₀ = C₀) ∧
      (∀ g : G, (ρ g).hom.base x ∈ C₀ → g ∈ G₀) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_exists_component_isIntegral_and_stabilizer_of_smoothOfRelativeDimension.solution
end
section
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_endDegree_schemeHomOverComp_eq_mul_of_ne_zero
attribute [-instance] instTopologicallyFGOfFiniteType
attribute [-simp] RegularLocalRingQuotientAscent.dualNumberFst_apply

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

namespace AbelianVarietyIntegralConnected

theorem isIntegral_and_preconnectedSpace {K : Type u} [Field K] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of K))
    (hA : AbelianSchemePropertyBundle K f) (g : ℕ) [SmoothOfRelativeDimension g f] :
    IsIntegral A ∧ PreconnectedSpace A := by

  have exists_place_above₆ : f.base ⁻¹' {IsLocalRing.closedPoint K} = Set.univ := by
    apply Set.eq_univ_of_forall
    intro a
    exact Subsingleton.elim _ _
  have hconn : _root_.IsConnected (Set.univ : Set A) := by
    rw [← exists_place_above₆]; exact hA.connectedFibres _
  haveI : ConnectedSpace A := connectedSpace_iff_univ.mpr hconn
  obtain ⟨x⟩ := hconn.nonempty

  obtain ⟨C₀, -, hC₀cl, -, hx, hC₀int, -, -⟩ :=
    AlgebraicGeometry.exists_component_isIntegral_and_stabilizer_of_smoothOfRelativeDimension A f g x PUnit.{u + 1}
      (1 : PUnit.{u + 1} →* Aut A)
  have hC₀univ : (C₀ : Set A) = Set.univ := IsClopen.eq_univ ⟨hC₀cl, C₀.2⟩ ⟨x, hx⟩
  haveI := hC₀int
  have hirr : IsIrreducible (C₀ : Set A) :=
    isIrreducible_iff_irreducibleSpace.mpr (inferInstance : IrreducibleSpace (C₀ : Scheme.{u}))
  rw [hC₀univ] at hirr
  haveI : IrreducibleSpace A := (irreducibleSpace_def A).mpr hirr
  haveI : Smooth f := hA.smooth
  haveI : IsReduced A := AlgebraicGeometry.isReduced_of_smooth_of_field f
  exact ⟨isIntegral_of_irreducibleSpace_of_isReduced A, inferInstance⟩

end AbelianVarietyIntegralConnected

theorem solution
    (K : Type u) [Field K] [IsAlgClosed K] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of K))
    (L : RelativeGroupLaw K f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle K f)
    (g : ℕ) [SmoothOfRelativeDimension g f]
    (β γ : SchemeHomOver f f)
    (hβ : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K)) (x y : SchemeHomOver t f),
      NeronModelInfra.schemeHomOverComp (L.mul t x y) β =
        L.mul t (NeronModelInfra.schemeHomOverComp x β) (NeronModelInfra.schemeHomOverComp y β))
    (hγ : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K)) (x y : SchemeHomOver t f),
      NeronModelInfra.schemeHomOverComp (L.mul t x y) γ =
        L.mul t (NeronModelInfra.schemeHomOverComp x γ) (NeronModelInfra.schemeHomOverComp y γ))
    (hβ0 : L.endDegree β ≠ 0) (hγ0 : L.endDegree γ ≠ 0) :
    L.endDegree (NeronModelInfra.schemeHomOverComp β γ) = L.endDegree β * L.endDegree γ := by
  haveI : IsProper f := hA.proper
  obtain ⟨hint, hpre⟩ := AbelianVarietyIntegralConnected.isIntegral_and_preconnectedSpace f hA g
  haveI := hint
  haveI := hpre

  haveI hkβ : IsFinite (L.endKerStr β) := by
    by_contra h; exact hβ0 (L.endDegree_of_not_isFinite β h)
  haveI hkγ : IsFinite (L.endKerStr γ) := by
    by_contra h; exact hγ0 (L.endDegree_of_not_isFinite γ h)

  haveI : IsFinite β.1 := GoodReductionJacobian.RelativeGroupLaw.isFinite_of_isFinite_endKerStr K f L β hβ
  haveI : IsFinite γ.1 := GoodReductionJacobian.RelativeGroupLaw.isFinite_of_isFinite_endKerStr K f L γ hγ
  haveI : Flat β.1 :=
    (AlgebraicGeometry.isFinite_and_flat_and_surjective_of_locallyQuasiFinite_of_smoothOfRelativeDimension f f g β.1 β.2).2.1
  haveI : Flat γ.1 :=
    (AlgebraicGeometry.isFinite_and_flat_and_surjective_of_locallyQuasiFinite_of_smoothOfRelativeDimension f f g γ.1 γ.2).2.1
  exact GoodReductionJacobian.RelativeGroupLaw.endDegree_schemeHomOverComp_of_isFinite_of_flat K f L β γ

end S_GoodReductionJacobian_RelativeGroupLaw_endDegree_schemeHomOverComp_eq_mul_of_ne_zero
end FermatProofs
end
section
attribute [-instance] instTopologicallyFGOfFiniteType
attribute [-simp] RegularLocalRingQuotientAscent.dualNumberFst_apply

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem GoodReductionJacobian.RelativeGroupLaw.endDegree_schemeHomOverComp_eq_mul_of_ne_zero
    (K : Type u) [Field K] [IsAlgClosed K] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of K))
    (L : RelativeGroupLaw K f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle K f)
    (g : ℕ) [SmoothOfRelativeDimension g f]
    (β γ : SchemeHomOver f f)
    (hβ : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K)) (x y : SchemeHomOver t f),
      NeronModelInfra.schemeHomOverComp (L.mul t x y) β =
        L.mul t (NeronModelInfra.schemeHomOverComp x β) (NeronModelInfra.schemeHomOverComp y β))
    (hγ : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K)) (x y : SchemeHomOver t f),
      NeronModelInfra.schemeHomOverComp (L.mul t x y) γ =
        L.mul t (NeronModelInfra.schemeHomOverComp x γ) (NeronModelInfra.schemeHomOverComp y γ))
    (hβ0 : L.endDegree β ≠ 0) (hγ0 : L.endDegree γ ≠ 0) :
    L.endDegree (NeronModelInfra.schemeHomOverComp β γ) = L.endDegree β * L.endDegree γ := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_endDegree_schemeHomOverComp_eq_mul_of_ne_zero.solution
end
