import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.KaehlerModule
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.IntegralReduced.ReducedOfSmooth
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Smooth.StalkRegular
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.RegularRings.IsDomain
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.RelativeGroupLaw
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.TwoAffineOpenCover
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.AffineOpens.RationalPoints
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Morphisms.PullbackAffineSectionsTensor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.AffineOpens.HolomorphicSections
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.LieTheory.LocalGroupLaws.LocalExponential
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CerednikDrinfeld.FakeEllipticModuli
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Analysis.LocalHomomorphisms.LocalHomomorphismExtension
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.ComplexUniformization.JacobianSequentialCompactness
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RelativeGroupLaw.JacobianMultiplicationSurjectiveOnPoints
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.SmoothRelativeDimension.KrullDimensionUpperBound
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.SmoothRelativeDimension.KrullDimensionLowerBound
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.RelativeGroupLaw.JacobianRelativeDimensionOverLocalRing
section
namespace FermatProofs.S_Algebra_exists_isStandardEtale_mvPolynomial_localizationAway_of_smooth_of_kaehlerDifferential

set_option autoImplicit false

open Topology TensorProduct

namespace StandardEtaleCoordinates

variable {S : Type} [CommRing S]

theorem rankAtStalk_eq [IsDomain S] {M : Type} [AddCommGroup M] [Module S M] [Module.FinitePresentation S M]
    [Module.Flat S M] {n : ℕ} (hrank : Module.rank S M = n) (p : PrimeSpectrum S) : Module.rankAtStalk M p = n := by
  rw [(Module.isLocallyConstant_rankAtStalk (R := S) (M := M)).apply_eq_of_preconnectedSpace p ⟨⊥, Ideal.isPrime_bot⟩]
  have hle : (⊥ : Ideal S).primeCompl ≤ nonZeroDivisors S := by
    intro x hx
    exact mem_nonZeroDivisors_of_ne_zero (fun h0 => hx (h0 ▸ (Submodule.zero_mem ⊥ : (0 : S) ∈ (⊥ : Ideal S))))
  have hr : Module.rank (Localization.AtPrime (⊥ : Ideal S)) (LocalizedModule (⊥ : Ideal S).primeCompl M) = n := by
    rw [IsLocalization.rank_eq (S := Localization.AtPrime (⊥ : Ideal S)) (p := (⊥ : Ideal S).primeCompl) (hp := hle),
      IsLocalizedModule.rank_eq (p := (⊥ : Ideal S).primeCompl) (f := LocalizedModule.mkLinearMap (⊥ : Ideal S).primeCompl M)
        (hp := hle), hrank]
  show Module.finrank (Localization.AtPrime (⊥ : Ideal S)) (LocalizedModule (⊥ : Ideal S).primeCompl M) = n
  exact Module.finrank_eq_of_rank_eq (by rw [hr])

theorem exists_smul_mem_of_mk_mem {M : Type} [AddCommGroup M] [Module S M] (𝔭 : Ideal S) [𝔭.IsPrime]
    (N : Submodule S M) (x : M)
    (h : LocalizedModule.mk x (1 : 𝔭.primeCompl) ∈
      N.localized' (Localization.AtPrime 𝔭) 𝔭.primeCompl (LocalizedModule.mkLinearMap 𝔭.primeCompl M)) :
    ∃ r : S, r ∉ 𝔭 ∧ r • x ∈ N := by
  rw [Submodule.mem_localized', IsLocalizedModule.mk_eq_mk'] at h
  obtain ⟨m, hm, s, hms⟩ := h
  rw [IsLocalizedModule.mk'_eq_mk'_iff] at hms
  obtain ⟨c, hc⟩ := hms
  have hcx : ((c : S) * (s : S)) • x = (c : S) • m := by
    have := hc
    simp only [one_smul, Submonoid.smul_def, smul_smul] at this
    exact this
  exact ⟨(c : S) * (s : S), ‹𝔭.IsPrime›.mul_notMem c.2 s.2, by rw [hcx]; exact N.smul_mem _ hm⟩

theorem localized'_sup {M N : Type} [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]
    (p : Submonoid S) (T : Type) [CommRing T] [Algebra S T] [IsLocalization p T] [Module T N]
    [IsScalarTower S T N] (f : M →ₗ[S] N) [IsLocalizedModule p f] (A B : Submodule S M) :
    (A ⊔ B).localized' T p f = A.localized' T p f ⊔ B.localized' T p f :=
  (Submodule.localized'gi T p f).gc.l_sup

attribute [local instance] Module.free_of_flat_of_isLocalRing in

theorem bijective_linearCombination {M : Type} [AddCommGroup M] [Module S M] [Module.Finite S M] [Module.Flat S M]
    (𝔪 : Ideal S) [𝔪.IsMaximal] {n : ℕ} (hn : Module.rankAtStalk M ⟨𝔪, inferInstance⟩ = n)
    (x : Fin n → M) (hx : 𝔪 • (⊤ : Submodule S M) ⊔ Submodule.span S (Set.range x) = ⊤) :
    Function.Bijective (Fintype.linearCombination (Localization.AtPrime 𝔪)
      (fun i => LocalizedModule.mk (x i) (1 : 𝔪.primeCompl))) := by
  set ω : Fin n → LocalizedModule 𝔪.primeCompl M := fun i => LocalizedModule.mk (x i) (1 : 𝔪.primeCompl) with hω
  set ψ := Fintype.linearCombination (Localization.AtPrime 𝔪) ω with hψ
  have hn' : Module.finrank (Localization.AtPrime 𝔪) (LocalizedModule 𝔪.primeCompl M) = n := hn

  have hloc := congrArg (Submodule.localized' (Localization.AtPrime 𝔪) 𝔪.primeCompl
    (LocalizedModule.mkLinearMap 𝔪.primeCompl M)) hx
  rw [localized'_sup, Submodule.localized'_smul, Ideal.localized'_eq_map, Submodule.localized'_top,
    Localization.AtPrime.map_eq_maximalIdeal, Submodule.localized'_span, ← Set.range_comp] at hloc
  have hrange : (LocalizedModule.mkLinearMap 𝔪.primeCompl M) ∘ x = ω := by
    funext i; rfl
  rw [hrange] at hloc
  have hspan : Submodule.span (Localization.AtPrime 𝔪) (Set.range ω) = ⊤ := by
    refine top_le_iff.mp (Submodule.le_of_le_smul_of_le_jacobson_bot (N' := ⊤) Module.Finite.fg_top
      (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge ?_)
    rw [sup_comm, hloc]
  have hsurj : Function.Surjective ψ := by
    rw [← LinearMap.range_eq_top, hψ, Fintype.range_linearCombination, hspan]

  let b := Module.finBasisOfFinrankEq (Localization.AtPrime 𝔪) (LocalizedModule 𝔪.primeCompl M) hn'
  have hcomp : Function.Surjective (b.equivFun.toLinearMap.comp ψ) :=
    b.equivFun.surjective.comp hsurj
  have hinj : Function.Injective (b.equivFun.toLinearMap.comp ψ) :=
    OrzechProperty.injective_of_surjective_endomorphism _ hcomp
  have hinj' : Function.Injective (⇑b.equivFun ∘ ⇑ψ) := by
    rw [LinearMap.coe_comp, LinearEquiv.coe_coe] at hinj
    exact hinj
  exact ⟨Function.Injective.of_comp hinj', hsurj⟩

theorem D_algebraMap_eq_zero (R A : Type) [CommRing R] [CommRing A] [Algebra R A] (r : R) :
    KaehlerDifferential.D R A (algebraMap R A r) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, Derivation.map_smul, Derivation.map_one_eq_zero, smul_zero]

theorem notMem_support_kaehlerDifferential {R : Type} [CommRing R] [Algebra ℂ R] [Algebra ℂ S] [Algebra R S]
    [IsScalarTower ℂ R S] {n : ℕ} (t : Fin n → S) (ht : ∀ i, ∃ r : R, algebraMap R S r = t i)
    (𝔪 : Ideal S) [𝔪.IsMaximal]
    (hspan : Submodule.span (Localization.AtPrime 𝔪)
      (Set.range fun i => LocalizedModule.mk (KaehlerDifferential.D ℂ S (t i)) (1 : 𝔪.primeCompl)) = ⊤) :
    (⟨𝔪, Ideal.IsMaximal.isPrime inferInstance⟩ : PrimeSpectrum S) ∉ Module.support S (Ω[S⁄R]) := by
  rw [Module.notMem_support_iff']
  intro m
  obtain ⟨ω₁, rfl⟩ := KaehlerDifferential.map_surjective ℂ R S m
  have hmem : LocalizedModule.mk ω₁ (1 : 𝔪.primeCompl) ∈
      (Submodule.span S (Set.range fun i => KaehlerDifferential.D ℂ S (t i))).localized' (Localization.AtPrime 𝔪)
        𝔪.primeCompl (LocalizedModule.mkLinearMap 𝔪.primeCompl (Ω[S⁄ℂ])) := by
    rw [Submodule.localized'_span, ← Set.range_comp]
    have : (LocalizedModule.mkLinearMap 𝔪.primeCompl (Ω[S⁄ℂ])) ∘ (fun i => KaehlerDifferential.D ℂ S (t i)) =
        fun i => LocalizedModule.mk (KaehlerDifferential.D ℂ S (t i)) (1 : 𝔪.primeCompl) := by
      funext i; rfl
    rw [this, hspan]
    trivial
  obtain ⟨r, hr, hrω⟩ := exists_smul_mem_of_mk_mem 𝔪 _ ω₁ hmem
  refine ⟨r, hr, ?_⟩
  rw [← LinearMap.map_smul]
  have hle : Submodule.span S (Set.range fun i => KaehlerDifferential.D ℂ S (t i)) ≤
      LinearMap.ker (KaehlerDifferential.map ℂ R S S) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    obtain ⟨ri, hri⟩ := ht i
    show KaehlerDifferential.D ℂ S (t i) ∈ LinearMap.ker (KaehlerDifferential.map ℂ R S S)
    rw [LinearMap.mem_ker, KaehlerDifferential.map_D, Algebra.algebraMap_self_apply, ← hri, D_algebraMap_eq_zero]
  exact hle hrω

theorem notMem_support_h1Cotangent [Algebra ℂ S] [Algebra.FormallySmooth ℂ S] {n : ℕ}
    [Algebra (MvPolynomial (Fin n) ℂ) S] [IsScalarTower ℂ (MvPolynomial (Fin n) ℂ) S]
    (t : Fin n → S) (hX : ∀ i, algebraMap (MvPolynomial (Fin n) ℂ) S (MvPolynomial.X i) = t i)
    (𝔪 : Ideal S) [𝔪.IsMaximal]
    (hψ : Function.Injective (Fintype.linearCombination (Localization.AtPrime 𝔪)
      (fun i => LocalizedModule.mk (KaehlerDifferential.D ℂ S (t i)) (1 : 𝔪.primeCompl)))) :
    (⟨𝔪, Ideal.IsMaximal.isPrime inferInstance⟩ : PrimeSpectrum S) ∉
      Module.support S (Algebra.H1Cotangent (MvPolynomial (Fin n) ℂ) S) := by
  classical
  set R := MvPolynomial (Fin n) ℂ with hR
  rw [Module.notMem_support_iff']
  intro h
  have hinj : Function.Injective (Algebra.H1Cotangent.δ ℂ R S) := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨w, rfl⟩ := (Algebra.H1Cotangent.exact_map_δ (R := ℂ) (S := R) (T := S) z).1 hz
    rw [Subsingleton.elim w 0, LinearMap.map_zero]
  have hδ0 : KaehlerDifferential.mapBaseChange ℂ R S (Algebra.H1Cotangent.δ ℂ R S h) = 0 :=
    (Algebra.H1Cotangent.exact_δ_mapBaseChange (R := ℂ) (S := R) (T := S) _).2 ⟨h, rfl⟩

  let B : Module.Basis (Fin n) S (S ⊗[R] Ω[R⁄ℂ]) :=
    Algebra.TensorProduct.basis S (KaehlerDifferential.mvPolynomialBasis ℂ (Fin n))
  have hB : ∀ i, B i = (1 : S) ⊗ₜ[R] KaehlerDifferential.D ℂ R (MvPolynomial.X i) := by
    intro i
    rw [show B i = Algebra.TensorProduct.basis S (KaehlerDifferential.mvPolynomialBasis ℂ (Fin n)) i from rfl,
      Algebra.TensorProduct.basis_apply, KaehlerDifferential.mvPolynomialBasis_apply]
  set a : Fin n → S := fun i => B.repr (Algebra.H1Cotangent.δ ℂ R S h) i with ha
  have hsum : Algebra.H1Cotangent.δ ℂ R S h = ∑ i, a i • B i := (B.sum_repr _).symm
  have hmap : ∀ i, KaehlerDifferential.mapBaseChange ℂ R S (B i) = KaehlerDifferential.D ℂ S (t i) := by
    intro i
    rw [hB, KaehlerDifferential.mapBaseChange_tmul, KaehlerDifferential.map_D, hX, one_smul]
  have hzero : ∑ i, a i • KaehlerDifferential.D ℂ S (t i) = 0 := by
    have := hδ0
    rw [hsum, map_sum] at this
    simp only [map_smul, hmap] at this
    exact this

  have hloc : Fintype.linearCombination (Localization.AtPrime 𝔪)
      (fun i => LocalizedModule.mk (KaehlerDifferential.D ℂ S (t i)) (1 : 𝔪.primeCompl))
      (fun i => algebraMap S (Localization.AtPrime 𝔪) (a i)) = 0 := by
    rw [Fintype.linearCombination_apply]
    have : ∀ i, algebraMap S (Localization.AtPrime 𝔪) (a i) •
        LocalizedModule.mk (KaehlerDifferential.D ℂ S (t i)) (1 : 𝔪.primeCompl) =
        LocalizedModule.mkLinearMap 𝔪.primeCompl (Ω[S⁄ℂ]) (a i • KaehlerDifferential.D ℂ S (t i)) := by
      intro i
      rw [algebraMap_smul, LinearMap.map_smul]
      rfl
    simp only [this, ← map_sum, hzero, map_zero]
  have hai : ∀ i, algebraMap S (Localization.AtPrime 𝔪) (a i) = 0 := by
    intro i
    have := hψ (hloc.trans (map_zero _).symm)
    exact congrFun this i
  choose c hc using fun i => (IsLocalization.map_eq_zero_iff 𝔪.primeCompl (Localization.AtPrime 𝔪) (a i)).1 (hai i)

  set C : 𝔪.primeCompl := ∏ i, c i with hC
  have hCa : ∀ i, (C : S) * a i = 0 := by
    intro i
    rw [hC, Submonoid.coe_finset_prod, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_assoc, hc i, mul_zero]
  refine ⟨C, C.2, hinj ?_⟩
  rw [LinearMap.map_smul, map_zero, hsum, Finset.smul_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [smul_smul, hCa i, zero_smul]

end StandardEtaleCoordinates

open StandardEtaleCoordinates in
theorem solution
    (S : Type) [CommRing S] [IsDomain S] [Algebra ℂ S] [Algebra.FiniteType ℂ S] (hsm : Algebra.Smooth ℂ S)
    {n : ℕ} (hrank : Module.rank S (KaehlerDifferential ℂ S) = n)
    (σ₀ : S →ₐ[ℂ] ℂ) (t : Fin n → S)
    (hdt : (RingHom.ker σ₀.toRingHom) • (⊤ : Submodule S (KaehlerDifferential ℂ S)) ⊔
        Submodule.span S (Set.range fun i : Fin n => KaehlerDifferential.D ℂ S (t i)) = ⊤) :
    ∃ g : S, σ₀ g ≠ 0 ∧
      letI : Algebra (MvPolynomial (Fin n) ℂ) (Localization.Away g) :=
        ((algebraMap S (Localization.Away g)).comp (MvPolynomial.aeval t).toRingHom).toAlgebra
      Algebra.IsStandardEtale (MvPolynomial (Fin n) ℂ) (Localization.Away g) := by
  classical
  haveI := hsm
  letI algX : Algebra (MvPolynomial (Fin n) ℂ) S := (MvPolynomial.aeval t).toRingHom.toAlgebra
  have halg : ∀ p : MvPolynomial (Fin n) ℂ, algebraMap (MvPolynomial (Fin n) ℂ) S p = MvPolynomial.aeval t p :=
    fun _ => rfl
  haveI : IsScalarTower ℂ (MvPolynomial (Fin n) ℂ) S := IsScalarTower.of_algebraMap_eq (fun c => by
    rw [halg, MvPolynomial.algebraMap_eq, MvPolynomial.aeval_C])
  have hX : ∀ i, algebraMap (MvPolynomial (Fin n) ℂ) S (MvPolynomial.X i) = t i := fun i => by
    rw [halg, MvPolynomial.aeval_X]
  haveI : Algebra.FiniteType (MvPolynomial (Fin n) ℂ) S :=
    Algebra.FiniteType.of_restrictScalars_finiteType ℂ (MvPolynomial (Fin n) ℂ) S
  haveI : Algebra.FinitePresentation (MvPolynomial (Fin n) ℂ) S :=
    (Algebra.FinitePresentation.of_finiteType (R := MvPolynomial (Fin n) ℂ) (A := S)).mp ‹_›

  set 𝔪 : Ideal S := RingHom.ker σ₀.toRingHom with h𝔪
  haveI h𝔪max : 𝔪.IsMaximal := by
    rw [h𝔪]; exact RingHom.ker_isMaximal_of_surjective σ₀.toRingHom (fun c => ⟨algebraMap ℂ S c, σ₀.commutes c⟩)

  have hn : Module.rankAtStalk (Ω[S⁄ℂ]) ⟨𝔪, inferInstance⟩ = n := rankAtStalk_eq hrank _
  have hψ := bijective_linearCombination 𝔪 hn (fun i => KaehlerDifferential.D ℂ S (t i)) (by rw [h𝔪]; exact hdt)
  have hspan : Submodule.span (Localization.AtPrime 𝔪)
      (Set.range fun i => LocalizedModule.mk (KaehlerDifferential.D ℂ S (t i)) (1 : 𝔪.primeCompl)) = ⊤ := by
    rw [← Fintype.range_linearCombination, LinearMap.range_eq_top]
    exact hψ.2
  have hEt : Algebra.IsEtaleAt (MvPolynomial (Fin n) ℂ) 𝔪 := by
    have : (⟨𝔪, inferInstance⟩ : PrimeSpectrum S) ∈ Algebra.etaleLocus (MvPolynomial (Fin n) ℂ) S := by
      rw [Algebra.etaleLocus_eq_compl_support]
      exact ⟨notMem_support_kaehlerDifferential t (fun i => ⟨MvPolynomial.X i, hX i⟩) 𝔪 hspan,
        notMem_support_h1Cotangent t hX 𝔪 hψ.1⟩
    exact Algebra.mem_etaleLocus_iff.1 this
  obtain ⟨g, hg𝔪, hSE⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := MvPolynomial (Fin n) ℂ) 𝔪
  refine ⟨g, fun h0 => hg𝔪 (by rw [h𝔪, RingHom.mem_ker]; exact h0), ?_⟩

  have hinst : (((algebraMap S (Localization.Away g)).comp (MvPolynomial.aeval t).toRingHom).toAlgebra :
      Algebra (MvPolynomial (Fin n) ℂ) (Localization.Away g)) =
      (inferInstance : Algebra (MvPolynomial (Fin n) ℂ) (Localization.Away g)) := by
    refine Algebra.algebra_ext _ _ (fun p => ?_)
    rw [RingHom.algebraMap_toAlgebra, RingHom.comp_apply,
      IsScalarTower.algebraMap_apply (MvPolynomial (Fin n) ℂ) S (Localization.Away g), halg]
    rfl
  rw [hinst]
  exact hSE
end S_Algebra_exists_isStandardEtale_mvPolynomial_localizationAway_of_smooth_of_kaehlerDifferential
end FermatProofs
end
section

set_option autoImplicit false

open Topology

theorem Algebra.exists_isStandardEtale_mvPolynomial_localizationAway_of_smooth_of_kaehlerDifferential
    (S : Type) [CommRing S] [IsDomain S] [Algebra ℂ S] [Algebra.FiniteType ℂ S] (hsm : Algebra.Smooth ℂ S)
    {n : ℕ} (hrank : Module.rank S (KaehlerDifferential ℂ S) = n)
    (σ₀ : S →ₐ[ℂ] ℂ) (t : Fin n → S)
    (hdt : (RingHom.ker σ₀.toRingHom) • (⊤ : Submodule S (KaehlerDifferential ℂ S)) ⊔
        Submodule.span S (Set.range fun i : Fin n => KaehlerDifferential.D ℂ S (t i)) = ⊤) :
    ∃ g : S, σ₀ g ≠ 0 ∧
      letI : Algebra (MvPolynomial (Fin n) ℂ) (Localization.Away g) :=
        ((algebraMap S (Localization.Away g)).comp (MvPolynomial.aeval t).toRingHom).toAlgebra
      Algebra.IsStandardEtale (MvPolynomial (Fin n) ℂ) (Localization.Away g) := by p2m_exact_reverting @_root_.FermatProofs.S_Algebra_exists_isStandardEtale_mvPolynomial_localizationAway_of_smooth_of_kaehlerDifferential.solution
end
section
namespace FermatProofs.S_Algebra_IsStandardEtale_exists_forall_algHom_eval_map_eval_eq_zero_and_ext_and_surj_and_repr_of_mvPolynomial

set_option autoImplicit false

open Polynomial

theorem solution
    (k : Type) [Field k] {n : ℕ} (A : Type) [CommRing A] [Algebra k A] [Algebra (MvPolynomial (Fin n) k) A]
    [IsScalarTower k (MvPolynomial (Fin n) k) A] [Algebra.IsStandardEtale (MvPolynomial (Fin n) k) A] :
    ∃ (x : A) (F G : Polynomial (MvPolynomial (Fin n) k)),
      (∀ τ : A →ₐ[k] k,
        (F.map (MvPolynomial.eval fun i : Fin n => τ (algebraMap (MvPolynomial (Fin n) k) A (MvPolynomial.X i)))).eval (τ x) = 0 ∧
        (G.map (MvPolynomial.eval fun i : Fin n => τ (algebraMap (MvPolynomial (Fin n) k) A (MvPolynomial.X i)))).eval (τ x) ≠ 0 ∧
        ((Polynomial.derivative F).map (MvPolynomial.eval fun i : Fin n => τ (algebraMap (MvPolynomial (Fin n) k) A (MvPolynomial.X i)))).eval (τ x) ≠ 0) ∧
      (∀ τ τ' : A →ₐ[k] k,
        (∀ i : Fin n, τ (algebraMap (MvPolynomial (Fin n) k) A (MvPolynomial.X i)) =
          τ' (algebraMap (MvPolynomial (Fin n) k) A (MvPolynomial.X i))) → τ x = τ' x → τ = τ') ∧
      (∀ (z : Fin n → k) (w : k), (F.map (MvPolynomial.eval z)).eval w = 0 → (G.map (MvPolynomial.eval z)).eval w ≠ 0 →
        ∃ τ : A →ₐ[k] k, (∀ i : Fin n, τ (algebraMap (MvPolynomial (Fin n) k) A (MvPolynomial.X i)) = z i) ∧ τ x = w) ∧
      (∀ s : A, ∃ (h : Polynomial (MvPolynomial (Fin n) k)) (N : ℕ), ∀ τ : A →ₐ[k] k,
        τ s * ((G.map (MvPolynomial.eval fun i : Fin n => τ (algebraMap (MvPolynomial (Fin n) k) A (MvPolynomial.X i)))).eval (τ x)) ^ N =
          (h.map (MvPolynomial.eval fun i : Fin n => τ (algebraMap (MvPolynomial (Fin n) k) A (MvPolynomial.X i)))).eval (τ x)) := by
  classical
  set R := MvPolynomial (Fin n) k with hR
  obtain ⟨P⟩ := (Algebra.IsStandardEtale.nonempty_standardEtalePresentation :
    Nonempty (StandardEtalePresentation R A))

  have hring : ∀ τ : A →ₐ[k] k, (τ : A →+* k).comp (algebraMap R A) =
      MvPolynomial.eval (fun i : Fin n => τ (algebraMap R A (MvPolynomial.X i))) := by
    intro τ
    apply MvPolynomial.ringHom_ext
    · intro a
      show τ (algebraMap R A (MvPolynomial.C a)) = MvPolynomial.eval _ (MvPolynomial.C a)
      rw [MvPolynomial.eval_C, ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply, AlgHom.commutes,
        Algebra.algebraMap_self, RingHom.id_apply]
    · intro i
      show τ (algebraMap R A (MvPolynomial.X i)) = MvPolynomial.eval _ (MvPolynomial.X i)
      rw [MvPolynomial.eval_X]
  have hev : ∀ (τ : A →ₐ[k] k) (q : Polynomial R),
      τ (aeval P.x q) = (q.map (MvPolynomial.eval fun i : Fin n => τ (algebraMap R A (MvPolynomial.X i)))).eval (τ P.x) := by
    intro τ q
    rw [aeval_def, show τ (eval₂ (algebraMap R A) P.x q) = (τ : A →+* k) (eval₂ (algebraMap R A) P.x q) from rfl,
      hom_eval₂, hring τ, eval₂_eq_eval_map]
    rfl
  obtain ⟨hf0, hgU⟩ := P.hasMap
  refine ⟨P.x, P.f, P.g, ?_, ?_, ?_, ?_⟩
  ·
    intro τ
    refine ⟨?_, ?_, ?_⟩
    · rw [← hev, hf0, map_zero]
    · rw [← hev]; exact (hgU.map τ).ne_zero
    · rw [← hev]; exact (P.hasMap.isUnit_derivative_f.map τ).ne_zero
  ·
    intro τ τ' hX hx
    letI instk : Algebra R k := (MvPolynomial.eval fun i : Fin n => τ (algebraMap R A (MvPolynomial.X i))).toAlgebra
    have hv : (fun i : Fin n => τ' (algebraMap R A (MvPolynomial.X i)))
        = fun i : Fin n => τ (algebraMap R A (MvPolynomial.X i)) := funext fun i => (hX i).symm
    let τR : A →ₐ[R] k :=
      { toRingHom := (τ : A →+* k)
        commutes' := fun p => by
          show ((τ : A →+* k).comp (algebraMap R A)) p = _
          rw [hring τ]; rfl }
    let τR' : A →ₐ[R] k :=
      { toRingHom := (τ' : A →+* k)
        commutes' := fun p => by
          show ((τ' : A →+* k).comp (algebraMap R A)) p = _
          rw [hring τ', hv]; rfl }
    have hcomp : τR.comp (P.equivRing.symm : P.Ring →ₐ[R] A) = τR'.comp (P.equivRing.symm : P.Ring →ₐ[R] A) := by
      apply StandardEtalePair.hom_ext
      show τ (P.equivRing.symm P.X) = τ' (P.equivRing.symm P.X)
      rw [P.equivRing_symm_X]; exact hx
    apply AlgHom.ext
    intro s
    have := congrArg (fun φ : P.Ring →ₐ[R] k => φ (P.equivRing s)) hcomp
    simp at this
    exact this
  ·
    intro z w hF hG
    letI instk : Algebra R k := (MvPolynomial.eval z).toAlgebra
    have haev : ∀ q : Polynomial R, aeval (R := R) w q = (q.map (MvPolynomial.eval z)).eval w := by
      intro q
      rw [aeval_def, show algebraMap R k = MvPolynomial.eval z from rfl, eval₂_eq_eval_map]
    have hmap : P.HasMap (S := k) w := ⟨by rw [haev]; exact hF, isUnit_iff_ne_zero.2 (by rw [haev]; exact hG)⟩
    let ψ : P.Ring →ₐ[R] k := P.lift w hmap
    let θ : A →ₐ[R] k := ψ.comp (P.equivRing : A ≃ₐ[R] P.Ring).toAlgHom
    let τ : A →ₐ[k] k :=
      { toRingHom := (θ : A →+* k)
        commutes' := fun c => by
          show θ (algebraMap k A c) = c
          rw [IsScalarTower.algebraMap_apply k R A, AlgHom.commutes]
          show MvPolynomial.eval z (algebraMap k R c) = c
          rw [MvPolynomial.algebraMap_eq, MvPolynomial.eval_C] }
    refine ⟨τ, ?_, ?_⟩
    · intro i
      show θ (algebraMap R A (MvPolynomial.X i)) = z i
      rw [AlgHom.commutes]
      show MvPolynomial.eval z (MvPolynomial.X i) = z i
      rw [MvPolynomial.eval_X]
    · show ψ (P.equivRing P.x) = w
      rw [P.equivRing_x]
      exact P.lift_X w hmap
  ·
    intro s
    obtain ⟨p, N, hp⟩ := P.exists_mul_aeval_x_g_pow_eq_aeval_x s
    refine ⟨p, N, fun τ => ?_⟩
    have := congrArg τ hp
    rw [map_mul, map_pow, hev, hev] at this
    exact this
end S_Algebra_IsStandardEtale_exists_forall_algHom_eval_map_eval_eq_zero_and_ext_and_surj_and_repr_of_mvPolynomial
end FermatProofs
end
section

set_option autoImplicit false

open Polynomial

theorem Algebra.IsStandardEtale.exists_forall_algHom_eval_map_eval_eq_zero_and_ext_and_surj_and_repr_of_mvPolynomial
    (k : Type) [Field k] {n : ℕ} (A : Type) [CommRing A] [Algebra k A] [Algebra (MvPolynomial (Fin n) k) A]
    [IsScalarTower k (MvPolynomial (Fin n) k) A] [Algebra.IsStandardEtale (MvPolynomial (Fin n) k) A] :
    ∃ (x : A) (F G : Polynomial (MvPolynomial (Fin n) k)),
      (∀ τ : A →ₐ[k] k,
        (F.map (MvPolynomial.eval fun i : Fin n => τ (algebraMap (MvPolynomial (Fin n) k) A (MvPolynomial.X i)))).eval (τ x) = 0 ∧
        (G.map (MvPolynomial.eval fun i : Fin n => τ (algebraMap (MvPolynomial (Fin n) k) A (MvPolynomial.X i)))).eval (τ x) ≠ 0 ∧
        ((Polynomial.derivative F).map (MvPolynomial.eval fun i : Fin n => τ (algebraMap (MvPolynomial (Fin n) k) A (MvPolynomial.X i)))).eval (τ x) ≠ 0) ∧
      (∀ τ τ' : A →ₐ[k] k,
        (∀ i : Fin n, τ (algebraMap (MvPolynomial (Fin n) k) A (MvPolynomial.X i)) =
          τ' (algebraMap (MvPolynomial (Fin n) k) A (MvPolynomial.X i))) → τ x = τ' x → τ = τ') ∧
      (∀ (z : Fin n → k) (w : k), (F.map (MvPolynomial.eval z)).eval w = 0 → (G.map (MvPolynomial.eval z)).eval w ≠ 0 →
        ∃ τ : A →ₐ[k] k, (∀ i : Fin n, τ (algebraMap (MvPolynomial (Fin n) k) A (MvPolynomial.X i)) = z i) ∧ τ x = w) ∧
      (∀ s : A, ∃ (h : Polynomial (MvPolynomial (Fin n) k)) (N : ℕ), ∀ τ : A →ₐ[k] k,
        τ s * ((G.map (MvPolynomial.eval fun i : Fin n => τ (algebraMap (MvPolynomial (Fin n) k) A (MvPolynomial.X i)))).eval (τ x)) ^ N =
          (h.map (MvPolynomial.eval fun i : Fin n => τ (algebraMap (MvPolynomial (Fin n) k) A (MvPolynomial.X i)))).eval (τ x)) := by p2m_exact_reverting @_root_.FermatProofs.S_Algebra_IsStandardEtale_exists_forall_algHom_eval_map_eval_eq_zero_and_ext_and_surj_and_repr_of_mvPolynomial.solution
end
section
namespace FermatProofs.S_Complex_exists_differentiableOn_forall_eval_map_eval_eq_zero_iff_eq_of_derivative_ne_zero_pi

set_option autoImplicit false

open Topology Polynomial Filter

theorem solution
    {n : ℕ} (F : Polynomial (MvPolynomial (Fin n) ℂ)) (z₀ : Fin n → ℂ) (w₀ : ℂ)
    (h₀ : (F.map (MvPolynomial.eval z₀)).eval w₀ = 0)
    (hd : ((Polynomial.derivative F).map (MvPolynomial.eval z₀)).eval w₀ ≠ 0) :
    ∃ (r ρ : ℝ) (φ : (Fin n → ℂ) → ℂ), 0 < r ∧ 0 < ρ ∧ φ z₀ = w₀ ∧
      DifferentiableOn ℂ φ (Metric.ball z₀ r) ∧ ContDiffOn ℂ ⊤ φ (Metric.ball z₀ r) ∧
      (∀ z ∈ Metric.ball z₀ r, φ z ∈ Metric.ball w₀ ρ ∧ (F.map (MvPolynomial.eval z)).eval (φ z) = 0) ∧
      (∀ z ∈ Metric.ball z₀ r, ∀ w ∈ Metric.ball w₀ ρ, (F.map (MvPolynomial.eval z)).eval w = 0 → w = φ z) := by
  classical

  have hev : ∀ a : MvPolynomial (Fin n) ℂ, ContDiff ℂ ⊤ (fun z : Fin n → ℂ => MvPolynomial.eval z a) :=
    fun a => (AnalyticOnNhd.eval_mvPolynomial a).contDiff
  have hsm : ∀ q : Polynomial (MvPolynomial (Fin n) ℂ),
      ContDiff ℂ ⊤ (fun p : (Fin n → ℂ) × ℂ => (q.map (MvPolynomial.eval p.1)).eval p.2) := by
    intro q
    induction q using Polynomial.induction_on' with
    | add p q hp hq =>
      have : (fun v : (Fin n → ℂ) × ℂ => ((p + q).map (MvPolynomial.eval v.1)).eval v.2) =
          (fun v : (Fin n → ℂ) × ℂ => (p.map (MvPolynomial.eval v.1)).eval v.2) +
            fun v : (Fin n → ℂ) × ℂ => (q.map (MvPolynomial.eval v.1)).eval v.2 := by
        funext v; simp [Polynomial.map_add]
      rw [this]; exact hp.add hq
    | monomial m a =>
      have : (fun v : (Fin n → ℂ) × ℂ => ((monomial m a).map (MvPolynomial.eval v.1)).eval v.2) =
          fun v : (Fin n → ℂ) × ℂ => MvPolynomial.eval v.1 a * v.2 ^ m := by
        funext v
        rw [Polynomial.map_monomial, ← C_mul_X_pow_eq_monomial, eval_mul, eval_pow, eval_C, eval_X]
      rw [this]
      exact ((hev a).comp contDiff_fst).mul (contDiff_snd.pow m)
  set f : (Fin n → ℂ) × ℂ → ℂ := fun p => (F.map (MvPolynomial.eval p.1)).eval p.2 with hf
  have hcd : ContDiffAt ℂ ⊤ f (z₀, w₀) := (hsm F).contDiffAt
  have f00 : f (z₀, w₀) = 0 := h₀

  set c : ℂ := ((Polynomial.derivative F).map (MvPolynomial.eval z₀)).eval w₀ with hc
  have hderw : HasDerivAt (fun w : ℂ => f (z₀, w)) c w₀ := by
    have h := (F.map (MvPolynomial.eval z₀)).hasDerivAt w₀
    rw [derivative_map] at h
    exact h
  have hcomp : HasFDerivAt (fun w : ℂ => f (z₀, w))
      ((fderiv ℂ f (z₀, w₀)).comp (ContinuousLinearMap.inr ℂ (Fin n → ℂ) ℂ)) w₀ :=
    (hcd.differentiableAt (by simp)).hasFDerivAt.comp w₀ (hasFDerivAt_prodMk_right z₀ w₀)
  have heq : (fderiv ℂ f (z₀, w₀)).comp (ContinuousLinearMap.inr ℂ (Fin n → ℂ) ℂ) =
      ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c := hcomp.unique hderw.hasFDerivAt
  have hinv : ((fderiv ℂ f (z₀, w₀)).comp (ContinuousLinearMap.inr ℂ (Fin n → ℂ) ℂ)).IsInvertible := by
    rw [heq]
    refine ContinuousLinearMap.IsInvertible.of_inverse (g := ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c⁻¹) ?_ ?_
    · ext; simp [hd]
    · ext; simp [hd]

  have htop : (⊤ : WithTop ℕ∞) ≠ 0 := by simp
  set ψ : (Fin n → ℂ) → ℂ := hcd.implicitFunction htop hinv with hψ
  have hψ0 : ψ z₀ = w₀ := hcd.implicitFunction_apply_self htop hinv
  have hzero : ∀ᶠ z in 𝓝 z₀, f (z, ψ z) = f (z₀, w₀) := hcd.eventually_apply_implicitFunction htop hinv
  have huniq : ∀ᶠ v in 𝓝 (z₀, w₀), f v = f (z₀, w₀) ↔ ψ v.1 = v.2 :=
    hcd.eventually_apply_eq_iff_implicitFunction htop hinv
  have hψcd : ContDiffAt ℂ ⊤ ψ z₀ := hcd.contDiffAt_implicitFunction htop hinv
  obtain ⟨U, hU, hψU⟩ := hψcd.contDiffOn (m := ⊤) le_rfl (by simp)
  have hdiffU : DifferentiableOn ℂ ψ U := hψU.differentiableOn (by simp)
  have hψcont : ContinuousAt ψ z₀ := hψcd.continuousAt

  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.1 huniq
  have hball : ∀ᶠ z in 𝓝 z₀, ψ z ∈ Metric.ball w₀ ε := by
    have : Metric.ball w₀ ε ∈ 𝓝 (ψ z₀) := by rw [hψ0]; exact Metric.ball_mem_nhds _ hε
    exact hψcont.preimage_mem_nhds this
  have hall : ∀ᶠ z in 𝓝 z₀, z ∈ U ∧ f (z, ψ z) = f (z₀, w₀) ∧ ψ z ∈ Metric.ball w₀ ε ∧ z ∈ Metric.ball z₀ ε :=
    (show ∀ᶠ z in 𝓝 z₀, z ∈ U from hU).and (hzero.and (hball.and (Metric.ball_mem_nhds z₀ hε)))
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.1 hall
  refine ⟨r, ε, ψ, hr, hε, hψ0, hdiffU.mono (fun z hz => (hrsub hz).1), hψU.mono (fun z hz => (hrsub hz).1), ?_, ?_⟩
  · intro z hz
    obtain ⟨-, h1, h2, -⟩ := hrsub hz
    rw [f00] at h1
    exact ⟨h2, h1⟩
  · intro z hz w hw hw'
    obtain ⟨-, -, -, h4⟩ := hrsub hz
    have hv : (z, w) ∈ Metric.ball (z₀, w₀) ε := by
      rw [← ball_prod_same]; exact ⟨h4, hw⟩
    have h5 := hεsub hv
    simp only [Set.mem_setOf_eq] at h5
    rw [f00] at h5
    exact (h5.1 hw').symm
end S_Complex_exists_differentiableOn_forall_eval_map_eval_eq_zero_iff_eq_of_derivative_ne_zero_pi
end FermatProofs
end
section

set_option autoImplicit false

open Topology Polynomial

theorem Complex.exists_differentiableOn_forall_eval_map_eval_eq_zero_iff_eq_of_derivative_ne_zero_pi
    {n : ℕ} (F : Polynomial (MvPolynomial (Fin n) ℂ)) (z₀ : Fin n → ℂ) (w₀ : ℂ)
    (h₀ : (F.map (MvPolynomial.eval z₀)).eval w₀ = 0)
    (hd : ((Polynomial.derivative F).map (MvPolynomial.eval z₀)).eval w₀ ≠ 0) :
    ∃ (r ρ : ℝ) (φ : (Fin n → ℂ) → ℂ), 0 < r ∧ 0 < ρ ∧ φ z₀ = w₀ ∧
      DifferentiableOn ℂ φ (Metric.ball z₀ r) ∧ ContDiffOn ℂ ⊤ φ (Metric.ball z₀ r) ∧
      (∀ z ∈ Metric.ball z₀ r, φ z ∈ Metric.ball w₀ ρ ∧ (F.map (MvPolynomial.eval z)).eval (φ z) = 0) ∧
      (∀ z ∈ Metric.ball z₀ r, ∀ w ∈ Metric.ball w₀ ρ, (F.map (MvPolynomial.eval z)).eval w = 0 → w = φ z) := by p2m_exact_reverting @_root_.FermatProofs.S_Complex_exists_differentiableOn_forall_eval_map_eval_eq_zero_iff_eq_of_derivative_ne_zero_pi.solution
end
section
namespace FermatProofs.S_Algebra_exists_bijOn_eval_differentiableOn_pi_of_smooth_of_kaehlerDifferential

set_option autoImplicit false

open Topology
open Polynomial

namespace K1Aux

theorem contDiff_eval {n : ℕ} (a : MvPolynomial (Fin n) ℂ) : ContDiff ℂ ⊤ (fun z : Fin n → ℂ => MvPolynomial.eval z a) :=
  (AnalyticOnNhd.eval_mvPolynomial a).contDiff

theorem contDiff_mapEval {n : ℕ} (q : Polynomial (MvPolynomial (Fin n) ℂ)) :
    ContDiff ℂ ⊤ (fun p : (Fin n → ℂ) × ℂ => (q.map (MvPolynomial.eval p.1)).eval p.2) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    have : (fun v : (Fin n → ℂ) × ℂ => ((p + q).map (MvPolynomial.eval v.1)).eval v.2) =
        (fun v : (Fin n → ℂ) × ℂ => (p.map (MvPolynomial.eval v.1)).eval v.2) +
          fun v : (Fin n → ℂ) × ℂ => (q.map (MvPolynomial.eval v.1)).eval v.2 := by
      funext v; simp [Polynomial.map_add]
    rw [this]; exact hp.add hq
  | monomial m a =>
    have : (fun v : (Fin n → ℂ) × ℂ => ((monomial m a).map (MvPolynomial.eval v.1)).eval v.2) =
        fun v : (Fin n → ℂ) × ℂ => MvPolynomial.eval v.1 a * v.2 ^ m := by
      funext v
      rw [Polynomial.map_monomial, ← C_mul_X_pow_eq_monomial, eval_mul, eval_pow, eval_C, eval_X]
    rw [this]
    exact ((contDiff_eval a).comp contDiff_fst).mul (contDiff_snd.pow m)

theorem differentiableOn_mapEval_comp {n : ℕ} (q : Polynomial (MvPolynomial (Fin n) ℂ)) {φ : (Fin n → ℂ) → ℂ}
    {U : Set (Fin n → ℂ)} (hφ : DifferentiableOn ℂ φ U) :
    DifferentiableOn ℂ (fun z => (q.map (MvPolynomial.eval z)).eval (φ z)) U := by
  have h1 : Differentiable ℂ (fun p : (Fin n → ℂ) × ℂ => (q.map (MvPolynomial.eval p.1)).eval p.2) :=
    (contDiff_mapEval q).differentiable (by simp)
  exact h1.comp_differentiableOn (differentiableOn_id.prodMk hφ)

end K1Aux

theorem solution
    (S : Type) [CommRing S] [IsDomain S] [Algebra ℂ S] [Algebra.FiniteType ℂ S] (hsm : Algebra.Smooth ℂ S)
    {n : ℕ} (hrank : Module.rank S (KaehlerDifferential ℂ S) = n)
    (σ₀ : S →ₐ[ℂ] ℂ) (t : Fin n → S)
    (hdt : (RingHom.ker σ₀.toRingHom) • (⊤ : Submodule S (KaehlerDifferential ℂ S)) ⊔
        Submodule.span S (Set.range fun i : Fin n => KaehlerDifferential.D ℂ S (t i)) = ⊤) :
    ∃ (r : ℝ) (𝒰 : Set (S →ₐ[ℂ] ℂ)), 0 < r ∧ σ₀ ∈ 𝒰 ∧
      Set.BijOn (fun σ : S →ₐ[ℂ] ℂ => fun i : Fin n => σ (t i)) 𝒰
        (Metric.ball (fun i : Fin n => σ₀ (t i)) r) ∧
      (∀ s : S, ∃ F : (Fin n → ℂ) → ℂ,
        DifferentiableOn ℂ F (Metric.ball (fun i : Fin n => σ₀ (t i)) r) ∧
        ∀ σ ∈ 𝒰, σ s = F (fun i : Fin n => σ (t i))) ∧

      (∀ σ ∈ 𝒰, ∃ (fs : Finset S) (ε : ℝ), 0 < ε ∧
        ∀ σ' : S →ₐ[ℂ] ℂ, (∀ s ∈ fs, ‖σ' s - σ s‖ < ε) → σ' ∈ 𝒰) := by
  classical

  obtain ⟨g, hg, hSE⟩ := Algebra.exists_isStandardEtale_mvPolynomial_localizationAway_of_smooth_of_kaehlerDifferential S hsm hrank σ₀ t hdt
  letI instA : Algebra (MvPolynomial (Fin n) ℂ) (Localization.Away g) :=
    ((algebraMap S (Localization.Away g)).comp (MvPolynomial.aeval t).toRingHom).toAlgebra
  haveI : Algebra.IsStandardEtale (MvPolynomial (Fin n) ℂ) (Localization.Away g) := hSE
  have halg : ∀ p : MvPolynomial (Fin n) ℂ, algebraMap (MvPolynomial (Fin n) ℂ) (Localization.Away g) p =
      algebraMap S (Localization.Away g) (MvPolynomial.aeval t p) := fun p => rfl
  haveI : IsScalarTower ℂ (MvPolynomial (Fin n) ℂ) (Localization.Away g) := by
    refine IsScalarTower.of_algebraMap_eq fun c => ?_
    rw [halg, MvPolynomial.algebraMap_eq, MvPolynomial.aeval_C, ← IsScalarTower.algebraMap_apply]

  obtain ⟨x, F, G, hpt, hinjc, hsurjc, hrepr⟩ := Algebra.IsStandardEtale.exists_forall_algHom_eval_map_eval_eq_zero_and_ext_and_surj_and_repr_of_mvPolynomial ℂ (n := n) (Localization.Away g)
  have hXt : ∀ i : Fin n, algebraMap (MvPolynomial (Fin n) ℂ) (Localization.Away g) (MvPolynomial.X i) =
      algebraMap S (Localization.Away g) (t i) := by
    intro i; rw [halg, MvPolynomial.aeval_X]
  simp only [hXt] at hpt hinjc hsurjc hrepr

  let ι : S →ₐ[ℂ] (Localization.Away g) := IsScalarTower.toAlgHom ℂ S (Localization.Away g)
  have hι : ∀ s : S, ι s = algebraMap S (Localization.Away g) s := fun s => rfl
  have hunit : ∀ (σ : S →ₐ[ℂ] ℂ), σ g ≠ 0 → ∀ y : Submonoid.powers g, IsUnit (σ y) := by
    rintro σ hσ ⟨y, m, rfl⟩
    rw [map_pow]; exact (isUnit_iff_ne_zero.2 hσ).pow m
  let L : ∀ (σ : S →ₐ[ℂ] ℂ), σ g ≠ 0 → ((Localization.Away g) →ₐ[ℂ] ℂ) := fun σ hσ =>
    IsLocalization.liftAlgHom (M := Submonoid.powers g) (f := σ) (hunit σ hσ)
  have hL : ∀ (σ : S →ₐ[ℂ] ℂ) (hσ : σ g ≠ 0) (s : S), L σ hσ (algebraMap S (Localization.Away g) s) = σ s := fun σ hσ s => by
    show IsLocalization.liftAlgHom _ _ = _
    rw [IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]; rfl
  have hLcomp : ∀ (σ : S →ₐ[ℂ] ℂ) (hσ : σ g ≠ 0), (L σ hσ).comp ι = σ := fun σ hσ =>
    AlgHom.ext fun s => hL σ hσ s
  have hτg : ∀ τ : (Localization.Away g) →ₐ[ℂ] ℂ, (τ.comp ι) g ≠ 0 := by
    intro τ
    show τ (algebraMap S (Localization.Away g) g) ≠ 0
    exact ((IsLocalization.Away.algebraMap_isUnit g).map τ).ne_zero
  have hcompL : ∀ τ : (Localization.Away g) →ₐ[ℂ] ℂ, L (τ.comp ι) (hτg τ) = τ := by
    intro τ
    apply AlgHom.coe_ringHom_injective
    refine IsLocalization.ringHom_ext (Submonoid.powers g) ?_
    ext s
    exact hL (τ.comp ι) (hτg τ) s

  obtain ⟨⟨a, ⟨gm, m, rfl⟩⟩, hax⟩ := IsLocalization.surj (Submonoid.powers g) x
  have hxval : ∀ τ : (Localization.Away g) →ₐ[ℂ] ℂ, τ x = (τ.comp ι) a / ((τ.comp ι) g) ^ m := by
    intro τ
    have h1 := congrArg τ hax
    rw [map_mul, map_pow (algebraMap S (Localization.Away g)), map_pow] at h1
    rw [eq_div_iff (pow_ne_zero _ (hτg τ))]
    exact h1

  have hcoord : ∀ τ : (Localization.Away g) →ₐ[ℂ] ℂ, (fun i : Fin n => τ (algebraMap S (Localization.Away g) (t i))) =
      fun i : Fin n => (τ.comp ι) (t i) := fun τ => rfl

  let τ₀ : (Localization.Away g) →ₐ[ℂ] ℂ := L σ₀ hg
  have hτ₀ : ∀ s : S, τ₀ (algebraMap S (Localization.Away g) s) = σ₀ s := hL σ₀ hg
  obtain ⟨hF0, hG0, hD0⟩ := hpt τ₀
  simp only [hτ₀] at hF0 hG0 hD0

  obtain ⟨r, ρ, φ, hr, hρ, hφ0, hφd, -, hφF, hφuniq⟩ :=
    Complex.exists_differentiableOn_forall_eval_map_eval_eq_zero_iff_eq_of_derivative_ne_zero_pi F (fun i : Fin n => σ₀ (t i)) (τ₀ x) hF0 hD0

  have hGcont : ContinuousAt (fun z : Fin n → ℂ => (G.map (MvPolynomial.eval z)).eval (φ z)) (fun i : Fin n => σ₀ (t i)) := by
    have hφc : ContinuousAt φ (fun i : Fin n => σ₀ (t i)) := (hφd.differentiableAt (Metric.ball_mem_nhds _ hr)).continuousAt
    exact ((K1Aux.contDiff_mapEval G).continuous.continuousAt).comp (continuousAt_id.prodMk hφc)
  have hGnbhd : ∀ᶠ z in 𝓝 (fun i : Fin n => σ₀ (t i)), (G.map (MvPolynomial.eval z)).eval (φ z) ≠ 0 := by
    refine hGcont.eventually_ne ?_
    rw [hφ0]; exact hG0
  obtain ⟨r₁, hr₁, hr₁sub⟩ := Metric.mem_nhds_iff.1 hGnbhd
  set r' := min r r₁ with hr'
  have hr'pos : 0 < r' := lt_min hr hr₁
  have hb1 : ∀ z ∈ Metric.ball (fun i : Fin n => σ₀ (t i)) r', z ∈ Metric.ball (fun i : Fin n => σ₀ (t i)) r := fun z hz =>
    Metric.ball_subset_ball (min_le_left _ _) hz
  have hb2 : ∀ z ∈ Metric.ball (fun i : Fin n => σ₀ (t i)) r', (G.map (MvPolynomial.eval z)).eval (φ z) ≠ 0 := fun z hz =>
    hr₁sub (Metric.ball_subset_ball (min_le_right _ _) hz)

  set 𝒱 : Set ((Localization.Away g) →ₐ[ℂ] ℂ) :=
    {τ | (fun i : Fin n => τ (algebraMap S (Localization.Away g) (t i))) ∈ Metric.ball (fun i : Fin n => σ₀ (t i)) r' ∧
      τ x ∈ Metric.ball (τ₀ x) ρ} with h𝒱
  set 𝒰 : Set (S →ₐ[ℂ] ℂ) := (fun τ : (Localization.Away g) →ₐ[ℂ] ℂ => τ.comp ι) '' 𝒱 with h𝒰

  have hφτ : ∀ τ ∈ 𝒱, τ x = φ (fun i : Fin n => τ (algebraMap S (Localization.Away g) (t i))) := by
    intro τ hτ
    exact hφuniq _ (hb1 _ hτ.1) _ hτ.2 (hpt τ).1
  refine ⟨r', 𝒰, hr'pos, ?_, ?_, ?_, ?_⟩
  ·
    refine ⟨τ₀, ⟨?_, ?_⟩, hLcomp σ₀ hg⟩
    · simp only [hτ₀]; exact Metric.mem_ball_self hr'pos
    · exact Metric.mem_ball_self hρ
  ·
    refine ⟨?_, ?_, ?_⟩
    · rintro σ ⟨τ, hτ, rfl⟩
      exact hτ.1
    · rintro σ ⟨τ, hτ, rfl⟩ σ' ⟨τ', hτ', rfl⟩ heq
      change (fun i : Fin n => τ (ι (t i))) = fun i : Fin n => τ' (ι (t i)) at heq
      have hx' : τ x = τ' x := by
        rw [hφτ τ hτ, hφτ τ' hτ']
        exact congrArg φ heq
      rw [hinjc τ τ' (fun i => congrFun heq i) hx']
    · intro z hz
      obtain ⟨hw, hFz⟩ := hφF z (hb1 z hz)
      obtain ⟨τ, hτt, hτx⟩ := hsurjc z (φ z) hFz (hb2 z hz)
      have hzt : (fun i : Fin n => τ (algebraMap S (Localization.Away g) (t i))) = z := funext hτt
      refine ⟨τ.comp ι, ⟨τ, ⟨?_, ?_⟩, rfl⟩, ?_⟩
      · rw [hzt]; exact hz
      · rw [hτx]; exact hw
      · exact hzt
  ·
    intro s
    obtain ⟨h, k, hk⟩ := hrepr (algebraMap S (Localization.Away g) s)
    refine ⟨fun z => (h.map (MvPolynomial.eval z)).eval (φ z) / ((G.map (MvPolynomial.eval z)).eval (φ z)) ^ k, ?_, ?_⟩
    · have hφ' : DifferentiableOn ℂ φ (Metric.ball (fun i : Fin n => σ₀ (t i)) r') := hφd.mono fun z hz => hb1 z hz
      have hden : DifferentiableOn ℂ (fun z : Fin n → ℂ => ((G.map (MvPolynomial.eval z)).eval (φ z)) ^ k)
          (Metric.ball (fun i : Fin n => σ₀ (t i)) r') := by
        have := (K1Aux.differentiableOn_mapEval_comp G hφ').pow k
        simpa only [Pi.pow_def] using this
      have hfun : (fun z : Fin n → ℂ => (h.map (MvPolynomial.eval z)).eval (φ z) / ((G.map (MvPolynomial.eval z)).eval (φ z)) ^ k) =
          fun z => (h.map (MvPolynomial.eval z)).eval (φ z) * (((G.map (MvPolynomial.eval z)).eval (φ z)) ^ k)⁻¹ := by
        funext z; rw [div_eq_mul_inv]
      rw [hfun]
      exact (K1Aux.differentiableOn_mapEval_comp h hφ').mul (hden.inv fun z hz => pow_ne_zero _ (hb2 z hz))
    · rintro σ ⟨τ, hτ, rfl⟩
      show τ (algebraMap S (Localization.Away g) s) =
        (h.map (MvPolynomial.eval (fun i : Fin n => τ (algebraMap S (Localization.Away g) (t i))))).eval
            (φ (fun i : Fin n => τ (algebraMap S (Localization.Away g) (t i)))) /
          ((G.map (MvPolynomial.eval (fun i : Fin n => τ (algebraMap S (Localization.Away g) (t i))))).eval
            (φ (fun i : Fin n => τ (algebraMap S (Localization.Away g) (t i))))) ^ k
      rw [← hφτ τ hτ, eq_div_iff (pow_ne_zero _ ?_)]
      · exact hk τ
      · rw [hφτ τ hτ]; exact hb2 _ hτ.1
  ·
    rintro σ ⟨τ, hτ, rfl⟩
    set V : Set (ℂ × (Fin n → ℂ) × ℂ) :=
      {p | p.1 ≠ 0 ∧ p.2.1 ∈ Metric.ball (fun i : Fin n => σ₀ (t i)) r' ∧ p.2.2 / p.1 ^ m ∈ Metric.ball (τ₀ x) ρ} with hV
    have hVopen : IsOpen V := by
      have h1 : IsOpen {p : ℂ × (Fin n → ℂ) × ℂ | p.1 ≠ 0} := isOpen_ne_fun continuous_fst continuous_const
      have hc : ContinuousOn (fun p : ℂ × (Fin n → ℂ) × ℂ => p.2.2 / p.1 ^ m) {p : ℂ × (Fin n → ℂ) × ℂ | p.1 ≠ 0} :=
        (continuous_snd.comp continuous_snd).continuousOn.div ((continuous_fst.pow m).continuousOn)
          fun p hp => pow_ne_zero _ hp
      have h3 : IsOpen {p : ℂ × (Fin n → ℂ) × ℂ | p.1 ≠ 0 ∧ p.2.2 / p.1 ^ m ∈ Metric.ball (τ₀ x) ρ} :=
        hc.isOpen_inter_preimage h1 Metric.isOpen_ball
      have h2 : IsOpen {p : ℂ × (Fin n → ℂ) × ℂ | p.2.1 ∈ Metric.ball (fun i : Fin n => σ₀ (t i)) r'} :=
        Metric.isOpen_ball.preimage (continuous_fst.comp continuous_snd)
      have : V = {p : ℂ × (Fin n → ℂ) × ℂ | p.1 ≠ 0 ∧ p.2.2 / p.1 ^ m ∈ Metric.ball (τ₀ x) ρ} ∩
          {p | p.2.1 ∈ Metric.ball (fun i : Fin n => σ₀ (t i)) r'} := by
        ext p; simp only [hV, Set.mem_setOf_eq, Set.mem_inter_iff]; tauto
      rw [this]; exact h3.inter h2
    have hPV : ((τ.comp ι) g, (fun i : Fin n => (τ.comp ι) (t i)), (τ.comp ι) a) ∈ V := by
      refine ⟨hτg τ, ?_, ?_⟩
      · exact hτ.1
      · show (τ.comp ι) a / (τ.comp ι) g ^ m ∈ _
        rw [← hxval τ]; exact hτ.2
    obtain ⟨ε, hε, hεsub⟩ := Metric.isOpen_iff.1 hVopen _ hPV
    refine ⟨insert g (insert a (Finset.univ.image t)), ε, hε, fun σ' hσ' => ?_⟩
    have hg' := hσ' g (by simp)
    have ha' := hσ' a (by simp)
    have ht' : ∀ i : Fin n, ‖σ' (t i) - (τ.comp ι) (t i)‖ < ε := fun i => hσ' (t i) (by simp)
    have hmem : (σ' g, (fun i : Fin n => σ' (t i)), σ' a) ∈ V := by
      apply hεsub
      rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff]
      refine ⟨by rwa [dist_eq_norm], ?_, by rwa [dist_eq_norm]⟩
      rw [dist_pi_lt_iff hε]
      intro i; rw [dist_eq_norm]; exact ht' i
    obtain ⟨hg0, ht0, ha0⟩ := hmem
    dsimp only at hg0 ht0 ha0
    refine ⟨L σ' hg0, ⟨?_, ?_⟩, hLcomp σ' hg0⟩
    · simp only [hL σ' hg0]; exact ht0
    · rw [hxval (L σ' hg0), hLcomp σ' hg0]; exact ha0
end S_Algebra_exists_bijOn_eval_differentiableOn_pi_of_smooth_of_kaehlerDifferential
end FermatProofs
end
section

set_option autoImplicit false

open Topology

theorem Algebra.exists_bijOn_eval_differentiableOn_pi_of_smooth_of_kaehlerDifferential
    (S : Type) [CommRing S] [IsDomain S] [Algebra ℂ S] [Algebra.FiniteType ℂ S] (hsm : Algebra.Smooth ℂ S)
    {n : ℕ} (hrank : Module.rank S (KaehlerDifferential ℂ S) = n)
    (σ₀ : S →ₐ[ℂ] ℂ) (t : Fin n → S)
    (hdt : (RingHom.ker σ₀.toRingHom) • (⊤ : Submodule S (KaehlerDifferential ℂ S)) ⊔
        Submodule.span S (Set.range fun i : Fin n => KaehlerDifferential.D ℂ S (t i)) = ⊤) :
    ∃ (r : ℝ) (𝒰 : Set (S →ₐ[ℂ] ℂ)), 0 < r ∧ σ₀ ∈ 𝒰 ∧
      Set.BijOn (fun σ : S →ₐ[ℂ] ℂ => fun i : Fin n => σ (t i)) 𝒰
        (Metric.ball (fun i : Fin n => σ₀ (t i)) r) ∧
      (∀ s : S, ∃ F : (Fin n → ℂ) → ℂ,
        DifferentiableOn ℂ F (Metric.ball (fun i : Fin n => σ₀ (t i)) r) ∧
        ∀ σ ∈ 𝒰, σ s = F (fun i : Fin n => σ (t i))) ∧

      (∀ σ ∈ 𝒰, ∃ (fs : Finset S) (ε : ℝ), 0 < ε ∧
        ∀ σ' : S →ₐ[ℂ] ℂ, (∀ s ∈ fs, ‖σ' s - σ s‖ < ε) → σ' ∈ 𝒰) := by p2m_exact_reverting @_root_.FermatProofs.S_Algebra_exists_bijOn_eval_differentiableOn_pi_of_smooth_of_kaehlerDifferential.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_SmoothOfRelativeDimension_exists_isAffineOpen_smooth_rank_eq_etaleCoordinates_of_point
attribute [-simp] RegularLocalRingQuotientAscent.dualNumberFst_apply

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

namespace AffEtaleN

theorem exists_notMem_isDomain_away
    {R Rp : Type*} [CommRing R] [CommRing Rp] [Algebra R Rp] [IsNoetherianRing R] [IsReduced R]
    (P : Ideal R) [P.IsPrime] [IsLocalization.AtPrime Rp P] [IsDomain Rp] :
    ∃ f : R, f ∉ P ∧ ∀ (Rf : Type*) [CommRing Rf] [Algebra R Rf] [IsLocalization.Away f Rf],
      IsDomain Rf := by
  classical
  set Q₀ : Ideal R := RingHom.ker (algebraMap R Rp) with hQ₀def
  have hQ₀prime : Q₀.IsPrime := RingHom.ker_isPrime _

  have hle : ∀ q : Ideal R, q.IsPrime → q ≤ P → Q₀ ≤ q := by
    intro q hq hqP r hr
    obtain ⟨⟨s, hs⟩, hsr⟩ := (IsLocalization.map_eq_zero_iff P.primeCompl Rp r).mp hr
    have : s * r ∈ q := by simp [hsr]
    exact (hq.mem_or_mem this).resolve_left (fun h ↦ hs (hqP h))
  have hQ₀P : Q₀ ≤ P := hle P ‹_› le_rfl

  have hpick : ∀ q ∈ minimalPrimes R, q ≠ Q₀ → ∃ g : R, g ∈ q ∧ g ∉ P := by
    intro q hq hne
    by_contra hcon
    push Not at hcon
    have hqP : q ≤ P := fun g hg ↦ hcon g hg
    exact hne (le_antisymm (hq.2 ⟨hQ₀prime, bot_le⟩ (hle q hq.1.1 hqP)) (hle q hq.1.1 hqP))
  choose g hg using hpick
  let g' : Ideal R → R := fun q ↦ if h : q ∈ minimalPrimes R ∧ q ≠ Q₀ then g q h.1 h.2 else 1
  have hfin : (minimalPrimes R).Finite := minimalPrimes.finite_of_isNoetherianRing R
  let f : R := ∏ q ∈ hfin.toFinset, g' q
  have hfP : f ∉ P := by
    refine Finset.prod_induction g' (fun a ↦ a ∉ P) (fun a b ha hb hab ↦ ?_) ?_ ?_
    · exact (‹P.IsPrime›.mem_or_mem hab).elim ha hb
    · exact fun h1 ↦ ‹P.IsPrime›.ne_top ((Ideal.eq_top_iff_one P).mpr h1)
    · intro q hq
      by_cases h : q ∈ minimalPrimes R ∧ q ≠ Q₀
      · simp only [g', dif_pos h]; exact (hg q h.1 h.2).2
      · simp only [g', dif_neg h]
        exact fun h1 ↦ ‹P.IsPrime›.ne_top ((Ideal.eq_top_iff_one P).mpr h1)
  have hfq : ∀ q ∈ minimalPrimes R, q ≠ Q₀ → f ∈ q := by
    intro q hq hne
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem g' (hfin.mem_toFinset.mpr hq)
    change f = _ at hc
    rw [hc]
    refine q.mul_mem_right c ?_
    simp only [g', dif_pos (show q ∈ minimalPrimes R ∧ q ≠ Q₀ from ⟨hq, hne⟩)]
    exact (hg q hq hne).1

  have hfr : ∀ r ∈ Q₀, f * r = 0 := by
    intro r hr
    have hmem : f * r ∈ sInf (minimalPrimes R) := by
      refine Submodule.mem_sInf.mpr fun q hq ↦ ?_
      by_cases hne : q = Q₀
      · subst hne; exact Ideal.mul_mem_left _ f hr
      · exact Ideal.mul_mem_right r q (hfq q hq hne)
    have h0 : sInf (minimalPrimes R) = (⊥ : Ideal R) := by
      rw [minimalPrimes, Ideal.sInf_minimalPrimes]
      simpa [nilradical] using nilradical_eq_zero R
    rw [h0] at hmem
    simpa using hmem
  have hfQ₀ : f ∉ Q₀ := fun h ↦ hfP (hQ₀P h)
  refine ⟨f, hfP, fun Rf _ _ _ ↦ ?_⟩
  have hpowQ : ∀ (m : Submonoid.powers f) (r : R), (m : R) * r ∈ Q₀ → r ∈ Q₀ := by
    rintro ⟨m, ⟨k, rfl⟩⟩ r hmr
    rcases hQ₀prime.mem_or_mem hmr with h | h
    · exact absurd (hQ₀prime.mem_of_pow_mem k h) hfQ₀
    · exact h
  haveI : Nontrivial Rf := by
    refine ⟨⟨1, 0, fun h10 ↦ ?_⟩⟩
    obtain ⟨m, hm⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers f) Rf (1 : R)).mp
      (by simpa using h10)
    have : (1 : R) ∈ Q₀ := hpowQ m 1 (by simp [hm])
    exact hQ₀prime.ne_top ((Ideal.eq_top_iff_one _).mpr this)
  haveI : NoZeroDivisors Rf := by
    refine ⟨fun {a b} hab ↦ ?_⟩
    obtain ⟨ra, sa, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers f) a
    obtain ⟨rb, sb, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers f) b
    rw [← IsLocalization.mk'_mul, IsLocalization.mk'_eq_zero_iff] at hab
    obtain ⟨m, hm⟩ := hab
    have hab' : ra * rb ∈ Q₀ := hpowQ m _ (by simp [hm])
    rcases hQ₀prime.mem_or_mem hab' with h | h
    · left
      exact (IsLocalization.mk'_eq_zero_iff _ _).mpr ⟨⟨f, Submonoid.mem_powers f⟩, hfr ra h⟩
    · right
      exact (IsLocalization.mk'_eq_zero_iff _ _).mpr ⟨⟨f, Submonoid.mem_powers f⟩, hfr rb h⟩
  exact NoZeroDivisors.to_isDomain Rf

theorem isStandardSmoothOfRelativeDimension_basicOpen {k : Type} [Field k] (M : Scheme.{0})
    (πM : M ⟶ Spec (CommRingCat.of k)) (V : M.Opens)
    (hV : IsAffineOpen V) (e : V ≤ πM ⁻¹ᵁ ⊤) {n : ℕ}
    (hstd : (πM.appLE ⊤ V e).hom.IsStandardSmoothOfRelativeDimension n) (f : Γ(M, V)) :
    ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ πM.appLE ⊤ (M.basicOpen f) le_top).hom.IsStandardSmoothOfRelativeDimension n := by
  haveI : IsLocalization.Away f Γ(M, M.basicOpen f) := hV.isLocalization_basicOpen f
  have h1 := (RingHom.IsStandardSmoothOfRelativeDimension.algebraMap_isLocalizationAway
      (Rᵣ := Γ(M, M.basicOpen f)) f).comp hstd
  have h2 : (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom.IsStandardSmoothOfRelativeDimension 0 :=
    RingHom.IsStandardSmoothOfRelativeDimension.equiv
      (Scheme.ΓSpecIso (CommRingCat.of k)).symm.commRingCatIsoToRingEquiv
  have h3 := h1.comp h2
  have heq : ((algebraMap Γ(M, V) Γ(M, M.basicOpen f)).comp (πM.appLE ⊤ V e).hom).comp
      (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom =
      ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ πM.appLE ⊤ (M.basicOpen f) le_top).hom := by
    rw [RingHom.algebraMap_toAlgebra, ← CommRingCat.hom_comp, ← CommRingCat.hom_comp, Scheme.Hom.appLE_map]
  simpa [heq] using h3

section Points
variable {K : Type} [Field K] {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of K)) (U : X.Opens)

theorem appLE_congr_hom {X Y : Scheme.{0}} {p q : X ⟶ Y} (hpq : p = q) (U : Y.Opens) (V : X.Opens)
    (h : V ≤ p ⁻¹ᵁ U) (h' : V ≤ q ⁻¹ᵁ U) : p.appLE U V h = q.appLE U V h' := by subst hpq; rfl

def evalAlgHom (P : Spec (CommRingCat.of K) ⟶ X) (hP1 : P ≫ f = 𝟙 _) (hP : ⊤ ≤ P ⁻¹ᵁ U) :
    letI := f.sectionsAlgebra U
    Γ(X, U) →ₐ[K] K :=
  letI := f.sectionsAlgebra U
  { toRingHom := (P.appLE U ⊤ hP ≫ (Scheme.ΓSpecIso (CommRingCat.of K)).hom).hom
    commutes' := fun r => by
      change ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ f.appLE ⊤ U le_top ≫ P.appLE U ⊤ hP ≫
        (Scheme.ΓSpecIso (CommRingCat.of K)).hom).hom r = r
      have h1 : f.appLE ⊤ U le_top ≫ P.appLE U ⊤ hP = 𝟙 _ := by
        rw [Scheme.Hom.appLE_comp_appLE, appLE_congr_hom hP1 ⊤ ⊤ _ le_top]
        simp [Scheme.Hom.appLE]
      rw [← Category.assoc (f.appLE ⊤ U le_top), h1]
      simp }

theorem evalAlgHom_apply (P : Spec (CommRingCat.of K) ⟶ X) (hP1 : P ≫ f = 𝟙 _) (hP : ⊤ ≤ P ⁻¹ᵁ U)
    (s : Γ(X, U)) :
    evalAlgHom f U P hP1 hP s = (Scheme.ΓSpecIso (CommRingCat.of K)).hom ((P.appLE U ⊤ hP) s) := rfl

end Points

end AffEtaleN

open AffEtaleN in
theorem solution
    {k : Type} [Field k] (M : Scheme.{0}) (πM : M ⟶ Spec (CommRingCat.of k)) {n : ℕ}
    (hsm : SmoothOfRelativeDimension n πM)
    (σ : Spec (CommRingCat.of k) ⟶ M) (hσ : σ ≫ πM = 𝟙 _) :
    ∃ (U : M.Opens) (hU : IsAffineOpen U) (hσU : ⊤ ≤ σ ⁻¹ᵁ U),
      letI := πM.sectionsAlgebra U
      IsDomain Γ(M, U) ∧ Algebra.FiniteType k Γ(M, U) ∧ Algebra.Smooth k Γ(M, U) ∧
      Module.rank Γ(M, U) (KaehlerDifferential k Γ(M, U)) = n ∧
      ∃ (σ₀ : Γ(M, U) →ₐ[k] k) (t : Fin n → Γ(M, U)),
        (∀ s : Γ(M, U), σ₀ s = (Scheme.ΓSpecIso (CommRingCat.of k)).hom ((σ.appLE U ⊤ hσU) s)) ∧
        (∀ i : Fin n, σ₀ (t i) = 0) ∧
        (RingHom.ker σ₀.toRingHom) • (⊤ : Submodule Γ(M, U) (KaehlerDifferential k Γ(M, U))) ⊔
          Submodule.span Γ(M, U) (Set.range fun i : Fin n => KaehlerDifferential.D k Γ(M, U) (t i)) = ⊤ := by
  classical
  haveI := hsm
  haveI : Smooth πM := SmoothOfRelativeDimension.smooth n πM
  haveI : IsReduced M := AlgebraicGeometry.isReduced_of_smooth_of_field πM
  haveI : IsLocallyNoetherian M := LocallyOfFiniteType.isLocallyNoetherian πM

  set x : ↥M := σ.base (IsLocalRing.closedPoint k) with hxdef
  have hdomx : IsDomain (M.presheaf.stalk x) := by
    haveI := AlgebraicGeometry.Smooth.isRegularLocalRing_stalk (f := πM) x
    exact IsRegularLocalRing.isDomain _

  obtain ⟨U', hU', V, hV, hxV, e, hstd⟩ := hsm.exists_isStandardSmoothOfRelativeDimension x
  obtain rfl : U' = ⊤ := by
    refine eq_top_iff.mpr fun p _ ↦ ?_
    rw [Subsingleton.elim p (πM.base x)]
    exact e hxV

  letI : Algebra Γ(M, V) (M.presheaf.stalk x) := M.presheaf.algebra_section_stalk ⟨x, hxV⟩
  have hloc : IsLocalization.AtPrime (M.presheaf.stalk x) (hV.primeIdealOf ⟨x, hxV⟩).asIdeal :=
    hV.isLocalization_stalk ⟨x, hxV⟩
  haveI : IsNoetherianRing Γ(M, V) := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  obtain ⟨f, hfP, hdom⟩ := exists_notMem_isDomain_away (Rp := M.presheaf.stalk x)
    (hV.primeIdealOf ⟨x, hxV⟩).asIdeal
  have hxf : x ∈ M.basicOpen f := by
    rw [M.mem_basicOpen f x hxV]
    exact (IsLocalization.AtPrime.isUnit_to_map_iff (M.presheaf.stalk x)
      (hV.primeIdealOf ⟨x, hxV⟩).asIdeal f).mpr hfP
  haveI : IsLocalization.Away f Γ(M, M.basicOpen f) := hV.isLocalization_basicOpen f
  have hdomU : IsDomain Γ(M, M.basicOpen f) := hdom _
  have hσU : ⊤ ≤ σ ⁻¹ᵁ M.basicOpen f := by
    intro p _
    show σ.base p ∈ M.basicOpen f
    rw [Subsingleton.elim p (IsLocalRing.closedPoint k)]
    exact hxf

  letI inst : Algebra k Γ(M, M.basicOpen f) := πM.sectionsAlgebra (M.basicOpen f)
  have halg : algebraMap k Γ(M, M.basicOpen f) =
      ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ πM.appLE ⊤ (M.basicOpen f) le_top).hom := rfl
  have hφ : (algebraMap k Γ(M, M.basicOpen f)).IsStandardSmoothOfRelativeDimension n := by
    rw [halg]; exact isStandardSmoothOfRelativeDimension_basicOpen M πM V hV e hstd f
  haveI hss : Algebra.IsStandardSmoothOfRelativeDimension n k Γ(M, M.basicOpen f) :=
    (RingHom.isStandardSmoothOfRelativeDimension_algebraMap n).mp hφ
  haveI : Algebra.IsStandardSmooth k Γ(M, M.basicOpen f) :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth n
  haveI : IsDomain Γ(M, M.basicOpen f) := hdomU
  have hrank : Module.rank Γ(M, M.basicOpen f) (KaehlerDifferential k Γ(M, M.basicOpen f)) = n := by
    simpa using Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential
      (R := k) (S := Γ(M, M.basicOpen f)) n

  let σ₀ : Γ(M, M.basicOpen f) →ₐ[k] k := evalAlgHom πM (M.basicOpen f) σ hσ hσU

  obtain ⟨ι, τ, _, _, P, hP⟩ := hss.out
  letI := Fintype.ofFinite ι
  have hcard : Fintype.card ↥((Set.range P.map)ᶜ) = n := by
    have h1 := rank_eq_card_basis P.basisKaehler
    rw [hrank] at h1
    exact_mod_cast h1.symm
  let eι : ↥((Set.range P.map)ᶜ) ≃ Fin n := Fintype.equivFinOfCardEq hcard
  let t₀ : Fin n → Γ(M, M.basicOpen f) := fun i => P.val (eι.symm i)
  have hspan : Submodule.span Γ(M, M.basicOpen f)
      (Set.range fun i : Fin n => KaehlerDifferential.D k Γ(M, M.basicOpen f) (t₀ i)) = ⊤ := by
    have : (fun i : Fin n => KaehlerDifferential.D k Γ(M, M.basicOpen f) (t₀ i)) =
        ⇑(P.basisKaehler.reindex eι) := by
      funext i
      simp [t₀, Module.Basis.reindex_apply, Algebra.SubmersivePresentation.basisKaehler_apply]
    rw [this]
    exact (P.basisKaehler.reindex eι).span_eq
  let t : Fin n → Γ(M, M.basicOpen f) := fun i => t₀ i - algebraMap k _ (σ₀ (t₀ i))
  have hDt : ∀ i, KaehlerDifferential.D k Γ(M, M.basicOpen f) (t i) =
      KaehlerDifferential.D k Γ(M, M.basicOpen f) (t₀ i) := by
    intro i
    simp [t, map_sub, Derivation.map_algebraMap]
  refine ⟨M.basicOpen f, hV.basicOpen f, hσU, hdomU, inferInstance, inferInstance, hrank, σ₀, t,
    fun s => rfl, fun i => ?_, ?_⟩
  · simp [t, σ₀.commutes]
  · have : (fun i : Fin n => KaehlerDifferential.D k Γ(M, M.basicOpen f) (t i)) =
        fun i : Fin n => KaehlerDifferential.D k Γ(M, M.basicOpen f) (t₀ i) := funext hDt
    rw [this, hspan]
    simp
end
end S_AlgebraicGeometry_SmoothOfRelativeDimension_exists_isAffineOpen_smooth_rank_eq_etaleCoordinates_of_point
end FermatProofs
end
section
attribute [-simp] RegularLocalRingQuotientAscent.dualNumberFst_apply

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Opposite

theorem AlgebraicGeometry.SmoothOfRelativeDimension.exists_isAffineOpen_smooth_rank_eq_etaleCoordinates_of_point
    {k : Type} [Field k] (M : Scheme.{0}) (πM : M ⟶ Spec (CommRingCat.of k)) {n : ℕ}
    (hsm : SmoothOfRelativeDimension n πM)
    (σ : Spec (CommRingCat.of k) ⟶ M) (hσ : σ ≫ πM = 𝟙 _) :
    ∃ (U : M.Opens) (hU : IsAffineOpen U) (hσU : ⊤ ≤ σ ⁻¹ᵁ U),
      letI := πM.sectionsAlgebra U
      IsDomain Γ(M, U) ∧ Algebra.FiniteType k Γ(M, U) ∧ Algebra.Smooth k Γ(M, U) ∧
      Module.rank Γ(M, U) (KaehlerDifferential k Γ(M, U)) = n ∧
      ∃ (σ₀ : Γ(M, U) →ₐ[k] k) (t : Fin n → Γ(M, U)),
        (∀ s : Γ(M, U), σ₀ s = (Scheme.ΓSpecIso (CommRingCat.of k)).hom ((σ.appLE U ⊤ hσU) s)) ∧
        (∀ i : Fin n, σ₀ (t i) = 0) ∧
        (RingHom.ker σ₀.toRingHom) • (⊤ : Submodule Γ(M, U) (KaehlerDifferential k Γ(M, U))) ⊔
          Submodule.span Γ(M, U) (Set.range fun i : Fin n => KaehlerDifferential.D k Γ(M, U) (t i)) = ⊤ := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_SmoothOfRelativeDimension_exists_isAffineOpen_smooth_rank_eq_etaleCoordinates_of_point.solution
end
section
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_chart_differentiableOn_mul_of_smoothOfRelativeDimension
attribute [-simp] RegularLocalRingQuotientAscent.dualNumberFst_apply

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian Topology Opposite
open scoped TensorProduct

namespace HolomorphicGroupLawChart

theorem appLE_congr_hom {X Y : Scheme.{0}} {p q : X ⟶ Y} (hpq : p = q) (U : Y.Opens) (V : X.Opens)
    (h : V ≤ p ⁻¹ᵁ U) (h' : V ≤ q ⁻¹ᵁ U) : p.appLE U V h = q.appLE U V h' := by subst hpq; rfl

theorem val_congr {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of ℂ)}
    {P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f} (hPQ : P = Q) (U : X.Opens)
    (h : ⊤ ≤ P.1 ⁻¹ᵁ U) (h' : ⊤ ≤ Q.1 ⁻¹ᵁ U) (s : Γ(X, U)) :
    (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((P.1.appLE U ⊤ h) s) =
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((Q.1.appLE U ⊤ h') s) := by
  subst hPQ; rfl

section Points
variable {K : Type} [Field K] {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of K)) (U : X.Opens)

theorem appLE_comp_val (P : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) f) (hP : ⊤ ≤ P.1 ⁻¹ᵁ U) (s : Γ(X, U)) :
    (P.1.appLE U ⊤ hP ≫ (Scheme.ΓSpecIso (CommRingCat.of K)).hom).hom s =
      (Scheme.ΓSpecIso (CommRingCat.of K)).hom ((P.1.appLE U ⊤ hP) s) := by
  rfl

def evalAlgHom (P : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) f) (hP : ⊤ ≤ P.1 ⁻¹ᵁ U) :
    letI := f.sectionsAlgebra U
    Γ(X, U) →ₐ[K] K :=
  letI := f.sectionsAlgebra U
  { toRingHom := (P.1.appLE U ⊤ hP ≫ (Scheme.ΓSpecIso (CommRingCat.of K)).hom).hom
    commutes' := fun r => by
      change ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ f.appLE ⊤ U le_top ≫ P.1.appLE U ⊤ hP ≫
        (Scheme.ΓSpecIso (CommRingCat.of K)).hom).hom r = r
      have h1 : f.appLE ⊤ U le_top ≫ P.1.appLE U ⊤ hP = 𝟙 _ := by
        rw [Scheme.Hom.appLE_comp_appLE, appLE_congr_hom P.2 ⊤ ⊤ _ le_top]
        simp [Scheme.Hom.appLE]
      rw [← Category.assoc (f.appLE ⊤ U le_top), h1]
      simp }

theorem evalAlgHom_apply (P : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) f) (hP : ⊤ ≤ P.1 ⁻¹ᵁ U) (s : Γ(X, U)) :
    evalAlgHom f U P hP s = (Scheme.ΓSpecIso (CommRingCat.of K)).hom ((P.1.appLE U ⊤ hP) s) := rfl

theorem point_ext (hU : IsAffineOpen U) (P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) f)
    (hP : ⊤ ≤ P.1 ⁻¹ᵁ U) (hQ : ⊤ ≤ Q.1 ⁻¹ᵁ U)
    (h : ∀ s : Γ(X, U), (Scheme.ΓSpecIso (CommRingCat.of K)).hom ((P.1.appLE U ⊤ hP) s) =
      (Scheme.ΓSpecIso (CommRingCat.of K)).hom ((Q.1.appLE U ⊤ hQ) s)) : P = Q := by
  refine Subtype.ext ((AlgebraicGeometry.IsAffineOpen.eq_of_appLE_eq_and_exists_appLE_eq_of_ringHom f U hU).1
    P.1 Q.1 P.2 Q.2 hP hQ ?_)
  ext s
  exact h s

theorem exists_point_of_algHom (hU : IsAffineOpen U) :
    letI := f.sectionsAlgebra U
    ∀ σ : Γ(X, U) →ₐ[K] K, ∃ (P : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) f) (hP : ⊤ ≤ P.1 ⁻¹ᵁ U),
      ∀ s : Γ(X, U), σ s = (Scheme.ΓSpecIso (CommRingCat.of K)).hom ((P.1.appLE U ⊤ hP) s) := by
  letI := f.sectionsAlgebra U
  intro σ
  obtain ⟨p, hp, hpU, heq⟩ :=
    (AlgebraicGeometry.IsAffineOpen.eq_of_appLE_eq_and_exists_appLE_eq_of_ringHom f U hU).2 σ.toRingHom
      (by ext r; exact σ.commutes r)
  exact ⟨⟨p, hp⟩, hpU, fun s => by rw [← appLE_comp_val]; exact (congrArg (fun φ : Γ(X, U) →+* K => φ s) heq).symm⟩

end Points

section Mul
variable {G : Scheme.{0}} {f : G ⟶ Spec (CommRingCat.of ℂ)} (L : RelativeGroupLaw ℂ f)

def mulHom : pullback f f ⟶ G :=
  (L.mul (pullback.fst f f ≫ f) ⟨pullback.fst f f, rfl⟩ ⟨pullback.snd f f, pullback.condition.symm⟩).1

theorem mulHom_over : mulHom L ≫ f = pullback.fst f f ≫ f :=
  (L.mul (pullback.fst f f ≫ f) ⟨pullback.fst f f, rfl⟩ ⟨pullback.snd f f, pullback.condition.symm⟩).2

def pairPt (P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f) :
    Spec (CommRingCat.of ℂ) ⟶ pullback f f :=
  pullback.lift P.1 Q.1 (by rw [P.2, Q.2])

theorem pairPt_fst (P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f) :
    pairPt P Q ≫ pullback.fst f f = P.1 := pullback.lift_fst _ _ _

theorem pairPt_snd (P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f) :
    pairPt P Q ≫ pullback.snd f f = Q.1 := pullback.lift_snd _ _ _

theorem pairPt_over (P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f) :
    pairPt P Q ≫ (pullback.fst f f ≫ f) = 𝟙 _ := by
  rw [← Category.assoc, pairPt_fst, P.2]

theorem mul_eq_pairPt_mulHom (P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f) :
    L.mul (𝟙 _) P Q = ⟨pairPt P Q ≫ mulHom L, by rw [Category.assoc, mulHom_over, pairPt_over]⟩ := by
  have h := L.mul_natural (pullback.fst f f ≫ f) (𝟙 _) (pairPt P Q) (pairPt_over P Q)
    ⟨pullback.fst f f, rfl⟩ ⟨pullback.snd f f, pullback.condition.symm⟩
  have hP : schemeHomOverComp (pairPt P Q) (pairPt_over P Q) ⟨pullback.fst f f, rfl⟩ = P :=
    Subtype.ext (pairPt_fst P Q)
  have hQ : schemeHomOverComp (pairPt P Q) (pairPt_over P Q) ⟨pullback.snd f f, pullback.condition.symm⟩ = Q :=
    Subtype.ext (pairPt_snd P Q)
  rw [hP, hQ] at h
  rw [← h]
  rfl

end Mul

theorem val_comp {X Y : Scheme.{0}} (π : Spec (CommRingCat.of ℂ) ⟶ X) (m : X ⟶ Y) (U : Y.Opens) (V : X.Opens)
    (hV : V ≤ m ⁻¹ᵁ U) (hπ : ⊤ ≤ π ⁻¹ᵁ V) (h : ⊤ ≤ (π ≫ m) ⁻¹ᵁ U) (s : Γ(Y, U)) :
    (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (((π ≫ m).appLE U ⊤ h) s) =
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((π.appLE V ⊤ hπ) ((m.appLE U V hV) s)) := by
  have h2 : ((π ≫ m).appLE U ⊤ h) s = (π.appLE V ⊤ hπ) ((m.appLE U V hV) s) := by
    rw [← Scheme.Hom.appLE_comp_appLE π m U V ⊤ hV hπ]; rfl
  rw [h2]

theorem prodSections {R : Type} [CommRing R] {X Y : Scheme.{0}}
    (πX : X ⟶ Spec (CommRingCat.of R)) (πY : Y ⟶ Spec (CommRingCat.of R))
    (U : X.Opens) (hU : IsAffineOpen U) (V : Y.Opens) (hV : IsAffineOpen V) :
    IsAffineOpen ((pullback.fst πX πY) ⁻¹ᵁ U ⊓ (pullback.snd πX πY) ⁻¹ᵁ V) ∧
      ∀ s : Γ(pullback πX πY, (pullback.fst πX πY) ⁻¹ᵁ U ⊓ (pullback.snd πX πY) ⁻¹ᵁ V),
        ∃ (n : ℕ) (a : Fin n → Γ(X, U)) (b : Fin n → Γ(Y, V)),
          s = ∑ i : Fin n,
            ((pullback.fst πX πY).appLE U ((pullback.fst πX πY) ⁻¹ᵁ U ⊓ (pullback.snd πX πY) ⁻¹ᵁ V) inf_le_left) (a i) *
            ((pullback.snd πX πY).appLE V ((pullback.fst πX πY) ⁻¹ᵁ U ⊓ (pullback.snd πX πY) ⁻¹ᵁ V) inf_le_right) (b i) := by
  letI i1 := Scheme.TwoAffineOpenCover.algebraOfHom πX U
  letI i2 := Scheme.TwoAffineOpenCover.algebraOfHom πY V
  letI i3 := Scheme.TwoAffineOpenCover.algebraOfHom (pullback.fst πX πY ≫ πX)
    ((pullback.fst πX πY) ⁻¹ᵁ U ⊓ (pullback.snd πX πY) ⁻¹ᵁ V)
  obtain ⟨hW, e, he⟩ :=
    AlgebraicGeometry.Scheme.Pullback.isAffineOpen_and_exists_algEquiv_tensor_sections_fst_preimage_inf_snd_preimage
      πX πY U hU V hV
  refine ⟨hW, fun s => ?_⟩
  obtain ⟨x, rfl⟩ := e.surjective s
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0, Fin.elim0, Fin.elim0, by simp⟩
  | tmul a b => exact ⟨1, fun _ => a, fun _ => b, by simp [he]⟩
  | add x y hx hy =>
    obtain ⟨n, a, b, hx⟩ := hx
    obtain ⟨n', a', b', hy⟩ := hy
    refine ⟨n + n', Fin.append a a', Fin.append b b', ?_⟩
    rw [map_add, hx, hy, Fin.sum_univ_add]
    simp [Fin.append_left, Fin.append_right]

theorem appLE_congr_apply {X Y : Scheme.{0}} {p q : X ⟶ Y} (hpq : p = q) (U : Y.Opens) (V : X.Opens)
    (h : V ≤ p ⁻¹ᵁ U) (h' : V ≤ q ⁻¹ᵁ U) (s : Γ(Y, U)) : (p.appLE U V h) s = (q.appLE U V h') s := by subst hpq; rfl

end HolomorphicGroupLawChart

open HolomorphicGroupLawChart

theorem solution
    {G : Scheme.{0}} {f : G ⟶ Spec (CommRingCat.of ℂ)} (L : RelativeGroupLaw ℂ f)
    {g : ℕ} (hsm : SmoothOfRelativeDimension g f) :
    ∃ (r : ℝ) (_ : 0 < r) (ψ : (Fin g → ℂ) → SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f)
      (U : G.Opens) (_ : IsAffineOpen U) (t : Fin g → Γ(G, U))
      (hU : ∀ v ∈ Metric.ball (0 : Fin g → ℂ) r, ⊤ ≤ (ψ v).1 ⁻¹ᵁ U),

      ψ 0 = L.one (𝟙 (Spec (CommRingCat.of ℂ))) ∧

      Set.InjOn ψ (Metric.ball (0 : Fin g → ℂ) r) ∧

      (∀ (v : Fin g → ℂ) (hv : v ∈ Metric.ball (0 : Fin g → ℂ) r) (i : Fin g),
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (((ψ v).1.appLE U ⊤ (hU v hv)) (t i)) = v i) ∧

      (∀ (V : G.Opens) (φ : Γ(G, V)),
        IsOpen {v : Fin g → ℂ | v ∈ Metric.ball (0 : Fin g → ℂ) r ∧ ⊤ ≤ (ψ v).1 ⁻¹ᵁ V} ∧
        ∃ F : (Fin g → ℂ) → ℂ,
          DifferentiableOn ℂ F {v : Fin g → ℂ | v ∈ Metric.ball (0 : Fin g → ℂ) r ∧ ⊤ ≤ (ψ v).1 ⁻¹ᵁ V} ∧
          ∀ (v : Fin g → ℂ) (h : ⊤ ≤ (ψ v).1 ⁻¹ᵁ V), v ∈ Metric.ball (0 : Fin g → ℂ) r →
            F v = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (((ψ v).1.appLE V ⊤ h) φ)) ∧

      (∃ (fs : Finset (Γ(G, U))) (ε : ℝ) (h1 : ⊤ ≤ (L.one (𝟙 (Spec (CommRingCat.of ℂ)))).1 ⁻¹ᵁ U), 0 < ε ∧
          ∀ (P : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f) (hP : ⊤ ≤ P.1 ⁻¹ᵁ U),
            (∀ φ ∈ fs, ‖(Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((P.1.appLE U ⊤ hP) φ) -
                (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
                  (((L.one (𝟙 (Spec (CommRingCat.of ℂ)))).1.appLE U ⊤ h1) φ)‖ < ε) →
            ∃ v ∈ Metric.ball (0 : Fin g → ℂ) r, ψ v = P) ∧

      (∃ (r₁ : ℝ) (M : (Fin g → ℂ) → (Fin g → ℂ) → (Fin g → ℂ)), 0 < r₁ ∧ r₁ ≤ r ∧
          DifferentiableOn ℂ (fun p : (Fin g → ℂ) × (Fin g → ℂ) => M p.1 p.2)
            (Metric.ball (0 : Fin g → ℂ) r₁ ×ˢ Metric.ball (0 : Fin g → ℂ) r₁) ∧
          ∀ v w : Fin g → ℂ, v ∈ Metric.ball (0 : Fin g → ℂ) r₁ → w ∈ Metric.ball (0 : Fin g → ℂ) r₁ →
            M v w ∈ Metric.ball (0 : Fin g → ℂ) r ∧
            ψ (M v w) = L.mul (𝟙 (Spec (CommRingCat.of ℂ))) (ψ v) (ψ w)) := by
  classical

  set e : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f := L.one (𝟙 (Spec (CommRingCat.of ℂ))) with he

  obtain ⟨U, hUaff, heU, hA⟩ :=
    AlgebraicGeometry.SmoothOfRelativeDimension.exists_isAffineOpen_smooth_rank_eq_etaleCoordinates_of_point
      G f hsm e.1 e.2
  letI algU : Algebra ℂ Γ(G, U) := f.sectionsAlgebra U
  obtain ⟨hdom, hft, hsmooth, hrank, σ₀, t, hσ₀, ht0, hdt⟩ := hA

  haveI : IsDomain Γ(G, U) := hdom
  haveI : Algebra.FiniteType ℂ Γ(G, U) := hft
  obtain ⟨r, 𝒰, hr, hσ₀𝒰, hbij, hF, hopen⟩ :=
    Algebra.exists_bijOn_eval_differentiableOn_pi_of_smooth_of_kaehlerDifferential Γ(G, U) hsmooth hrank σ₀ t hdt
  have hc0 : (fun i : Fin g => σ₀ (t i)) = 0 := funext ht0
  rw [hc0] at hbij hF

  set χ : (Γ(G, U) →ₐ[ℂ] ℂ) → (Fin g → ℂ) := fun σ i => σ (t i) with hχ
  haveI : Nonempty (Γ(G, U) →ₐ[ℂ] ℂ) := ⟨σ₀⟩
  have hinv : Set.InvOn (Function.invFunOn χ 𝒰) χ 𝒰 (Metric.ball (0 : Fin g → ℂ) r) := hbij.invOn_invFunOn
  set χi : (Fin g → ℂ) → (Γ(G, U) →ₐ[ℂ] ℂ) := Function.invFunOn χ 𝒰 with hχi
  have hχi𝒰 : ∀ v ∈ Metric.ball (0 : Fin g → ℂ) r, χi v ∈ 𝒰 := fun v hv =>
    Function.invFunOn_mem (hbij.surjOn hv)
  have hχχi : ∀ v ∈ Metric.ball (0 : Fin g → ℂ) r, χ (χi v) = v := fun v hv => hinv.2 hv
  have hχiχ : ∀ σ ∈ 𝒰, χi (χ σ) = σ := fun σ hσ => hinv.1 hσ

  choose pt hptU hptv using exists_point_of_algHom f U hUaff

  set ψ : (Fin g → ℂ) → SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f :=
    fun v => if v ∈ Metric.ball (0 : Fin g → ℂ) r then pt (χi v) else e with hψ
  have hψ_ball : ∀ v ∈ Metric.ball (0 : Fin g → ℂ) r, ψ v = pt (χi v) := fun v hv => by
    simp only [hψ, if_pos hv]
  have hψU : ∀ v ∈ Metric.ball (0 : Fin g → ℂ) r, ⊤ ≤ (ψ v).1 ⁻¹ᵁ U := fun v hv => by
    rw [hψ_ball v hv]; exact hptU _

  have hval : ∀ (v : Fin g → ℂ) (hv : v ∈ Metric.ball (0 : Fin g → ℂ) r) (h : ⊤ ≤ (ψ v).1 ⁻¹ᵁ U) (s : Γ(G, U)),
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (((ψ v).1.appLE U ⊤ h) s) = χi v s := by
    intro v hv h s
    rw [val_congr (hψ_ball v hv) U h (hptU _) s]
    exact (hptv (χi v) s).symm

  have hANU : ∀ s : Γ(G, U), ∃ F : (Fin g → ℂ) → ℂ, DifferentiableOn ℂ F (Metric.ball (0 : Fin g → ℂ) r) ∧
      ∀ (v : Fin g → ℂ) (hv : v ∈ Metric.ball (0 : Fin g → ℂ) r),
        F v = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (((ψ v).1.appLE U ⊤ (hψU v hv)) s) := by
    intro s
    obtain ⟨F, hFd, hFv⟩ := hF s
    refine ⟨F, hFd, fun v hv => ?_⟩
    rw [hval v hv (hψU v hv) s, hFv (χi v) (hχi𝒰 v hv)]
    exact congrArg F (hχχi v hv).symm

  have hval1 : ∀ (h : ⊤ ≤ e.1 ⁻¹ᵁ U) (s : Γ(G, U)),
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((e.1.appLE U ⊤ h) s) = σ₀ s := fun h s => (hσ₀ s).symm
  have hχσ₀ : χ σ₀ = 0 := hc0
  have h0ball : (0 : Fin g → ℂ) ∈ Metric.ball (0 : Fin g → ℂ) r := Metric.mem_ball_self hr
  have hχi0 : χi 0 = σ₀ := by rw [← hχσ₀]; exact hχiχ σ₀ hσ₀𝒰
  have hpt_σ₀ : pt σ₀ = e :=
    point_ext f U hUaff _ _ (hptU σ₀) heU fun s => by rw [← hptv σ₀ s, hval1]

  obtain ⟨fs, ε, hε, hfs⟩ := hopen σ₀ hσ₀𝒰
  have hback : ∀ (P : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f) (hP : ⊤ ≤ P.1 ⁻¹ᵁ U),
      (∀ s ∈ fs, ‖(Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((P.1.appLE U ⊤ hP) s) - σ₀ s‖ < ε) →
      χ (evalAlgHom f U P hP) ∈ Metric.ball (0 : Fin g → ℂ) r ∧ ψ (χ (evalAlgHom f U P hP)) = P := by
    intro P hP hclose
    have hσ'𝒰 : evalAlgHom f U P hP ∈ 𝒰 := hfs _ fun s hs => by
      rw [evalAlgHom_apply]; exact hclose s hs
    refine ⟨hbij.mapsTo hσ'𝒰, ?_⟩
    rw [hψ_ball _ (hbij.mapsTo hσ'𝒰), hχiχ _ hσ'𝒰]
    exact point_ext f U hUaff _ _ (hptU _) hP fun s => by rw [← hptv _ s, evalAlgHom_apply]
  refine ⟨r, hr, ψ, U, hUaff, t, hψU, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    rw [hψ_ball 0 h0ball, hχi0, hpt_σ₀]
  ·
    intro v hv w hw hvw
    have hvals : ∀ s : Γ(G, U), χi v s = χi w s := fun s => by
      rw [← hval v hv (hψU v hv) s, ← hval w hw (hψU w hw) s]
      exact val_congr hvw U _ _ s
    have : χi v = χi w := AlgHom.ext hvals
    rw [← hχχi v hv, ← hχχi w hw, this]
  ·
    intro v hv i
    rw [hval v hv (hψU v hv) (t i)]
    exact congrFun (hχχi v hv) i
  ·
    exact fun V φ =>
      AlgebraicGeometry.IsAffineOpen.isOpen_and_exists_differentiableOn_appLE_of_forall_section f U hUaff
        (Metric.ball (0 : Fin g → ℂ) r) Metric.isOpen_ball ψ hψU hANU V φ
  ·
    refine ⟨fs, ε, heU, hε, fun P hP hclose => ?_⟩
    have hclose' : ∀ s ∈ fs, ‖(Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((P.1.appLE U ⊤ hP) s) - σ₀ s‖ < ε :=
      fun s hs => by rw [← hval1 heU s]; exact hclose s hs
    exact ⟨_, (hback P hP hclose').1, (hback P hP hclose').2⟩
  ·

    let X2 : Scheme.{0} := pullback f f
    let f2 : X2 ⟶ Spec (CommRingCat.of ℂ) := pullback.fst f f ≫ f
    let m : X2 ⟶ G := mulHom L
    let W : X2.Opens := pullback.fst f f ⁻¹ᵁ U ⊓ pullback.snd f f ⁻¹ᵁ U
    let V2 : X2.Opens := m ⁻¹ᵁ U

    let ψ₂ : (Fin g → ℂ) × (Fin g → ℂ) → SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f2 :=
      fun p => ⟨pairPt (ψ p.1) (ψ p.2), pairPt_over (ψ p.1) (ψ p.2)⟩
    let B2 : Set ((Fin g → ℂ) × (Fin g → ℂ)) := Metric.ball (0 : Fin g → ℂ) r ×ˢ Metric.ball (0 : Fin g → ℂ) r
    have hB2 : IsOpen B2 := Metric.isOpen_ball.prod Metric.isOpen_ball
    have hψ₂W : ∀ p ∈ B2, ⊤ ≤ (ψ₂ p).1 ⁻¹ᵁ W := by
      intro p hp
      rw [Scheme.Hom.preimage_inf]
      refine le_inf ?_ ?_
      · change ⊤ ≤ (pairPt (ψ p.1) (ψ p.2) ≫ pullback.fst f f) ⁻¹ᵁ U
        rw [pairPt_fst]; exact hψU p.1 hp.1
      · change ⊤ ≤ (pairPt (ψ p.1) (ψ p.2) ≫ pullback.snd f f) ⁻¹ᵁ U
        rw [pairPt_snd]; exact hψU p.2 hp.2

    have hval_fst : ∀ (p : (Fin g → ℂ) × (Fin g → ℂ)) (hp : p ∈ B2) (a : Γ(G, U)),
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (((ψ₂ p).1.appLE W ⊤ (hψ₂W p hp))
          (((pullback.fst f f).appLE U W inf_le_left) a)) =
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (((ψ p.1).1.appLE U ⊤ (hψU p.1 hp.1)) a) := by
      intro p hp a
      have h' : ⊤ ≤ (pairPt (ψ p.1) (ψ p.2) ≫ pullback.fst f f) ⁻¹ᵁ U := by rw [pairPt_fst]; exact hψU p.1 hp.1
      rw [← val_comp (pairPt (ψ p.1) (ψ p.2)) (pullback.fst f f) U W inf_le_left (hψ₂W p hp) h' a,
        appLE_congr_apply (pairPt_fst (ψ p.1) (ψ p.2)) U ⊤ h' (hψU p.1 hp.1) a]
    have hval_snd : ∀ (p : (Fin g → ℂ) × (Fin g → ℂ)) (hp : p ∈ B2) (b : Γ(G, U)),
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (((ψ₂ p).1.appLE W ⊤ (hψ₂W p hp))
          (((pullback.snd f f).appLE U W inf_le_right) b)) =
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (((ψ p.2).1.appLE U ⊤ (hψU p.2 hp.2)) b) := by
      intro p hp b
      have h' : ⊤ ≤ (pairPt (ψ p.1) (ψ p.2) ≫ pullback.snd f f) ⁻¹ᵁ U := by rw [pairPt_snd]; exact hψU p.2 hp.2
      rw [← val_comp (pairPt (ψ p.1) (ψ p.2)) (pullback.snd f f) U W inf_le_right (hψ₂W p hp) h' b,
        appLE_congr_apply (pairPt_snd (ψ p.1) (ψ p.2)) U ⊤ h' (hψU p.2 hp.2) b]

    obtain ⟨hWaff, hsum⟩ := prodSections f f U hUaff U hUaff
    choose Fa hFa hFav using hANU

    have hAN₂ : ∀ s : Γ(X2, W), ∃ F : (Fin g → ℂ) × (Fin g → ℂ) → ℂ, DifferentiableOn ℂ F B2 ∧
        ∀ (p : (Fin g → ℂ) × (Fin g → ℂ)) (hp : p ∈ B2),
          F p = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (((ψ₂ p).1.appLE W ⊤ (hψ₂W p hp)) s) := by
      intro s
      obtain ⟨n, a, b, rfl⟩ := hsum s
      refine ⟨fun p => ∑ i : Fin n, Fa (a i) p.1 * Fa (b i) p.2, ?_, fun p hp => ?_⟩
      · have hterm : ∀ i : Fin n,
            DifferentiableOn ℂ (fun p : (Fin g → ℂ) × (Fin g → ℂ) => Fa (a i) p.1 * Fa (b i) p.2) B2 := fun i =>
          ((hFa (a i)).comp differentiableOn_fst (fun p (hp : p ∈ B2) => hp.1)).mul
            ((hFa (b i)).comp differentiableOn_snd (fun p (hp : p ∈ B2) => hp.2))
        have heq : (fun p : (Fin g → ℂ) × (Fin g → ℂ) => ∑ i : Fin n, Fa (a i) p.1 * Fa (b i) p.2) =
            ∑ i : Fin n, (fun p : (Fin g → ℂ) × (Fin g → ℂ) => Fa (a i) p.1 * Fa (b i) p.2) := by
          funext p; simp only [Finset.sum_apply]
        rw [heq]; exact DifferentiableOn.sum fun i _ => hterm i
      · rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, map_mul, hval_fst p hp (a i), hval_snd p hp (b i), hFav (a i) p.1 hp.1, hFav (b i) p.2 hp.2]

    have hC2 := AlgebraicGeometry.IsAffineOpen.isOpen_and_exists_differentiableOn_appLE_of_forall_section f2 W hWaff
      B2 hB2 ψ₂ hψ₂W hAN₂ V2

    set O : Set ((Fin g → ℂ) × (Fin g → ℂ)) := {p | p ∈ B2 ∧ ⊤ ≤ (ψ₂ p).1 ⁻¹ᵁ V2} with hOdef
    have hO : IsOpen O := (hC2 0).1

    have hmul : ∀ P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f,
        (L.mul (𝟙 (Spec (CommRingCat.of ℂ))) P Q).1 = pairPt P Q ≫ m := fun P Q =>
      congrArg Subtype.val (mul_eq_pairPt_mulHom L P Q)
    have hmulU : ∀ (p : (Fin g → ℂ) × (Fin g → ℂ)), p ∈ O →
        ⊤ ≤ (L.mul (𝟙 (Spec (CommRingCat.of ℂ))) (ψ p.1) (ψ p.2)).1 ⁻¹ᵁ U := by
      intro p hp
      rw [hmul]; exact hp.2

    have hval_m : ∀ (p : (Fin g → ℂ) × (Fin g → ℂ)) (hp : p ∈ O) (s : Γ(G, U)),
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
          (((L.mul (𝟙 (Spec (CommRingCat.of ℂ))) (ψ p.1) (ψ p.2)).1.appLE U ⊤ (hmulU p hp)) s) =
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (((ψ₂ p).1.appLE V2 ⊤ hp.2) ((m.appLE U V2 le_rfl) s)) := by
      intro p hp s
      rw [← val_comp (pairPt (ψ p.1) (ψ p.2)) m U V2 le_rfl hp.2 (by rw [← hmul]; exact hmulU p hp) s,
        appLE_congr_apply (hmul (ψ p.1) (ψ p.2)) U ⊤ (hmulU p hp) (by rw [← hmul]; exact hmulU p hp) s]

    have hψ0 : ψ 0 = e := by rw [hψ_ball 0 h0ball, hχi0, hpt_σ₀]
    have h00 : ((0 : Fin g → ℂ), (0 : Fin g → ℂ)) ∈ O := by
      refine ⟨⟨h0ball, h0ball⟩, ?_⟩
      change ⊤ ≤ (pairPt (ψ 0) (ψ 0) ≫ m) ⁻¹ᵁ U
      rw [← hmul, hψ0, L.one_mul]
      exact heU

    choose Mi hMi_d hMi_v using fun i : Fin g => (hC2 ((m.appLE U V2 le_rfl) (t i))).2
    choose Ss hSs_d hSs_v using fun s : Γ(G, U) => (hC2 ((m.appLE U V2 le_rfl) s)).2

    set Good : Set ((Fin g → ℂ) × (Fin g → ℂ)) :=
      O ∩ ⋂ s ∈ fs, (O ∩ (Ss s) ⁻¹' Metric.ball (σ₀ s) ε) with hGood
    have hGoodO : Good ⊆ O := Set.inter_subset_left
    have hGood_open : IsOpen Good :=
      hO.inter (isOpen_biInter_finset fun s _ => (hSs_d s).continuousOn.isOpen_inter_preimage hO Metric.isOpen_ball)
    have h00G : ((0 : Fin g → ℂ), (0 : Fin g → ℂ)) ∈ Good := by
      refine ⟨h00, Set.mem_biInter fun s _ => ⟨h00, ?_⟩⟩
      show Ss s (0, 0) ∈ Metric.ball (σ₀ s) ε
      rw [hSs_v s (0, 0) h00.2 h00.1, ← hval_m (0, 0) h00 s, Metric.mem_ball, dist_eq_norm]
      have : (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
          (((L.mul (𝟙 (Spec (CommRingCat.of ℂ))) (ψ 0) (ψ 0)).1.appLE U ⊤ (hmulU (0, 0) h00)) s) = σ₀ s := by
        rw [← hval1 heU s]
        exact val_congr (by rw [hψ0, L.one_mul]) U _ _ s
      rw [this, sub_self, norm_zero]; exact hε
    obtain ⟨r₁, hr₁, hr₁G⟩ := Metric.isOpen_iff.mp hGood_open _ h00G
    have hmem : ∀ v w : Fin g → ℂ, v ∈ Metric.ball (0 : Fin g → ℂ) (min r₁ r) → w ∈ Metric.ball (0 : Fin g → ℂ) (min r₁ r) →
        (v, w) ∈ Good := by
      intro v w hv hw
      apply hr₁G
      rw [← ball_prod_same]
      exact ⟨Metric.ball_subset_ball (min_le_left _ _) hv, Metric.ball_subset_ball (min_le_left _ _) hw⟩
    refine ⟨min r₁ r, fun v w i => Mi i (v, w), lt_min hr₁ hr, min_le_right _ _, ?_, ?_⟩
    ·
      refine differentiableOn_pi.2 fun i => (hMi_d i).mono ?_
      rintro ⟨v, w⟩ ⟨hv, hw⟩
      exact hGoodO (hmem v w hv hw)
    · intro v w hv hw
      have hG := hmem v w hv hw
      have hOp : (v, w) ∈ O := hGoodO hG

      have hclose : ∀ s ∈ fs, ‖(Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
          (((L.mul (𝟙 (Spec (CommRingCat.of ℂ))) (ψ v) (ψ w)).1.appLE U ⊤ (hmulU (v, w) hOp)) s) - σ₀ s‖ < ε := by
        intro s hs
        have h1 := (Set.mem_iInter₂.mp hG.2) s hs
        have h2 : Ss s (v, w) ∈ Metric.ball (σ₀ s) ε := h1.2
        rw [hSs_v s (v, w) hOp.2 hOp.1, ← hval_m (v, w) hOp s, Metric.mem_ball, dist_eq_norm] at h2
        exact h2
      obtain ⟨hu, hψu⟩ := hback _ (hmulU (v, w) hOp) hclose

      have hcoord : χ (evalAlgHom f U _ (hmulU (v, w) hOp)) = fun i => Mi i (v, w) := by
        funext i
        show evalAlgHom f U _ (hmulU (v, w) hOp) (t i) = Mi i (v, w)
        rw [evalAlgHom_apply, hMi_v i (v, w) hOp.2 hOp.1, hval_m (v, w) hOp (t i)]
      show (fun i => Mi i (v, w)) ∈ Metric.ball (0 : Fin g → ℂ) r ∧
        ψ (fun i => Mi i (v, w)) = L.mul (𝟙 (Spec (CommRingCat.of ℂ))) (ψ v) (ψ w)
      rw [← hcoord]
      exact ⟨hu, hψu⟩
end
end S_GoodReductionJacobian_RelativeGroupLaw_exists_chart_differentiableOn_mul_of_smoothOfRelativeDimension
end FermatProofs
end
section
attribute [-instance] PresheafOfModules.ExteriorPower.instModulePresheafAb TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free
attribute [-simp] AlgebraicGeometry.Scheme.Hom.kaehlerPresheaf_obj PresheafOfModules.exteriorPower_map_ιMulti PresheafOfModules.ExteriorPower.appₗ_apply AlgebraicGeometry.Scheme.Modules.exteriorPower_obj AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq RegularLocalRingQuotientAscent.dualNumberFst_apply

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian Topology

theorem GoodReductionJacobian.RelativeGroupLaw.exists_chart_differentiableOn_mul_of_smoothOfRelativeDimension
    {G : Scheme.{0}} {f : G ⟶ Spec (CommRingCat.of ℂ)} (L : RelativeGroupLaw ℂ f)
    {g : ℕ} (hsm : SmoothOfRelativeDimension g f) :
    ∃ (r : ℝ) (_ : 0 < r) (ψ : (Fin g → ℂ) → SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f)
      (U : G.Opens) (_ : IsAffineOpen U) (t : Fin g → Γ(G, U))
      (hU : ∀ v ∈ Metric.ball (0 : Fin g → ℂ) r, ⊤ ≤ (ψ v).1 ⁻¹ᵁ U),

      ψ 0 = L.one (𝟙 (Spec (CommRingCat.of ℂ))) ∧

      Set.InjOn ψ (Metric.ball (0 : Fin g → ℂ) r) ∧

      (∀ (v : Fin g → ℂ) (hv : v ∈ Metric.ball (0 : Fin g → ℂ) r) (i : Fin g),
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (((ψ v).1.appLE U ⊤ (hU v hv)) (t i)) = v i) ∧

      (∀ (V : G.Opens) (φ : Γ(G, V)),
        IsOpen {v : Fin g → ℂ | v ∈ Metric.ball (0 : Fin g → ℂ) r ∧ ⊤ ≤ (ψ v).1 ⁻¹ᵁ V} ∧
        ∃ F : (Fin g → ℂ) → ℂ,
          DifferentiableOn ℂ F {v : Fin g → ℂ | v ∈ Metric.ball (0 : Fin g → ℂ) r ∧ ⊤ ≤ (ψ v).1 ⁻¹ᵁ V} ∧
          ∀ (v : Fin g → ℂ) (h : ⊤ ≤ (ψ v).1 ⁻¹ᵁ V), v ∈ Metric.ball (0 : Fin g → ℂ) r →
            F v = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (((ψ v).1.appLE V ⊤ h) φ)) ∧

      (∃ (fs : Finset (Γ(G, U))) (ε : ℝ) (h1 : ⊤ ≤ (L.one (𝟙 (Spec (CommRingCat.of ℂ)))).1 ⁻¹ᵁ U), 0 < ε ∧
          ∀ (P : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f) (hP : ⊤ ≤ P.1 ⁻¹ᵁ U),
            (∀ φ ∈ fs, ‖(Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((P.1.appLE U ⊤ hP) φ) -
                (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
                  (((L.one (𝟙 (Spec (CommRingCat.of ℂ)))).1.appLE U ⊤ h1) φ)‖ < ε) →
            ∃ v ∈ Metric.ball (0 : Fin g → ℂ) r, ψ v = P) ∧

      (∃ (r₁ : ℝ) (M : (Fin g → ℂ) → (Fin g → ℂ) → (Fin g → ℂ)), 0 < r₁ ∧ r₁ ≤ r ∧
          DifferentiableOn ℂ (fun p : (Fin g → ℂ) × (Fin g → ℂ) => M p.1 p.2)
            (Metric.ball (0 : Fin g → ℂ) r₁ ×ˢ Metric.ball (0 : Fin g → ℂ) r₁) ∧
          ∀ v w : Fin g → ℂ, v ∈ Metric.ball (0 : Fin g → ℂ) r₁ → w ∈ Metric.ball (0 : Fin g → ℂ) r₁ →
            M v w ∈ Metric.ball (0 : Fin g → ℂ) r ∧
            ψ (M v w) = L.mul (𝟙 (Spec (CommRingCat.of ℂ))) (ψ v) (ψ w)) := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_chart_differentiableOn_mul_of_smoothOfRelativeDimension.solution
end
section
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_localExp_differentiableOn_appLE_of_smoothOfRelativeDimension
attribute [-instance] PresheafOfModules.ExteriorPower.instModulePresheafAb TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free
attribute [-simp] AlgebraicGeometry.Scheme.Hom.kaehlerPresheaf_obj PresheafOfModules.exteriorPower_map_ιMulti PresheafOfModules.ExteriorPower.appₗ_apply AlgebraicGeometry.Scheme.Modules.exteriorPower_obj AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq RegularLocalRingQuotientAscent.dualNumberFst_apply

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian Topology

namespace LocalExpGlue

theorem val_congr {G : Scheme.{0}} {f : G ⟶ Spec (CommRingCat.of ℂ)}
    {P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f} (h : P = Q) (U : G.Opens)
    (hP : ⊤ ≤ P.1 ⁻¹ᵁ U) (hQ : ⊤ ≤ Q.1 ⁻¹ᵁ U) (s : Γ(G, U)) :
    (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((P.1.appLE U ⊤ hP) s) =
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((Q.1.appLE U ⊤ hQ) s) := by
  subst h; rfl

end LocalExpGlue

open LocalExpGlue in
theorem solution
    {G : Scheme.{0}} {f : G ⟶ Spec (CommRingCat.of ℂ)} (L : RelativeGroupLaw ℂ f) (hc : L.IsCommutative)
    {g : ℕ} (hsm : SmoothOfRelativeDimension g f) :
    ∃ (r : ℝ) (_ : 0 < r) (exp₀ : (Fin g → ℂ) → SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f)
      (U : G.Opens) (_ : IsAffineOpen U) (t : Fin g → Γ(G, U))
      (hU : ∀ v ∈ Metric.ball (0 : Fin g → ℂ) r, ⊤ ≤ (exp₀ v).1 ⁻¹ᵁ U),

      exp₀ 0 = L.one (𝟙 (Spec (CommRingCat.of ℂ))) ∧

      (∀ v w : Fin g → ℂ, v ∈ Metric.ball (0 : Fin g → ℂ) r → w ∈ Metric.ball (0 : Fin g → ℂ) r →
        v + w ∈ Metric.ball (0 : Fin g → ℂ) r →
        exp₀ (v + w) = L.mul (𝟙 (Spec (CommRingCat.of ℂ))) (exp₀ v) (exp₀ w)) ∧

      Set.InjOn exp₀ (Metric.ball (0 : Fin g → ℂ) r) ∧

      (∀ (V : G.Opens) (φ : Γ(G, V)),
        IsOpen {v : Fin g → ℂ | v ∈ Metric.ball (0 : Fin g → ℂ) r ∧ ⊤ ≤ (exp₀ v).1 ⁻¹ᵁ V} ∧
        ∃ F : (Fin g → ℂ) → ℂ,
          DifferentiableOn ℂ F {v : Fin g → ℂ | v ∈ Metric.ball (0 : Fin g → ℂ) r ∧ ⊤ ≤ (exp₀ v).1 ⁻¹ᵁ V} ∧
          ∀ (v : Fin g → ℂ) (h : ⊤ ≤ (exp₀ v).1 ⁻¹ᵁ V), v ∈ Metric.ball (0 : Fin g → ℂ) r →
            F v = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (((exp₀ v).1.appLE V ⊤ h) φ)) ∧

      (∃ (D : (Fin g → ℂ) ≃L[ℂ] (Fin g → ℂ)) (F : (Fin g → ℂ) → (Fin g → ℂ)),
          (∀ (v : Fin g → ℂ) (hv : v ∈ Metric.ball (0 : Fin g → ℂ) r),
            F v = fun i : Fin g =>
              (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (((exp₀ v).1.appLE U ⊤ (hU v hv)) (t i))) ∧
          HasFDerivAt F (D : (Fin g → ℂ) →L[ℂ] (Fin g → ℂ)) 0) ∧

      (∃ (fs : Finset (Γ(G, U))) (ε : ℝ) (h1 : ⊤ ≤ (L.one (𝟙 (Spec (CommRingCat.of ℂ)))).1 ⁻¹ᵁ U), 0 < ε ∧
          ∀ (P : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f) (hP : ⊤ ≤ P.1 ⁻¹ᵁ U),
            (∀ φ ∈ fs, ‖(Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((P.1.appLE U ⊤ hP) φ) -
                (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
                  (((L.one (𝟙 (Spec (CommRingCat.of ℂ)))).1.appLE U ⊤ h1) φ)‖ < ε) →
            ∃ v ∈ Metric.ball (0 : Fin g → ℂ) r, exp₀ v = P) := by
  classical
  obtain ⟨r, hr, ψ, U, hUaff, t, hU, hE, hINJ, hyp116, hAN, hyp289, hMUL⟩ :=
    GoodReductionJacobian.RelativeGroupLaw.exists_chart_differentiableOn_mul_of_smoothOfRelativeDimension L hsm
  obtain ⟨r₁, M, hr₁, hr₁r, hMdiff, hM⟩ := hMUL
  have sub1 : Metric.ball (0 : Fin g → ℂ) r₁ ⊆ Metric.ball (0 : Fin g → ℂ) r := Metric.ball_subset_ball hr₁r
  have h0r₁ : (0 : Fin g → ℂ) ∈ Metric.ball (0 : Fin g → ℂ) r₁ := Metric.mem_ball_self hr₁

  have hzero_left : ∀ v ∈ Metric.ball (0 : Fin g → ℂ) r₁, M 0 v = v := by
    intro v hv
    have h := hM 0 v h0r₁ hv
    exact hINJ h.1 (sub1 hv) (by rw [h.2, hE, L.one_mul])
  have hzero_right : ∀ v ∈ Metric.ball (0 : Fin g → ℂ) r₁, M v 0 = v := by
    intro v hv
    have h := hM v 0 hv h0r₁
    exact hINJ h.1 (sub1 hv) (by rw [h.2, hE, L.mul_one])
  have hcommM : ∀ v w : Fin g → ℂ, v ∈ Metric.ball (0 : Fin g → ℂ) r₁ →
      w ∈ Metric.ball (0 : Fin g → ℂ) r₁ → M v w = M w v := by
    intro v w hv hw
    exact hINJ (hM v w hv hw).1 (hM w v hw hv).1 (by rw [(hM v w hv hw).2, (hM w v hw hv).2]; exact hc _ _ _)
  have hassocM : ∀ u v w : Fin g → ℂ, u ∈ Metric.ball (0 : Fin g → ℂ) r₁ →
      v ∈ Metric.ball (0 : Fin g → ℂ) r₁ → w ∈ Metric.ball (0 : Fin g → ℂ) r₁ →
      M u v ∈ Metric.ball (0 : Fin g → ℂ) r₁ → M v w ∈ Metric.ball (0 : Fin g → ℂ) r₁ →
      M (M u v) w = M u (M v w) := by
    intro u v w hu hv hw huv hvw
    exact hINJ (hM _ _ huv hw).1 (hM _ _ hu hvw).1 (by
      rw [(hM _ _ huv hw).2, (hM _ _ hu hvw).2, (hM u v hu hv).2, (hM v w hv hw).2, L.mul_assoc])
  obtain ⟨rb, hrb, e, he0, hediff, heD, heinj, hemaps, hehom, δ, hδ, hesurj⟩ :=
    LocalGroupLaw.exists_localExp_of_differentiableOn_of_comm_of_assoc hr₁ M hMdiff hzero_left hzero_right
      hcommM hassocM
  have heball : ∀ v ∈ Metric.ball (0 : Fin g → ℂ) rb, e v ∈ Metric.ball (0 : Fin g → ℂ) r :=
    fun v hv => sub1 (hemaps hv)
  have hU' : ∀ v ∈ Metric.ball (0 : Fin g → ℂ) rb, ⊤ ≤ (ψ (e v)).1 ⁻¹ᵁ U :=
    fun v hv => hU (e v) (heball v hv)
  refine ⟨rb, hrb, fun v => ψ (e v), U, hUaff, t, hU', ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    show ψ (e 0) = _
    rw [he0, hE]
  ·
    intro v w hv hw hvw
    show ψ (e (v + w)) = L.mul _ (ψ (e v)) (ψ (e w))
    rw [hehom v w hv hw hvw, (hM _ _ (hemaps hv) (hemaps hw)).2]
  ·
    exact hINJ.comp heinj (fun v hv => heball v hv)
  ·
    intro V φ
    obtain ⟨hopen, F₀, hF₀, hval⟩ := hAN V φ
    have hset : {v : Fin g → ℂ | v ∈ Metric.ball (0 : Fin g → ℂ) rb ∧ ⊤ ≤ (ψ (e v)).1 ⁻¹ᵁ V} =
        Metric.ball (0 : Fin g → ℂ) rb ∩
          e ⁻¹' {u : Fin g → ℂ | u ∈ Metric.ball (0 : Fin g → ℂ) r ∧ ⊤ ≤ (ψ u).1 ⁻¹ᵁ V} := by
      ext v
      simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_preimage]
      constructor
      · rintro ⟨hv, h⟩; exact ⟨hv, heball v hv, h⟩
      · rintro ⟨hv, -, h⟩; exact ⟨hv, h⟩
    refine ⟨?_, fun v => F₀ (e v), ?_, ?_⟩
    · rw [hset]
      exact hediff.continuousOn.isOpen_inter_preimage Metric.isOpen_ball hopen
    · rw [hset]
      refine hF₀.comp (hediff.mono Set.inter_subset_left) ?_
      intro v hv; exact hv.2
    · intro v h hv
      exact (hval (e v) h (heball v hv)).symm ▸ rfl
  ·
    refine ⟨ContinuousLinearEquiv.refl ℂ (Fin g → ℂ), e, ?_, ?_⟩
    · intro v hv
      funext i
      exact (hyp116 (e v) (heball v hv) i).symm
    · simpa using heD
  ·
    obtain ⟨fs₀, ε₀, h1, hε₀, hS⟩ := hyp289
    refine ⟨fs₀ ∪ Finset.univ.image t, min ε₀ δ, h1, lt_min hε₀ hδ, ?_⟩
    intro P hP hclose
    obtain ⟨u, hu, hψu⟩ := hS P hP (fun φ hφ => (lt_min_iff.mp (hclose φ (Finset.mem_union_left _ hφ))).1)

    have hut : ∀ i : Fin g, ‖u i‖ < δ := by
      intro i
      have hti : t i ∈ fs₀ ∪ Finset.univ.image t :=
        Finset.mem_union_right _ (Finset.mem_image_of_mem t (Finset.mem_univ i))
      have hlt := (lt_min_iff.mp (hclose (t i) hti)).2
      have h0 : (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
          (((L.one (𝟙 (Spec (CommRingCat.of ℂ)))).1.appLE U ⊤ h1) (t i)) = 0 := by
        rw [← val_congr hE U (hU 0 (Metric.mem_ball_self hr)) h1 (t i), hyp116 0 (Metric.mem_ball_self hr) i]
        rfl
      have hPu : (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((P.1.appLE U ⊤ hP) (t i)) = u i := by
        rw [← val_congr hψu U (hU u hu) hP (t i), hyp116 u hu i]
      rw [h0, hPu, sub_zero] at hlt
      exact hlt
    have huδ : u ∈ Metric.ball (0 : Fin g → ℂ) δ := by
      rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hδ]
      exact hut
    obtain ⟨v, hv, hev⟩ := hesurj u huδ
    exact ⟨v, hv, by show ψ (e v) = P; rw [hev, hψu]⟩
end S_GoodReductionJacobian_RelativeGroupLaw_exists_localExp_differentiableOn_appLE_of_smoothOfRelativeDimension
end FermatProofs
end
section
attribute [-instance] PresheafOfModules.ExteriorPower.instModulePresheafAb TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free
attribute [-simp] AlgebraicGeometry.Scheme.Hom.kaehlerPresheaf_obj PresheafOfModules.exteriorPower_map_ιMulti PresheafOfModules.ExteriorPower.appₗ_apply AlgebraicGeometry.Scheme.Modules.exteriorPower_obj AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq RegularLocalRingQuotientAscent.dualNumberFst_apply

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian Topology

theorem GoodReductionJacobian.RelativeGroupLaw.exists_localExp_differentiableOn_appLE_of_smoothOfRelativeDimension
    {G : Scheme.{0}} {f : G ⟶ Spec (CommRingCat.of ℂ)} (L : RelativeGroupLaw ℂ f) (hc : L.IsCommutative)
    {g : ℕ} (hsm : SmoothOfRelativeDimension g f) :
    ∃ (r : ℝ) (_ : 0 < r) (exp₀ : (Fin g → ℂ) → SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f)
      (U : G.Opens) (_ : IsAffineOpen U) (t : Fin g → Γ(G, U))
      (hU : ∀ v ∈ Metric.ball (0 : Fin g → ℂ) r, ⊤ ≤ (exp₀ v).1 ⁻¹ᵁ U),

      exp₀ 0 = L.one (𝟙 (Spec (CommRingCat.of ℂ))) ∧

      (∀ v w : Fin g → ℂ, v ∈ Metric.ball (0 : Fin g → ℂ) r → w ∈ Metric.ball (0 : Fin g → ℂ) r →
        v + w ∈ Metric.ball (0 : Fin g → ℂ) r →
        exp₀ (v + w) = L.mul (𝟙 (Spec (CommRingCat.of ℂ))) (exp₀ v) (exp₀ w)) ∧

      Set.InjOn exp₀ (Metric.ball (0 : Fin g → ℂ) r) ∧

      (∀ (V : G.Opens) (φ : Γ(G, V)),
        IsOpen {v : Fin g → ℂ | v ∈ Metric.ball (0 : Fin g → ℂ) r ∧ ⊤ ≤ (exp₀ v).1 ⁻¹ᵁ V} ∧
        ∃ F : (Fin g → ℂ) → ℂ,
          DifferentiableOn ℂ F {v : Fin g → ℂ | v ∈ Metric.ball (0 : Fin g → ℂ) r ∧ ⊤ ≤ (exp₀ v).1 ⁻¹ᵁ V} ∧
          ∀ (v : Fin g → ℂ) (h : ⊤ ≤ (exp₀ v).1 ⁻¹ᵁ V), v ∈ Metric.ball (0 : Fin g → ℂ) r →
            F v = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (((exp₀ v).1.appLE V ⊤ h) φ)) ∧

      (∃ (D : (Fin g → ℂ) ≃L[ℂ] (Fin g → ℂ)) (F : (Fin g → ℂ) → (Fin g → ℂ)),
          (∀ (v : Fin g → ℂ) (hv : v ∈ Metric.ball (0 : Fin g → ℂ) r),
            F v = fun i : Fin g =>
              (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (((exp₀ v).1.appLE U ⊤ (hU v hv)) (t i))) ∧
          HasFDerivAt F (D : (Fin g → ℂ) →L[ℂ] (Fin g → ℂ)) 0) ∧

      (∃ (fs : Finset (Γ(G, U))) (ε : ℝ) (h1 : ⊤ ≤ (L.one (𝟙 (Spec (CommRingCat.of ℂ)))).1 ⁻¹ᵁ U), 0 < ε ∧
          ∀ (P : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f) (hP : ⊤ ≤ P.1 ⁻¹ᵁ U),
            (∀ φ ∈ fs, ‖(Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((P.1.appLE U ⊤ hP) φ) -
                (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
                  (((L.one (𝟙 (Spec (CommRingCat.of ℂ)))).1.appLE U ⊤ h1) φ)‖ < ε) →
            ∃ v ∈ Metric.ball (0 : Fin g → ℂ) r, exp₀ v = P) := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_localExp_differentiableOn_appLE_of_smoothOfRelativeDimension.solution
end
section
namespace FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_submodule_pointEquiv_quotient_differentiableOn_appLE
attribute [-instance] PresheafOfModules.ExteriorPower.instModulePresheafAb TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicCurve.CurveModel.isProper AlgebraicCurve.CurveModel.isIntegral AlgebraicCurve.CurveModel.smooth AlgebraicCurve.CurveModel.locallyOfFiniteType_gluedToBase AlgebraicCurve.CurveModel.isFractionRing_overlap AlgebraicCurve.CurveModel.isLocallyNoetherian_glued AlgebraicCurve.CurveModel.jacobsonSpace_glued AlgebraicCurve.CurveModel.isOpenImmersion_ι₀ AlgebraicCurve.CurveModel.isIntegral_glued AlgebraicCurve.CurveModel.quasiSeparated_gluedToBase AlgebraicCurve.CurveModel.compactSpace_glued AlgebraicCurve.CurveModel.isIntegral_adjoin_chartRing AlgebraicCurve.CurveModel.isFractionRing_overlap_functionField
attribute [-instance] AlgebraicCurve.CurveModel.isProper_gluedToBase AlgebraicCurve.CurveModel.isOpenImmersion_ιU AlgebraicCurve.CurveModel.isOpenImmersion_f₀ AlgebraicCurve.CurveModel.isOpenImmersion_fInf AlgebraicCurve.CurveModel.isOpenImmersion_ιInf AlgebraicCurve.CurveModel.algebra_overlap_functionField AlgebraicCurve.CurveModel.quasiCompact_gluedToBase AlgebraicCurve.CurveModel.algebraAdjoin AlgebraicCurve.CurveModel.isDedekindDomain_chartRing AlgebraicCurve.CurveModel.isIntegralClosure AlgebraicCurve.CurveModel.finite_chartRing AlgebraicCurve.CurveModel.centre_isPrime AlgebraicCurve.CurveModel.isFractionRing_chartRing AlgebraicCurve.CurveModel.finiteType_chartRing AlgebraicCurve.CurveModel.isNoetherianRing_chartRing AlgebraicCurve.CurveModel.isScalarTower_base_adjoin AlgebraicCurve.CurveModel.isScalarTower_adjoin AlgebraicCurve.CurveModel.chartRing_finitePresentation AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype
attribute [-instance] AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule AlgebraicCurve.Place.instIsPrimeCenter AlgebraicCurve.Place.instIsFractionRingIntegralClosureAt AlgebraicCurve.Place.instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
attribute [-instance] AlgebraicCurve.Place.instIsDedekindDomainIntegralClosureAt AlgebraicCurve.Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.instFundamentalIdentityOfSumRamificationInertia AlgebraicCurve.Place.instIsScalarTowerResidueFieldRestrictPushforward AlgebraicCurve.Place.instAlgebraResidueFieldRestrictPushforward AlgebraicCurve.Place.instIsLocalHomRestrictInclusion AlgebraicGeometry.SmoothOfRelativeDimension.fiberToSpecResidueField AlgebraicGeometry.SmoothOfRelativeDimension.pullback_snd AlgebraicGeometry.SmoothOfRelativeDimension.pullback_fst AlgebraicGeometry.SmoothOfRelativeDimension.smooth_one AlgebraicGeometry.SmoothProperCurve.isIntegral_pullback_Spec_field AlgebraicGeometry.IsProper.fiberToSpecResidueField AlgebraicCurve.RationalFunctionField.instNontrivialSubtypeUnitsWithZeroMultiplicativeIntMemSubgroupValueGroupRatFuncValuationInftyValuation_definitions
attribute [-simp] AlgebraicGeometry.Scheme.Hom.kaehlerPresheaf_obj PresheafOfModules.exteriorPower_map_ιMulti PresheafOfModules.ExteriorPower.appₗ_apply AlgebraicGeometry.Scheme.Modules.exteriorPower_obj AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq RegularLocalRingQuotientAscent.dualNumberFst_apply AlgebraicCurve.CurveModel.mk.injEq AlgebraicCurve.CurveModel.mk.sizeOf_spec AlgebraicCurve.CurveModel.coe_gInf AlgebraicCurve.CurveModel.coe_tInvChart AlgebraicCurve.CurveModel.ιInf_gluedToBase_assoc AlgebraicCurve.CurveModel.ιInf_gluedToBase AlgebraicCurve.CurveModel.primeOfι₀_asIdeal AlgebraicCurve.CurveModel.coe_tChart AlgebraicCurve.CurveModel.ι₀_gluedToBase_assoc AlgebraicCurve.CurveModel.primeOfιInf_asIdeal AlgebraicCurve.CurveModel.ι₀_gluedToBase AlgebraicCurve.CurveModel.coe_parameterSubConst AlgebraicCurve.CurveModel.coe_primeEquivChartPlaces AlgebraicCurve.Place.congrEquiv_symm_apply AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply AlgebraicCurve.RationalFunctionField.deg_placeOfPoint AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec
attribute [-simp] AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec
attribute [-simp] DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq AlgebraicCurve.Divisor.evalFun_zero AlgebraicCurve.Place.evalAt_one AlgebraicCurve.Place.placeOfPrime_toValuationSubring AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal AlgebraicCurve.Divisor.mapRestrict_single AlgebraicCurve.Divisor.pushforward_single AlgebraicCurve.Place.coe_restrictInclusion AlgebraicCurve.Place.mem_fiber AlgebraicCurve.Place.restrict_toValuationSubring AlgebraicCurve.Divisor.degree_pushforward AlgebraicCurve.Place.restrictResidueMap_residue AlgebraicCurve.Pic0.coe_pushforwardDegZeroHom AlgebraicCurve.Pic0.coe_pullbackDegZeroHom AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_snd AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_fst AlgebraicCurve.IsFrobeniusEndo.frobNormRingHom_apply ModularCurve.frobeniusPushforwardGeomLevelPic0_mk ModularCurve.coe_frobeniusGeomLevelEquiv_apply ModularCurve.coe_frobeniusPushforwardGeomLevelDegZero ModularCurve.heckeFibreGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusGeomLevel_apply_coe ModularCurve.frobeniusPullbackGeomLevelPic0OfIsCurveOver_mk ModularCurve.coe_heckeFibreGeomLevelDegZero
attribute [-simp] ModularCurve.coe_frobeniusPullbackGeomLevelDegZero ModularCurve.frobeniusPullbackGeomLevelPic0_mk ModularCurve.frobeniusPullbackGeomLevel_single ModularCurve.heckeFibreGeomLevelPic0_mk ModularCurve.frobeniusPushforwardGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusPushforwardGeomLevel_single ModularCurve.qExpandAlgC_apply AlgebraicCurve.Divisor.degree_pushforwardAlong AlgebraicCurve.Pic0.coe_degZeroCorrespondence AlgebraicCurve.Place.mem_fiberAlong AlgebraicCurve.coe_frobeniusPushforwardDegZero AlgebraicCurve.IsFrobeniusEndo.coe_frobeniusPullbackDegZero ModularCurve.jExpansionAtQPowOverField_one ModularCurve.reduceBivariateMod_C_X ModularCurve.laurentMap_coeff ModularCurve.reduceBivariateMod_X ModularCurve.laurentMap_single ModularCurve.evalAtJInt_X ModularCurve.evalAtJMod_X ModularCurve.jExpansionAtQPowZMod_one AlgebraicCurve.RationalFunctionField.placeInfty_toValuationSubring AlgebraicCurve.RationalFunctionField.placeEquivOption_placeInfty AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_some AlgebraicCurve.RationalFunctionField.placeEquivOption_placeOfPoint AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_none AlgebraicCurve.mulAdele_apply AlgebraicCurve.residuePairing_apply_coe AlgebraicCurve.mem_adeleBdd AlgebraicCurve.weilSmul_one AlgebraicCurve.diagonalHom_apply AlgebraicCurve.weilSmul_apply AlgebraicCurve.adeleSpaceMul_coe AlgebraicCurve.mulAdele_one AlgebraicCurve.Place.differentialCoeff_zero AlgebraicCurve.Place.differentialCoeff_dCoord AlgebraicCurve.TranscendenceTower.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.injEq AlgebraicCurve.TranscendenceTower.mk.injEq AlgebraicCurve.PoleDivisorPackage.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.sizeOf_spec
attribute [-simp] AlgebraicCurve.PoleDivisorPackage.mk.injEq

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian CerednikDrinfeld.QM Topology Filter

namespace ExpUnif

abbrev Pt {G : Scheme.{0}} (f : G ⟶ Spec (CommRingCat.of ℂ)) : Type :=
  SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f

section Values

variable {G : Scheme.{0}} {f : G ⟶ Spec (CommRingCat.of ℂ)}

private def _root_.ExpUnif.val (P : Pt f) (U : G.Opens) (s : Γ(G, U)) : ℂ := by
  classical
  exact if h : ⊤ ≤ P.1 ⁻¹ᵁ U then (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (P.1.appLE U ⊤ h s) else 0

p2m_export "ExpUnif" "val"
theorem val_of_le (P : Pt f) (U : G.Opens) (s : Γ(G, U)) (h : ⊤ ≤ P.1 ⁻¹ᵁ U) :
    val P U s = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (P.1.appLE U ⊤ h s) := by
  classical
  unfold val; rw [dif_pos h]

theorem appLE_eq_of_eq {X Y : Scheme.{0}} {a b : X ⟶ Y} (h : a = b) (U : Y.Opens) (V : X.Opens)
    (e : V ≤ a ⁻¹ᵁ U) : a.appLE U V e = b.appLE U V (h ▸ e) := by
  subst h; rfl

end Values

section Transl

variable {G : Scheme.{0}} {f : G ⟶ Spec (CommRingCat.of ℂ)} (L : RelativeGroupLaw ℂ f)

def liftPt (P : Pt f) : SchemeHomOver f f :=
  ⟨f ≫ P.1, by rw [Category.assoc, P.2, Category.comp_id]⟩

def idPt : SchemeHomOver f f := ⟨𝟙 G, Category.id_comp f⟩

def transl (P : Pt f) : G ⟶ G := (L.mul f (liftPt P) idPt).1

theorem transl_over (P : Pt f) : transl L P ≫ f = f := (L.mul f (liftPt P) idPt).2

theorem comp_transl_gen (P : Pt f) {T : Scheme.{0}} {t : T ⟶ Spec (CommRingCat.of ℂ)}
    (x : SchemeHomOver t f) :
    x.1 ≫ transl L P =
      (L.mul t ⟨t ≫ P.1, by rw [Category.assoc, P.2, Category.comp_id]⟩ x).1 := by
  have hnat := L.mul_natural f t x.1 x.2 (liftPt P) idPt
  have h1 : schemeHomOverComp x.1 x.2 (liftPt P) =
      (⟨t ≫ P.1, by rw [Category.assoc, P.2, Category.comp_id]⟩ : SchemeHomOver t f) := by
    apply Subtype.ext
    show x.1 ≫ (f ≫ P.1) = t ≫ P.1
    rw [← Category.assoc, x.2]
  have h2 : schemeHomOverComp x.1 x.2 (idPt (f := f)) = x := by
    apply Subtype.ext
    show x.1 ≫ 𝟙 G = x.1
    exact Category.comp_id _
  rw [h1, h2] at hnat
  exact congrArg Subtype.val hnat

theorem comp_transl (P Q : Pt f) :
    Q.1 ≫ transl L P = (L.mul (𝟙 _) P Q).1 := by
  rw [comp_transl_gen]
  congr 2

theorem liftPt_eq (P : Pt f) :
    liftPt P = schemeHomOverComp f (Category.comp_id f) P := by
  apply Subtype.ext; rfl

theorem transl_comp_transl (P P' : Pt f) :
    transl L P ≫ transl L P' = transl L (L.mul (𝟙 _) P' P) := by
  have h := comp_transl_gen L P' (L.mul f (liftPt P) idPt)
  change transl L P ≫ transl L P' = _ at h
  rw [h]
  have hl : (⟨f ≫ P'.1, by rw [Category.assoc, P'.2, Category.comp_id]⟩ : SchemeHomOver f f) = liftPt P' :=
    rfl
  rw [hl, ← L.mul_assoc]
  have hm : L.mul f (liftPt P') (liftPt P) = liftPt (L.mul (𝟙 _) P' P) := by
    rw [liftPt_eq, liftPt_eq, liftPt_eq, L.mul_natural]
  rw [hm]
  rfl

theorem transl_one : transl L (L.one (𝟙 _)) = 𝟙 G := by
  have h : liftPt (L.one (𝟙 _)) = L.one f := by
    rw [liftPt_eq, L.one_natural]
  show (L.mul f (liftPt (L.one (𝟙 _))) idPt).1 = 𝟙 G
  rw [h, L.one_mul]
  rfl

scoped instance isIso_transl (P : Pt f) : IsIso (transl L P) :=
  ⟨⟨transl L (L.inv (𝟙 _) P), by rw [transl_comp_transl, L.inv_mul_cancel, transl_one],
    by rw [transl_comp_transl, L.mul_inv_cancel, transl_one]⟩⟩

theorem le_preimage_mul_iff (P Q : Pt f) (U : G.Opens) :
    ⊤ ≤ (L.mul (𝟙 _) P Q).1 ⁻¹ᵁ U ↔ ⊤ ≤ Q.1 ⁻¹ᵁ (transl L P ⁻¹ᵁ U) := by
  rw [← comp_transl, Scheme.Hom.comp_preimage]

theorem val_mul (P Q : Pt f) (U : G.Opens) (s : Γ(G, U)) :
    val (L.mul (𝟙 _) P Q) U s = val Q (transl L P ⁻¹ᵁ U) ((transl L P).app U s) := by
  classical
  by_cases h : ⊤ ≤ Q.1 ⁻¹ᵁ (transl L P ⁻¹ᵁ U)
  · have h' : ⊤ ≤ (L.mul (𝟙 _) P Q).1 ⁻¹ᵁ U := (le_preimage_mul_iff L P Q U).2 h
    rw [val_of_le _ _ _ h', val_of_le _ _ _ h,
      appLE_eq_of_eq (comp_transl L P Q).symm U ⊤ h', Scheme.Hom.comp_appLE]
    rfl
  · have h' : ¬ ⊤ ≤ (L.mul (𝟙 _) P Q).1 ⁻¹ᵁ U := fun h' => h ((le_preimage_mul_iff L P Q U).1 h')
    unfold val
    rw [dif_neg h, dif_neg h']

end Transl

section Conv

variable {G : Scheme.{0}} {f : G ⟶ Spec (CommRingCat.of ℂ)} (L : RelativeGroupLaw ℂ f)

def Conv (P : ℕ → Pt f) (Q : Pt f) : Prop :=
  ∀ U : G.Opens, IsAffineOpen U → ⊤ ≤ Q.1 ⁻¹ᵁ U →
    (∀ᶠ n in atTop, ⊤ ≤ (P n).1 ⁻¹ᵁ U) ∧
      ∀ s : Γ(G, U), Tendsto (fun n => val (P n) U s) atTop (𝓝 (val Q U s))

include L in
theorem exists_conv (hA : AbelianSchemePropertyBundle ℂ f) {g : ℕ}
    (hdim : ∀ s : ↥(Spec (CommRingCat.of ℂ)), topologicalKrullDim ↥(f.base ⁻¹' {s}) = g)
    (P : ℕ → Pt f) : ∃ (Q : Pt f) (φ : ℕ → ℕ), StrictMono φ ∧ Conv (P ∘ φ) Q := by
  obtain ⟨Q, φ, hφ, H⟩ :=
    GoodReductionJacobian.AbelianSchemePropertyBundle.exists_tendsto_appLE_complex L hA hdim P
  refine ⟨Q, φ, hφ, fun U hU hQ => ?_⟩
  obtain ⟨n₀, hP, hs⟩ := H U hU hQ
  refine ⟨eventually_atTop.2 ⟨n₀, fun n hn => hP n hn⟩, fun s => ?_⟩
  rw [val_of_le _ _ _ hQ]
  refine (hs s).congr' (eventually_atTop.2 ⟨n₀, fun n hn => ?_⟩)
  show _ = val (P (φ n)) U s
  rw [dif_pos hn, val_of_le]

theorem conv_mul (P : ℕ → Pt f) (Q R : Pt f) (h : Conv P Q) :
    Conv (fun n => L.mul (𝟙 _) R (P n)) (L.mul (𝟙 _) R Q) := by
  intro U hU hQ
  have hU₁ : IsAffineOpen (transl L R ⁻¹ᵁ U) := hU.preimage_of_isIso (transl L R)
  have hQ₁ : ⊤ ≤ Q.1 ⁻¹ᵁ (transl L R ⁻¹ᵁ U) := (le_preimage_mul_iff L R Q U).1 hQ
  obtain ⟨hev, ht⟩ := h _ hU₁ hQ₁
  refine ⟨hev.mono fun n hn => (le_preimage_mul_iff L R (P n) U).2 hn, fun s => ?_⟩
  simp_rw [val_mul]
  exact ht _

end Conv

section Calculus

theorem hasFDerivAt_comp_sub_const' {E' F' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
    [NormedAddCommGroup F'] [NormedSpace ℂ F'] {F₀ : E' → F'} {D : E' →L[ℂ] F'} (v₀ : E')
    (h : HasFDerivAt F₀ D 0) : HasFDerivAt (fun v => F₀ (v - v₀)) D v₀ := by
  have h1 : HasFDerivAt F₀ D (v₀ - v₀) := by rwa [sub_self]
  have h2 := HasFDerivAt.comp (f := fun v => v - v₀) v₀ h1 ((hasFDerivAt_id v₀).sub_const v₀)
  simpa [Function.comp_def] using h2

theorem differentiableAt_comp_sub_const'' {E' F' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
    [NormedAddCommGroup F'] [NormedSpace ℂ F'] {F₀ : E' → F'} (v₀ : E')
    (h : DifferentiableAt ℂ F₀ 0) : DifferentiableAt ℂ (fun v => F₀ (v - v₀)) v₀ := by
  have h1 : DifferentiableAt ℂ F₀ (v₀ - v₀) := by rwa [sub_self]
  have h2 := DifferentiableAt.comp (f := fun v => v - v₀) v₀ h1 (differentiableAt_id.sub_const v₀)
  simpa [Function.comp_def] using h2

end Calculus

def PtGrp {G : Scheme.{0}} {f : G ⟶ Spec (CommRingCat.of ℂ)} (L : RelativeGroupLaw ℂ f)
    (_hc : L.IsCommutative) : Type := Pt f

scoped instance instCommGroupPtGrp {G : Scheme.{0}} {f : G ⟶ Spec (CommRingCat.of ℂ)} (L : RelativeGroupLaw ℂ f)
    (hc : L.IsCommutative) : CommGroup (PtGrp L hc) :=
  { L.pointGroup (𝟙 _) with mul_comm := fun x y => hc _ x y }

section Main

variable {G : Scheme.{0}} {f : G ⟶ Spec (CommRingCat.of ℂ)} (L : RelativeGroupLaw ℂ f)
  (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle ℂ f) {g : ℕ}
  (hdim : ∀ s : ↥(Spec (CommRingCat.of ℂ)), topologicalKrullDim ↥(f.base ⁻¹' {s}) = g)

include L hA hdim in
theorem smoothOfRelativeDimension : SmoothOfRelativeDimension g f := by
  haveI : Smooth f := hA.smooth
  obtain ⟨d, hd⟩ :=
    GoodReductionJacobian.RelativeGroupLaw.exists_smoothOfRelativeDimension_of_smooth_of_isLocalRing L
  haveI := hd
  haveI : Nonempty G := ⟨(L.one (𝟙 _)).1.base (IsLocalRing.closedPoint ℂ)⟩
  have h1 := AlgebraicGeometry.SmoothOfRelativeDimension.le_topologicalKrullDim f d
  have h2 := AlgebraicGeometry.SmoothOfRelativeDimension.topologicalKrullDim_le f d
  have hG : topologicalKrullDim G = d := le_antisymm h2 h1
  let s₀ : ↥(Spec (CommRingCat.of ℂ)) := IsLocalRing.closedPoint ℂ
  have exists_place_above₆ : f.base ⁻¹' {s₀} = Set.univ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    exact Subsingleton.elim _ _
  have hdim' : topologicalKrullDim ↥(f.base ⁻¹' {s₀}) = topologicalKrullDim G := by
    rw [exists_place_above₆]
    exact IsHomeomorph.topologicalKrullDim_eq _ (Homeomorph.Set.univ G).isHomeomorph
  have hdg' : (d : WithBot ℕ∞) = (g : WithBot ℕ∞) := by
    rw [← hG, ← hdim', hdim s₀]
  have hdg : d = g := by exact_mod_cast hdg'
  exact hdg ▸ hd

include hA in
theorem connectedSpace : ConnectedSpace G := by
  let s₀ : ↥(Spec (CommRingCat.of ℂ)) := IsLocalRing.closedPoint ℂ
  have exists_place_above₆ : f.base ⁻¹' {s₀} = Set.univ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    exact Subsingleton.elim _ _
  have h := hA.connectedFibres s₀
  rw [exists_place_above₆] at h
  exact connectedSpace_iff_univ.2 h

theorem nsmulPt_eq_pow (n : ℕ) (P : PtGrp L hc) :
    (nsmulPt L (𝟙 _) n P : PtGrp L hc) = P ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, ← ih]; rfl

theorem nsmul_eq_pow (n : ℕ) (P : PtGrp L hc) :
    (L.nsmul (𝟙 _) n P : PtGrp L hc) = P ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, ← ih]; rfl

include hA in

theorem exists_pow_eq (n : ℕ) (hn : n ≠ 0) (Q : PtGrp L hc) : ∃ P : PtGrp L hc, P ^ n = Q := by
  haveI : Smooth f := hA.smooth
  haveI : ConnectedSpace G := connectedSpace hA
  have hu : IsUnit (n : ℂ) := isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 hn)
  obtain ⟨P, hP⟩ :=
    GoodReductionJacobian.RelativeGroupLaw.nsmul_surjective_of_isAlgClosed_of_connectedSpace L
      (fun t x y => hc t x y) n hu Q
  exact ⟨P, by rw [← nsmul_eq_pow]; exact hP⟩

structure LocalExponentialDatum (L : RelativeGroupLaw ℂ f) (g : ℕ) where
  r : ℝ
  hr : 0 < r
  exp₀ : (Fin g → ℂ) → Pt f
  U : G.Opens
  hUaff : IsAffineOpen U
  t : Fin g → Γ(G, U)
  hU : ∀ v ∈ Metric.ball (0 : Fin g → ℂ) r, ⊤ ≤ (exp₀ v).1 ⁻¹ᵁ U
  h0 : exp₀ 0 = L.one (𝟙 _)
  hom : ∀ v w : Fin g → ℂ, v ∈ Metric.ball (0 : Fin g → ℂ) r → w ∈ Metric.ball (0 : Fin g → ℂ) r →
    v + w ∈ Metric.ball (0 : Fin g → ℂ) r → exp₀ (v + w) = L.mul (𝟙 _) (exp₀ v) (exp₀ w)
  inj : Set.InjOn exp₀ (Metric.ball (0 : Fin g → ℂ) r)
  an : ∀ (V : G.Opens) (φ : Γ(G, V)),
    IsOpen {v : Fin g → ℂ | v ∈ Metric.ball (0 : Fin g → ℂ) r ∧ ⊤ ≤ (exp₀ v).1 ⁻¹ᵁ V} ∧
    ∃ F : (Fin g → ℂ) → ℂ,
      DifferentiableOn ℂ F {v : Fin g → ℂ | v ∈ Metric.ball (0 : Fin g → ℂ) r ∧ ⊤ ≤ (exp₀ v).1 ⁻¹ᵁ V} ∧
      ∀ (v : Fin g → ℂ) (h : ⊤ ≤ (exp₀ v).1 ⁻¹ᵁ V), v ∈ Metric.ball (0 : Fin g → ℂ) r →
        F v = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (((exp₀ v).1.appLE V ⊤ h) φ)
  cov : ∃ (D : (Fin g → ℂ) ≃L[ℂ] (Fin g → ℂ)) (F : (Fin g → ℂ) → (Fin g → ℂ)),
    (∀ (v : Fin g → ℂ) (hv : v ∈ Metric.ball (0 : Fin g → ℂ) r),
      F v = fun i : Fin g => (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (((exp₀ v).1.appLE U ⊤ (hU v hv)) (t i))) ∧
    HasFDerivAt F (D : (Fin g → ℂ) →L[ℂ] (Fin g → ℂ)) 0
  surj : ∃ (fs : Finset (Γ(G, U))) (ε : ℝ) (h1 : ⊤ ≤ (L.one (𝟙 (Spec (CommRingCat.of ℂ)))).1 ⁻¹ᵁ U), 0 < ε ∧
    ∀ (P : Pt f) (hP : ⊤ ≤ P.1 ⁻¹ᵁ U),
      (∀ φ ∈ fs, ‖(Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((P.1.appLE U ⊤ hP) φ) -
          (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (((L.one (𝟙 (Spec (CommRingCat.of ℂ)))).1.appLE U ⊤ h1) φ)‖ < ε) →
      ∃ v ∈ Metric.ball (0 : Fin g → ℂ) r, exp₀ v = P

include hc hA hdim in
theorem nonempty_localExponentialDatum : Nonempty (LocalExponentialDatum L g) := by
  have hsm := smoothOfRelativeDimension L hA hdim
  obtain ⟨r, hr, exp₀, U, hUaff, t, hU, h0, hom, inj, an, cov, surj⟩ :=
    GoodReductionJacobian.RelativeGroupLaw.exists_localExp_differentiableOn_appLE_of_smoothOfRelativeDimension L hc hsm
  exact ⟨⟨r, hr, exp₀, U, hUaff, t, hU, h0, hom, inj, an, cov, surj⟩⟩

variable (E : LocalExponentialDatum L g)

theorem exists_expHom : ∃! e : Multiplicative (Fin g → ℂ) →* PtGrp L hc,
    ∀ v : Fin g → ℂ, ‖v‖ < E.r → e (Multiplicative.ofAdd v) = E.exp₀ v :=
  exists_unique_monoidHom_multiplicative_eq_of_forall_norm_lt_map_add (A := PtGrp L hc) E.hr E.exp₀
    (fun v w hv hw hvw => E.hom v w (mem_ball_zero_iff.2 hv) (mem_ball_zero_iff.2 hw)
      (mem_ball_zero_iff.2 hvw))

def expHom : Multiplicative (Fin g → ℂ) →* PtGrp L hc := (exists_expHom L hc E).exists.choose

theorem expHom_spec (v : Fin g → ℂ) (hv : ‖v‖ < E.r) :
    expHom L hc E (Multiplicative.ofAdd v) = E.exp₀ v :=
  (exists_expHom L hc E).exists.choose_spec v hv

def ex (v : Fin g → ℂ) : Pt f := expHom L hc E (Multiplicative.ofAdd v)

theorem ex_eq (v : Fin g → ℂ) (hv : v ∈ Metric.ball (0 : Fin g → ℂ) E.r) : ex L hc E v = E.exp₀ v :=
  expHom_spec L hc E v (mem_ball_zero_iff.1 hv)

theorem ex_add (v w : Fin g → ℂ) : ex L hc E (v + w) = L.mul (𝟙 _) (ex L hc E v) (ex L hc E w) := by
  show expHom L hc E (Multiplicative.ofAdd (v + w)) =
    expHom L hc E (Multiplicative.ofAdd v) * expHom L hc E (Multiplicative.ofAdd w)
  rw [ofAdd_add, map_mul]

theorem ex_zero : ex L hc E 0 = L.one (𝟙 _) := by
  rw [ex_eq L hc E 0 (Metric.mem_ball_self E.hr), E.h0]

theorem ex_neg (v : Fin g → ℂ) : ex L hc E (-v) = L.inv (𝟙 _) (ex L hc E v) := by
  show expHom L hc E (Multiplicative.ofAdd (-v)) = (expHom L hc E (Multiplicative.ofAdd v))⁻¹
  rw [ofAdd_neg, map_inv]

theorem ex_add_of_mem (v₀ w : Fin g → ℂ) (hw : w ∈ Metric.ball (0 : Fin g → ℂ) E.r) :
    ex L hc E (v₀ + w) = L.mul (𝟙 _) (ex L hc E v₀) (E.exp₀ w) := by
  rw [ex_add, ex_eq L hc E w hw]

theorem mul_neg_add (v₀ v : Fin g → ℂ) :
    L.mul (𝟙 _) (ex L hc E (-v₀)) (ex L hc E v) = ex L hc E (v - v₀) := by
  rw [← ex_add]; congr 1; abel_nf

theorem le_preimage_ex_iff (v₀ v : Fin g → ℂ) (U : G.Opens) :
    ⊤ ≤ (ex L hc E v).1 ⁻¹ᵁ U ↔
      ⊤ ≤ (ex L hc E (v - v₀)).1 ⁻¹ᵁ (transl L (ex L hc E v₀) ⁻¹ᵁ U) := by
  rw [← le_preimage_mul_iff, ← ex_add]; congr! 2; abel_nf

theorem an_ex (Uo : G.Opens) (φ : Γ(G, Uo)) :
      IsOpen {v : Fin g → ℂ | ⊤ ≤ (ex L hc E v).1 ⁻¹ᵁ Uo} ∧
      ∃ F : (Fin g → ℂ) → ℂ,
        DifferentiableOn ℂ F {v : Fin g → ℂ | ⊤ ≤ (ex L hc E v).1 ⁻¹ᵁ Uo} ∧
        ∀ (v : Fin g → ℂ) (h : ⊤ ≤ (ex L hc E v).1 ⁻¹ᵁ Uo),
          F v = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((((ex L hc E v).1.appLE Uo ⊤ h) φ)) := by

  have key : ∀ v₀ : Fin g → ℂ, ⊤ ≤ (ex L hc E v₀).1 ⁻¹ᵁ Uo →
      ∃ S₀ : Set (Fin g → ℂ), IsOpen S₀ ∧ (0 : Fin g → ℂ) ∈ S₀ ∧
        (∀ w ∈ S₀, ⊤ ≤ (ex L hc E (v₀ + w)).1 ⁻¹ᵁ Uo) ∧
        ∃ F₀ : (Fin g → ℂ) → ℂ, DifferentiableOn ℂ F₀ S₀ ∧
          ∀ w ∈ S₀, F₀ w = val (ex L hc E (v₀ + w)) Uo φ := by
    intro v₀ hv₀
    set P := ex L hc E v₀ with hP
    set V := transl L P ⁻¹ᵁ Uo with hV
    obtain ⟨hop, F₀, hF₀, hF₀v⟩ := E.an V ((transl L P).app Uo φ)
    refine ⟨_, hop, ⟨Metric.mem_ball_self E.hr, ?_⟩, ?_, F₀, hF₀, ?_⟩
    · rw [E.h0, ← le_preimage_mul_iff, L.mul_one]; exact hv₀
    · rintro w ⟨hw, hwV⟩
      rw [ex_add_of_mem L hc E v₀ w hw, le_preimage_mul_iff]; exact hwV
    · rintro w ⟨hw, hwV⟩
      rw [hF₀v w hwV hw, ex_add_of_mem L hc E v₀ w hw, val_mul, val_of_le]
  refine ⟨?_, fun v => val (ex L hc E v) Uo φ, ?_, fun v h => val_of_le _ _ _ h⟩
  · rw [isOpen_iff_forall_mem_open]
    intro v₀ hv₀
    obtain ⟨S₀, hS₀, h0, hmem, -⟩ := key v₀ hv₀
    refine ⟨(fun v => v - v₀) ⁻¹' S₀, fun v hv => ?_, hS₀.preimage (by fun_prop), by simpa using h0⟩
    have := hmem (v - v₀) hv
    simpa using this
  · intro v₀ hv₀
    obtain ⟨S₀, hS₀, h0, hmem, F₀, hF₀, hF₀v⟩ := key v₀ hv₀
    have hnhds : (fun v => v - v₀) ⁻¹' S₀ ∈ 𝓝 v₀ :=
      (hS₀.preimage (by fun_prop)).mem_nhds (by simpa using h0)
    have heq : (fun v => val (ex L hc E v) Uo φ) =ᶠ[𝓝 v₀] (fun v => F₀ (v - v₀)) :=
      Filter.eventuallyEq_of_mem hnhds (fun v hv => by
        have hv' : v - v₀ ∈ S₀ := hv
        show val (ex L hc E v) Uo φ = F₀ (v - v₀)
        rw [hF₀v _ hv', add_sub_cancel])
    have hd : DifferentiableAt ℂ (fun v => F₀ (v - v₀)) v₀ :=
      differentiableAt_comp_sub_const'' v₀ (hF₀.differentiableAt (hS₀.mem_nhds h0))
    exact ((Filter.EventuallyEq.differentiableAt_iff heq).2 hd).differentiableWithinAt

theorem cov_ex (v₀ : Fin g → ℂ) :
      ∃ (U : G.Opens) (t : Fin g → Γ(G, U)) (ε : ℝ) (D : (Fin g → ℂ) ≃L[ℂ] (Fin g → ℂ))
        (F : (Fin g → ℂ) → (Fin g → ℂ)),
        0 < ε ∧
        (∀ v ∈ Metric.ball v₀ ε, ⊤ ≤ (ex L hc E v).1 ⁻¹ᵁ U) ∧
        (∀ (v : Fin g → ℂ) (h : ⊤ ≤ (ex L hc E v).1 ⁻¹ᵁ U), v ∈ Metric.ball v₀ ε →
          F v = fun i : Fin g => (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((((ex L hc E v).1.appLE U ⊤ h) (t i)))) ∧
        HasFDerivAt F (D : (Fin g → ℂ) →L[ℂ] (Fin g → ℂ)) v₀ := by
  obtain ⟨D, F₀, hF₀, hD⟩ := E.cov
  set τ := transl L (ex L hc E (-v₀)) with hτ
  have hmem : ∀ v ∈ Metric.ball v₀ E.r, v - v₀ ∈ Metric.ball (0 : Fin g → ℂ) E.r := fun v hv => by
    simpa [mem_ball_zero_iff, Metric.mem_ball, dist_eq_norm] using hv
  refine ⟨τ ⁻¹ᵁ E.U, fun i => (transl L (ex L hc E (-v₀))).app E.U (E.t i), E.r, D,
    fun v => F₀ (v - v₀), E.hr, fun v hv => ?_, fun v h hv => ?_, ?_⟩
  · rw [← le_preimage_mul_iff, mul_neg_add, ex_eq L hc E _ (hmem v hv)]
    exact E.hU _ (hmem v hv)
  · show F₀ (v - v₀) = _
    rw [hF₀ _ (hmem v hv)]
    funext i
    beta_reduce
    rw [← val_of_le, ← val_of_le, ← val_mul, mul_neg_add, ex_eq L hc E _ (hmem v hv)]
  · exact hasFDerivAt_comp_sub_const' v₀ hD

def H : Subgroup (PtGrp L hc) := (expHom L hc E).range

theorem ex_mem_H (v : Fin g → ℂ) : (ex L hc E v : PtGrp L hc) ∈ H L hc E := ⟨Multiplicative.ofAdd v, rfl⟩

theorem eventually_exists_of_conv_one (P : ℕ → Pt f) (h : Conv P (L.one (𝟙 _))) :
    ∀ᶠ n in atTop, ∃ v ∈ Metric.ball (0 : Fin g → ℂ) E.r, E.exp₀ v = P n := by
  obtain ⟨fs, ε, h1, hε, hs⟩ := E.surj
  obtain ⟨hev, ht⟩ := h E.U E.hUaff h1
  have hclose : ∀ᶠ n in atTop, ∀ φ ∈ fs, ‖val (P n) E.U φ - val (L.one (𝟙 _)) E.U φ‖ < ε := by
    rw [Filter.eventually_all_finset]
    intro φ hφ
    have := (ht φ).sub_const (val (L.one (𝟙 _)) E.U φ)
    rw [sub_self] at this
    exact (NormedAddGroup.tendsto_nhds_zero.1 this) ε hε
  filter_upwards [hev, hclose] with n hn hcl
  refine hs (P n) hn fun φ hφ => ?_
  rw [← val_of_le, ← val_of_le]
  exact hcl φ hφ

include hA hdim in
theorem finite_quotient : Finite (PtGrp L hc ⧸ H L hc E) := by
  by_contra hinf
  haveI : Infinite (PtGrp L hc ⧸ H L hc E) := not_finite_iff_infinite.1 hinf
  let q : ℕ ↪ PtGrp L hc ⧸ H L hc E := Infinite.natEmbedding _
  let P : ℕ → PtGrp L hc := fun n => (q n).out
  have hPq : ∀ n, (QuotientGroup.mk (P n) : PtGrp L hc ⧸ H L hc E) = q n := fun n => (q n).out_eq
  obtain ⟨Q, φ, hφ, hconv⟩ := exists_conv L hA hdim P
  let Q' : PtGrp L hc := Q
  have hconv' := conv_mul L (P ∘ φ) Q (L.inv (𝟙 _) Q) hconv
  rw [L.inv_mul_cancel] at hconv'
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_exists_of_conv_one L E _ hconv')
  have hcoset : ∀ n, N ≤ n →
      (QuotientGroup.mk (P (φ n)) : PtGrp L hc ⧸ H L hc E) = QuotientGroup.mk Q' := by
    intro n hn
    obtain ⟨v, hv, hvP⟩ := hN n hn
    have hmem : Q'⁻¹ * P (φ n) ∈ H L hc E := by
      have h3 : (E.exp₀ v : PtGrp L hc) ∈ H L hc E := by
        rw [← ex_eq L hc E v hv]; exact ex_mem_H L hc E v
      have h4 : (E.exp₀ v : PtGrp L hc) = Q'⁻¹ * P (φ n) := hvP
      rwa [h4] at h3
    rw [eq_comm, QuotientGroup.eq]
    exact hmem
  have h1 := hcoset N le_rfl
  have h2 := hcoset (N + 1) (Nat.le_succ N)
  rw [hPq, ← h2, hPq] at h1
  exact absurd (q.injective h1) (ne_of_lt (hφ (Nat.lt_succ_self N)))

include hA hdim in
theorem H_eq_top : H L hc E = ⊤ := by
  haveI := finite_quotient L hc hA hdim E
  rw [eq_top_iff]
  intro Q _
  set m := Nat.card (PtGrp L hc ⧸ H L hc E) with hm
  have hm0 : m ≠ 0 := Nat.card_pos.ne'
  have hpow : ∀ R : PtGrp L hc, R ^ m ∈ H L hc E := fun R => by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]
    exact pow_card_eq_one'
  obtain ⟨P, hP⟩ := exists_pow_eq L hc hA m hm0 Q
  rw [← hP]; exact hpow P

include hA hdim in
theorem ex_surjective : Function.Surjective (ex L hc E) := by
  intro Q
  have hQ : (Q : PtGrp L hc) ∈ H L hc E := by rw [H_eq_top L hc hA hdim E]; trivial
  obtain ⟨v, hv⟩ := hQ
  exact ⟨Multiplicative.toAdd v, hv⟩

def expAdd : (Fin g → ℂ) →+ Additive (PtGrp L hc) := MonoidHom.toAdditiveRight (expHom L hc E)

theorem expAdd_apply (v : Fin g → ℂ) : expAdd L hc E v = Additive.ofMul (ex L hc E v) := rfl

def Λ : Submodule ℤ (Fin g → ℂ) := (expAdd L hc E).ker.toIntSubmodule

theorem Λ_toAddSubgroup : (Λ L hc E).toAddSubgroup = (expAdd L hc E).ker := rfl

theorem mem_Λ_iff (v : Fin g → ℂ) : v ∈ Λ L hc E ↔ ex L hc E v = L.one (𝟙 _) := by
  show v ∈ (expAdd L hc E).ker ↔ _
  rw [AddMonoidHom.mem_ker]
  rfl

theorem eq_zero_of_mem_Λ_of_mem_ball (v : Fin g → ℂ) (hv : v ∈ Λ L hc E)
    (hb : v ∈ Metric.ball (0 : Fin g → ℂ) E.r) : v = 0 := by
  rw [mem_Λ_iff, ex_eq L hc E v hb, ← E.h0] at hv
  exact E.inj hb (Metric.mem_ball_self E.hr) hv

scoped instance discreteTopology_Λ : DiscreteTopology (Λ L hc E) := by
  rw [discreteTopology_iff_isOpen_singleton_zero]
  have : ({0} : Set (Λ L hc E)) = Subtype.val ⁻¹' Metric.ball (0 : Fin g → ℂ) E.r := by
    ext ⟨v, hv⟩
    simp only [Set.mem_singleton_iff, Set.mem_preimage]
    constructor
    · intro h
      have hv0 : v = 0 := congrArg Subtype.val h
      rw [hv0]; exact Metric.mem_ball_self E.hr
    · intro h; exact Subtype.ext (eq_zero_of_mem_Λ_of_mem_ball L hc E v hv h)
  rw [this]
  exact Metric.isOpen_ball.preimage continuous_subtype_val

include hA hdim in

theorem exists_covering_radius : ∃ R : ℝ, ∀ v : Fin g → ℂ, ∃ l ∈ Λ L hc E, ‖v - l‖ ≤ R := by
  by_contra hcon
  push Not at hcon
  choose v hv using fun n : ℕ => hcon n
  obtain ⟨Q, φ, hφ, hconv⟩ := exists_conv L hA hdim (fun n => ex L hc E (v n))
  obtain ⟨w, rfl⟩ := ex_surjective L hc hA hdim E Q
  have hconv' := conv_mul L _ _ (ex L hc E (-w)) hconv
  rw [← ex_add, neg_add_cancel, ex_zero] at hconv'
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_exists_of_conv_one L E _ hconv')
  obtain ⟨N', hN'⟩ := exists_nat_gt (‖w‖ + E.r)
  obtain ⟨u, hu, huP⟩ := hN (max N N') (le_max_left _ _)
  simp only [Function.comp_apply] at huP
  rw [mul_neg_add, ← ex_eq L hc E u hu] at huP

  have hl : v (φ (max N N')) - w - u ∈ Λ L hc E := by
    rw [mem_Λ_iff, sub_eq_add_neg, ex_add, ← huP, ex_neg, L.mul_inv_cancel]
  have h1 := hv (φ (max N N')) _ hl
  have h2 : ‖v (φ (max N N')) - (v (φ (max N N')) - w - u)‖ ≤ ‖w‖ + E.r := by
    rw [show v (φ (max N N')) - (v (φ (max N N')) - w - u) = w + u by abel]
    exact (norm_add_le _ _).trans (by gcongr; exact (mem_ball_zero_iff.1 hu).le)
  have h3 : (N' : ℝ) ≤ (φ (max N N') : ℕ) := by
    exact_mod_cast (le_max_right N N').trans (hφ.id_le _)
  linarith

include hA hdim in
theorem span_Λ_eq_top : Submodule.span ℝ ((Λ L hc E : Set (Fin g → ℂ))) = ⊤ := by
  obtain ⟨R, hR⟩ := exists_covering_radius L hc hA hdim E
  by_contra hne
  obtain ⟨l, hl0, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
  let lc : (Fin g → ℂ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap l
  have hbound : ∀ v : Fin g → ℂ, ‖l v‖ ≤ ‖lc‖ * R := by
    intro v
    obtain ⟨m, hm, hvm⟩ := hR v
    have hlm : l m = 0 := by
      have : m ∈ Submodule.span ℝ ((Λ L hc E : Set (Fin g → ℂ))) := Submodule.subset_span hm
      exact LinearMap.mem_ker.1 (hle this)
    have : l v = lc (v - m) := by simp [lc, map_sub, hlm]
    rw [this]
    exact (lc.le_opNorm _).trans (by gcongr)
  obtain ⟨x, hx⟩ : ∃ x, l x ≠ 0 := by
    by_contra h; push Not at h; exact hl0 (LinearMap.ext h)
  have hpos : 0 < ‖l x‖ := norm_pos_iff.2 hx
  set c : ℝ := (‖lc‖ * R + 1) / ‖l x‖ with hcdef
  have h1 := hbound (c • x)
  rw [map_smul, norm_smul, Real.norm_eq_abs] at h1
  have h2 : c * ‖l x‖ = ‖lc‖ * R + 1 := by rw [hcdef, div_mul_cancel₀ _ hpos.ne']
  have h3 : c * ‖l x‖ ≤ |c| * ‖l x‖ := mul_le_mul_of_nonneg_right (le_abs_self c) (norm_nonneg _)
  linarith

include hA hdim in
theorem isZLattice_Λ : IsZLattice ℝ (Λ L hc E) := ⟨by rw [span_Λ_eq_top L hc hA hdim E]⟩

include hA hdim in
theorem exists_basis : ∃ b₀ : Module.Basis (Fin (2 * g)) ℝ (Fin g → ℂ),
    Λ L hc E = Submodule.span ℤ (Set.range b₀) := by
  haveI := isZLattice_Λ L hc hA hdim E
  let b := Module.Free.chooseBasis ℤ (Λ L hc E)
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ (Λ L hc E)) = 2 * g := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ (Λ L hc E),
      Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      Complex.finrank_real_complex, mul_comm]
  let eqv : Module.Free.ChooseBasisIndex ℤ (Λ L hc E) ≃ Fin (2 * g) := Fintype.equivFinOfCardEq hcard
  refine ⟨(b.ofZLatticeBasis ℝ (Λ L hc E)).reindex eqv, ?_⟩
  rw [Module.Basis.range_reindex, Module.Basis.ofZLatticeBasis_span]

def eAdd : (Fin g → ℂ) ⧸ (Λ L hc E).toAddSubgroup ≃+ Additive (PtGrp L hc) :=
  QuotientAddGroup.quotientKerEquivOfSurjective (expAdd L hc E)
    (fun Q => by
      obtain ⟨v, hv⟩ := ex_surjective L hc hA hdim E (Additive.toMul Q)
      exact ⟨v, by rw [expAdd_apply, hv]; rfl⟩)

def e : Pt f ≃ (Fin g → ℂ) ⧸ (Λ L hc E).toAddSubgroup :=
  (Additive.ofMul (α := PtGrp L hc)).trans (eAdd L hc hA hdim E).symm.toEquiv

theorem e_mul (P Q : Pt f) :
    e L hc hA hdim E (L.mul (𝟙 _) P Q) = e L hc hA hdim E P + e L hc hA hdim E Q := by
  let P' : PtGrp L hc := P
  let Q' : PtGrp L hc := Q
  show (eAdd L hc hA hdim E).symm (Additive.ofMul (P' * Q')) =
    (eAdd L hc hA hdim E).symm (Additive.ofMul P') + (eAdd L hc hA hdim E).symm (Additive.ofMul Q')
  rw [ofMul_mul, map_add]

theorem e_symm_coe (v : Fin g → ℂ) :
    (e L hc hA hdim E).symm (v : (Fin g → ℂ) ⧸ (Λ L hc E).toAddSubgroup) = ex L hc E v := by
  show Additive.toMul (eAdd L hc hA hdim E (v : (Fin g → ℂ) ⧸ (Λ L hc E).toAddSubgroup)) = ex L hc E v
  rfl

include hc hA hdim in
theorem final :
    ∃ (Λ : Submodule ℤ (Fin g → ℂ))
      (e : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f ≃ ((Fin g → ℂ) ⧸ Λ.toAddSubgroup)),
      (∃ b₀ : Module.Basis (Fin (2 * g)) ℝ (Fin g → ℂ), Λ = Submodule.span ℤ (Set.range b₀)) ∧
      (∀ P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f, e (L.mul (𝟙 (Spec (CommRingCat.of ℂ))) P Q) = e P + e Q) ∧
      (∀ (U : G.Opens) (φ : Γ(G, U)),
      IsOpen {v : Fin g → ℂ | ⊤ ≤ (e.symm (v : (Fin g → ℂ) ⧸ Λ.toAddSubgroup)).1 ⁻¹ᵁ U} ∧
      ∃ F : (Fin g → ℂ) → ℂ,
        DifferentiableOn ℂ F {v : Fin g → ℂ | ⊤ ≤ (e.symm (v : (Fin g → ℂ) ⧸ Λ.toAddSubgroup)).1 ⁻¹ᵁ U} ∧
        ∀ (v : Fin g → ℂ) (h : ⊤ ≤ (e.symm (v : (Fin g → ℂ) ⧸ Λ.toAddSubgroup)).1 ⁻¹ᵁ U),
          F v = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((((e.symm (v : (Fin g → ℂ) ⧸ Λ.toAddSubgroup)).1.appLE U ⊤ h) φ))) ∧
      (∀ v₀ : Fin g → ℂ,
      ∃ (U : G.Opens) (t : Fin g → Γ(G, U)) (ε : ℝ) (D : (Fin g → ℂ) ≃L[ℂ] (Fin g → ℂ))
        (F : (Fin g → ℂ) → (Fin g → ℂ)),
        0 < ε ∧
        (∀ v ∈ Metric.ball v₀ ε, ⊤ ≤ (e.symm (v : (Fin g → ℂ) ⧸ Λ.toAddSubgroup)).1 ⁻¹ᵁ U) ∧
        (∀ (v : Fin g → ℂ) (h : ⊤ ≤ (e.symm (v : (Fin g → ℂ) ⧸ Λ.toAddSubgroup)).1 ⁻¹ᵁ U), v ∈ Metric.ball v₀ ε →
          F v = fun i : Fin g => (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((((e.symm (v : (Fin g → ℂ) ⧸ Λ.toAddSubgroup)).1.appLE U ⊤ h) (t i)))) ∧
        HasFDerivAt F (D : (Fin g → ℂ) →L[ℂ] (Fin g → ℂ)) v₀) := by
  obtain ⟨E⟩ := nonempty_localExponentialDatum L hc hA hdim
  have key : ∀ π : (Fin g → ℂ) → Pt f, (∀ v, π v = ex L hc E v) →
      (∀ (U : G.Opens) (φ : Γ(G, U)),
      IsOpen {v : Fin g → ℂ | ⊤ ≤ (π v).1 ⁻¹ᵁ U} ∧
      ∃ F : (Fin g → ℂ) → ℂ,
        DifferentiableOn ℂ F {v : Fin g → ℂ | ⊤ ≤ (π v).1 ⁻¹ᵁ U} ∧
        ∀ (v : Fin g → ℂ) (h : ⊤ ≤ (π v).1 ⁻¹ᵁ U),
          F v = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((((π v).1.appLE U ⊤ h) φ))) ∧
      (∀ v₀ : Fin g → ℂ,
      ∃ (U : G.Opens) (t : Fin g → Γ(G, U)) (ε : ℝ) (D : (Fin g → ℂ) ≃L[ℂ] (Fin g → ℂ))
        (F : (Fin g → ℂ) → (Fin g → ℂ)),
        0 < ε ∧
        (∀ v ∈ Metric.ball v₀ ε, ⊤ ≤ (π v).1 ⁻¹ᵁ U) ∧
        (∀ (v : Fin g → ℂ) (h : ⊤ ≤ (π v).1 ⁻¹ᵁ U), v ∈ Metric.ball v₀ ε →
          F v = fun i : Fin g => (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((((π v).1.appLE U ⊤ h) (t i)))) ∧
        HasFDerivAt F (D : (Fin g → ℂ) →L[ℂ] (Fin g → ℂ)) v₀) := by
    intro π hπ
    obtain rfl : π = ex L hc E := funext hπ
    exact ⟨an_ex L hc E, cov_ex L hc E⟩
  obtain ⟨hAN, hCOV⟩ := key (fun v => (e L hc hA hdim E).symm (v : (Fin g → ℂ) ⧸ (Λ L hc E).toAddSubgroup))
    (e_symm_coe L hc hA hdim E)
  exact ⟨Λ L hc E, e L hc hA hdim E, exists_basis L hc hA hdim E, e_mul L hc hA hdim E, hAN, hCOV⟩

end Main

end ExpUnif
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_submodule_pointEquiv_quotient_differentiableOn_appLE.ExpUnif"

open ExpUnif in
theorem solution
    {G : Scheme.{0}} {f : G ⟶ Spec (CommRingCat.of ℂ)} (L : RelativeGroupLaw ℂ f) (hc : L.IsCommutative)
    (hA : AbelianSchemePropertyBundle ℂ f) {g : ℕ}
    (hdim : ∀ s : ↥(Spec (CommRingCat.of ℂ)), topologicalKrullDim ↥(f.base ⁻¹' {s}) = g) :
    ∃ (Λ : Submodule ℤ (Fin g → ℂ))
      (e : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f ≃ ((Fin g → ℂ) ⧸ Λ.toAddSubgroup)),

      (∃ b₀ : Module.Basis (Fin (2 * g)) ℝ (Fin g → ℂ), Λ = Submodule.span ℤ (Set.range b₀)) ∧

      (∀ P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f, e (L.mul (𝟙 (Spec (CommRingCat.of ℂ))) P Q) = e P + e Q) ∧

      (∀ (U : G.Opens) (φ : Γ(G, U)),
      IsOpen {v : Fin g → ℂ | ⊤ ≤ (e.symm (v : (Fin g → ℂ) ⧸ Λ.toAddSubgroup)).1 ⁻¹ᵁ U} ∧
      ∃ F : (Fin g → ℂ) → ℂ,
        DifferentiableOn ℂ F {v : Fin g → ℂ | ⊤ ≤ (e.symm (v : (Fin g → ℂ) ⧸ Λ.toAddSubgroup)).1 ⁻¹ᵁ U} ∧
        ∀ (v : Fin g → ℂ) (h : ⊤ ≤ (e.symm (v : (Fin g → ℂ) ⧸ Λ.toAddSubgroup)).1 ⁻¹ᵁ U),
          F v = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((((e.symm (v : (Fin g → ℂ) ⧸ Λ.toAddSubgroup)).1.appLE U ⊤ h) φ))) ∧

      (∀ v₀ : Fin g → ℂ,
      ∃ (U : G.Opens) (t : Fin g → Γ(G, U)) (ε : ℝ) (D : (Fin g → ℂ) ≃L[ℂ] (Fin g → ℂ))
        (F : (Fin g → ℂ) → (Fin g → ℂ)),
        0 < ε ∧
        (∀ v ∈ Metric.ball v₀ ε, ⊤ ≤ (e.symm (v : (Fin g → ℂ) ⧸ Λ.toAddSubgroup)).1 ⁻¹ᵁ U) ∧
        (∀ (v : Fin g → ℂ) (h : ⊤ ≤ (e.symm (v : (Fin g → ℂ) ⧸ Λ.toAddSubgroup)).1 ⁻¹ᵁ U), v ∈ Metric.ball v₀ ε →
          F v = fun i : Fin g => (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((((e.symm (v : (Fin g → ℂ) ⧸ Λ.toAddSubgroup)).1.appLE U ⊤ h) (t i)))) ∧
        HasFDerivAt F (D : (Fin g → ℂ) →L[ℂ] (Fin g → ℂ)) v₀) :=
  ExpUnif.final L hc hA hdim
end
end S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_submodule_pointEquiv_quotient_differentiableOn_appLE
end FermatProofs
end
section
attribute [-instance] PresheafOfModules.ExteriorPower.instModulePresheafAb TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicCurve.CurveModel.isProper AlgebraicCurve.CurveModel.isIntegral AlgebraicCurve.CurveModel.smooth AlgebraicCurve.CurveModel.locallyOfFiniteType_gluedToBase AlgebraicCurve.CurveModel.isFractionRing_overlap AlgebraicCurve.CurveModel.isLocallyNoetherian_glued AlgebraicCurve.CurveModel.jacobsonSpace_glued AlgebraicCurve.CurveModel.isOpenImmersion_ι₀ AlgebraicCurve.CurveModel.isIntegral_glued AlgebraicCurve.CurveModel.quasiSeparated_gluedToBase AlgebraicCurve.CurveModel.compactSpace_glued AlgebraicCurve.CurveModel.isIntegral_adjoin_chartRing AlgebraicCurve.CurveModel.isFractionRing_overlap_functionField
attribute [-instance] AlgebraicCurve.CurveModel.isProper_gluedToBase AlgebraicCurve.CurveModel.isOpenImmersion_ιU AlgebraicCurve.CurveModel.isOpenImmersion_f₀ AlgebraicCurve.CurveModel.isOpenImmersion_fInf AlgebraicCurve.CurveModel.isOpenImmersion_ιInf AlgebraicCurve.CurveModel.algebra_overlap_functionField AlgebraicCurve.CurveModel.quasiCompact_gluedToBase AlgebraicCurve.CurveModel.algebraAdjoin AlgebraicCurve.CurveModel.isDedekindDomain_chartRing AlgebraicCurve.CurveModel.isIntegralClosure AlgebraicCurve.CurveModel.finite_chartRing AlgebraicCurve.CurveModel.centre_isPrime AlgebraicCurve.CurveModel.isFractionRing_chartRing AlgebraicCurve.CurveModel.finiteType_chartRing AlgebraicCurve.CurveModel.isNoetherianRing_chartRing AlgebraicCurve.CurveModel.isScalarTower_base_adjoin AlgebraicCurve.CurveModel.isScalarTower_adjoin AlgebraicCurve.CurveModel.chartRing_finitePresentation AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype
attribute [-instance] AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule AlgebraicCurve.Place.instIsPrimeCenter AlgebraicCurve.Place.instIsFractionRingIntegralClosureAt AlgebraicCurve.Place.instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
attribute [-instance] AlgebraicCurve.Place.instIsDedekindDomainIntegralClosureAt AlgebraicCurve.Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.instFundamentalIdentityOfSumRamificationInertia AlgebraicCurve.Place.instIsScalarTowerResidueFieldRestrictPushforward AlgebraicCurve.Place.instAlgebraResidueFieldRestrictPushforward AlgebraicCurve.Place.instIsLocalHomRestrictInclusion AlgebraicGeometry.SmoothOfRelativeDimension.fiberToSpecResidueField AlgebraicGeometry.SmoothOfRelativeDimension.pullback_snd AlgebraicGeometry.SmoothOfRelativeDimension.pullback_fst AlgebraicGeometry.SmoothOfRelativeDimension.smooth_one AlgebraicGeometry.SmoothProperCurve.isIntegral_pullback_Spec_field AlgebraicGeometry.IsProper.fiberToSpecResidueField AlgebraicCurve.RationalFunctionField.instNontrivialSubtypeUnitsWithZeroMultiplicativeIntMemSubgroupValueGroupRatFuncValuationInftyValuation_definitions
attribute [-simp] AlgebraicGeometry.Scheme.Hom.kaehlerPresheaf_obj PresheafOfModules.exteriorPower_map_ιMulti PresheafOfModules.ExteriorPower.appₗ_apply AlgebraicGeometry.Scheme.Modules.exteriorPower_obj AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq RegularLocalRingQuotientAscent.dualNumberFst_apply AlgebraicCurve.CurveModel.mk.injEq AlgebraicCurve.CurveModel.mk.sizeOf_spec AlgebraicCurve.CurveModel.coe_gInf AlgebraicCurve.CurveModel.coe_tInvChart AlgebraicCurve.CurveModel.ιInf_gluedToBase_assoc AlgebraicCurve.CurveModel.ιInf_gluedToBase AlgebraicCurve.CurveModel.primeOfι₀_asIdeal AlgebraicCurve.CurveModel.coe_tChart AlgebraicCurve.CurveModel.ι₀_gluedToBase_assoc AlgebraicCurve.CurveModel.primeOfιInf_asIdeal AlgebraicCurve.CurveModel.ι₀_gluedToBase AlgebraicCurve.CurveModel.coe_parameterSubConst AlgebraicCurve.CurveModel.coe_primeEquivChartPlaces AlgebraicCurve.Place.congrEquiv_symm_apply AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply AlgebraicCurve.RationalFunctionField.deg_placeOfPoint AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec
attribute [-simp] AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec
attribute [-simp] DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq AlgebraicCurve.Divisor.evalFun_zero AlgebraicCurve.Place.evalAt_one AlgebraicCurve.Place.placeOfPrime_toValuationSubring AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal AlgebraicCurve.Divisor.mapRestrict_single AlgebraicCurve.Divisor.pushforward_single AlgebraicCurve.Place.coe_restrictInclusion AlgebraicCurve.Place.mem_fiber AlgebraicCurve.Place.restrict_toValuationSubring AlgebraicCurve.Divisor.degree_pushforward AlgebraicCurve.Place.restrictResidueMap_residue AlgebraicCurve.Pic0.coe_pushforwardDegZeroHom AlgebraicCurve.Pic0.coe_pullbackDegZeroHom AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_snd AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_fst AlgebraicCurve.IsFrobeniusEndo.frobNormRingHom_apply ModularCurve.frobeniusPushforwardGeomLevelPic0_mk ModularCurve.coe_frobeniusGeomLevelEquiv_apply ModularCurve.coe_frobeniusPushforwardGeomLevelDegZero ModularCurve.heckeFibreGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusGeomLevel_apply_coe ModularCurve.frobeniusPullbackGeomLevelPic0OfIsCurveOver_mk ModularCurve.coe_heckeFibreGeomLevelDegZero
attribute [-simp] ModularCurve.coe_frobeniusPullbackGeomLevelDegZero ModularCurve.frobeniusPullbackGeomLevelPic0_mk ModularCurve.frobeniusPullbackGeomLevel_single ModularCurve.heckeFibreGeomLevelPic0_mk ModularCurve.frobeniusPushforwardGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusPushforwardGeomLevel_single ModularCurve.qExpandAlgC_apply AlgebraicCurve.Divisor.degree_pushforwardAlong AlgebraicCurve.Pic0.coe_degZeroCorrespondence AlgebraicCurve.Place.mem_fiberAlong AlgebraicCurve.coe_frobeniusPushforwardDegZero AlgebraicCurve.IsFrobeniusEndo.coe_frobeniusPullbackDegZero ModularCurve.jExpansionAtQPowOverField_one ModularCurve.reduceBivariateMod_C_X ModularCurve.laurentMap_coeff ModularCurve.reduceBivariateMod_X ModularCurve.laurentMap_single ModularCurve.evalAtJInt_X ModularCurve.evalAtJMod_X ModularCurve.jExpansionAtQPowZMod_one AlgebraicCurve.RationalFunctionField.placeInfty_toValuationSubring AlgebraicCurve.RationalFunctionField.placeEquivOption_placeInfty AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_some AlgebraicCurve.RationalFunctionField.placeEquivOption_placeOfPoint AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_none AlgebraicCurve.mulAdele_apply AlgebraicCurve.residuePairing_apply_coe AlgebraicCurve.mem_adeleBdd AlgebraicCurve.weilSmul_one AlgebraicCurve.diagonalHom_apply AlgebraicCurve.weilSmul_apply AlgebraicCurve.adeleSpaceMul_coe AlgebraicCurve.mulAdele_one AlgebraicCurve.Place.differentialCoeff_zero AlgebraicCurve.Place.differentialCoeff_dCoord AlgebraicCurve.TranscendenceTower.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.injEq AlgebraicCurve.TranscendenceTower.mk.injEq AlgebraicCurve.PoleDivisorPackage.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.sizeOf_spec
attribute [-simp] AlgebraicCurve.PoleDivisorPackage.mk.injEq GoodReductionJacobian.RelativeGroupLaw.nsmul_zero GoodReductionJacobian.RelativeGroupLaw.mem_torsionSubset GoodReductionJacobian.RelativeGroupLaw.nsmul_succ

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian CerednikDrinfeld.QM Topology

theorem GoodReductionJacobian.AbelianSchemePropertyBundle.exists_submodule_pointEquiv_quotient_differentiableOn_appLE
    {G : Scheme.{0}} {f : G ⟶ Spec (CommRingCat.of ℂ)} (L : RelativeGroupLaw ℂ f) (hc : L.IsCommutative)
    (hA : AbelianSchemePropertyBundle ℂ f) {g : ℕ}
    (hdim : ∀ s : ↥(Spec (CommRingCat.of ℂ)), topologicalKrullDim ↥(f.base ⁻¹' {s}) = g) :
    ∃ (Λ : Submodule ℤ (Fin g → ℂ))
      (e : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f ≃ ((Fin g → ℂ) ⧸ Λ.toAddSubgroup)),

      (∃ b₀ : Module.Basis (Fin (2 * g)) ℝ (Fin g → ℂ), Λ = Submodule.span ℤ (Set.range b₀)) ∧

      (∀ P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f, e (L.mul (𝟙 (Spec (CommRingCat.of ℂ))) P Q) = e P + e Q) ∧

      (∀ (U : G.Opens) (φ : Γ(G, U)),
      IsOpen {v : Fin g → ℂ | ⊤ ≤ (e.symm (v : (Fin g → ℂ) ⧸ Λ.toAddSubgroup)).1 ⁻¹ᵁ U} ∧
      ∃ F : (Fin g → ℂ) → ℂ,
        DifferentiableOn ℂ F {v : Fin g → ℂ | ⊤ ≤ (e.symm (v : (Fin g → ℂ) ⧸ Λ.toAddSubgroup)).1 ⁻¹ᵁ U} ∧
        ∀ (v : Fin g → ℂ) (h : ⊤ ≤ (e.symm (v : (Fin g → ℂ) ⧸ Λ.toAddSubgroup)).1 ⁻¹ᵁ U),
          F v = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((((e.symm (v : (Fin g → ℂ) ⧸ Λ.toAddSubgroup)).1.appLE U ⊤ h) φ))) ∧

      (∀ v₀ : Fin g → ℂ,
      ∃ (U : G.Opens) (t : Fin g → Γ(G, U)) (ε : ℝ) (D : (Fin g → ℂ) ≃L[ℂ] (Fin g → ℂ))
        (F : (Fin g → ℂ) → (Fin g → ℂ)),
        0 < ε ∧
        (∀ v ∈ Metric.ball v₀ ε, ⊤ ≤ (e.symm (v : (Fin g → ℂ) ⧸ Λ.toAddSubgroup)).1 ⁻¹ᵁ U) ∧
        (∀ (v : Fin g → ℂ) (h : ⊤ ≤ (e.symm (v : (Fin g → ℂ) ⧸ Λ.toAddSubgroup)).1 ⁻¹ᵁ U), v ∈ Metric.ball v₀ ε →
          F v = fun i : Fin g => (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((((e.symm (v : (Fin g → ℂ) ⧸ Λ.toAddSubgroup)).1.appLE U ⊤ h) (t i)))) ∧
        HasFDerivAt F (D : (Fin g → ℂ) →L[ℂ] (Fin g → ℂ)) v₀) := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_submodule_pointEquiv_quotient_differentiableOn_appLE.solution
end
