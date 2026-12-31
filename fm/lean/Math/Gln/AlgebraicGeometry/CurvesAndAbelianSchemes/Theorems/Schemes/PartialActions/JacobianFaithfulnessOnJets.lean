import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.RelativeGroupLaw
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.NeronModels.EndomorphismExtension
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.PartialAction
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.AlgebraicGroupStructure.JacobianIdentityComponentFiniteIndex
section
namespace FermatProofs.S_AlgebraicGeometry_exists_mem_and_iota_comp_eq_of_forall_specMap_quotient_maximalIdeal_pow_comp_eq

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_exists_mem_and_iota_comp_eq_of_forall_specMap_quotient_maximalIdeal_pow_comp_eq.AlgebraicGeometry TopologicalSpace Opposite"

universe u

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "IsLocallyNoetherian Scheme.fromSpecStalk_closedPoint Spec.map_comp_assoc Scheme.Hom IsAffineOpen.isoSpec_inv_ι IsAffineOpen.SpecMap_appLE_fromSpec Spec Spec.map Scheme IsAffineOpen.fromSpecStalk Spec.map_injective IsLocallyNoetherian.component_noetherian IsAffineOpen Scheme.Hom.appLE_map Scheme.Hom.comp_apply AffineScheme"
namespace InfinitesimalRigidity
p2m_open "AlgebraicGeometry"

theorem ringHom_ext_of_forall_quotient_pow {A B : Type*} [CommRing A] [CommRing B]
    [IsNoetherianRing A] [IsLocalRing A] (φ ψ : B →+* A)
    (h : ∀ n : ℕ, (Ideal.Quotient.mk (IsLocalRing.maximalIdeal A ^ n)).comp φ =
      (Ideal.Quotient.mk (IsLocalRing.maximalIdeal A ^ n)).comp ψ) :
    φ = ψ := by
  ext b
  have hmem : φ b - ψ b ∈ ⨅ n : ℕ, IsLocalRing.maximalIdeal A ^ n := by
    refine Ideal.mem_iInf.mpr fun n => ?_
    rw [← Ideal.Quotient.eq, ← RingHom.comp_apply, h n, RingHom.comp_apply]
  rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (IsLocalRing.maximalIdeal.isMaximal A).ne_top,
    Ideal.mem_bot] at hmem
  exact sub_eq_zero.mp hmem

theorem exists_not_mem_and_forall_mul_eq_zero {R A : Type*} [CommRing R] [CommRing A]
    [IsNoetherianRing R] [Algebra R A] (𝔭 : Ideal R) [𝔭.IsPrime] [IsLocalization.AtPrime A 𝔭]
    (I : Ideal R) (hI : ∀ i ∈ I, algebraMap R A i = 0) :
    ∃ m : R, m ∉ 𝔭 ∧ ∀ i ∈ I, m * i = 0 := by
  classical
  obtain ⟨t, ht⟩ := (isNoetherianRing_iff_ideal_fg R).mp ‹_› I
  have hgen : ∀ g ∈ t, ∃ m : R, m ∉ 𝔭 ∧ m * g = 0 := by
    intro g hg
    have hgI : g ∈ I := ht ▸ Ideal.subset_span hg
    obtain ⟨⟨m, hm⟩, hmg⟩ :=
      (IsLocalization.map_eq_zero_iff 𝔭.primeCompl A g).mp (hI g hgI)
    exact ⟨m, hm, hmg⟩
  choose! mf hmf using hgen
  refine ⟨∏ g ∈ t, mf g, ?_, ?_⟩
  ·
    intro hmem
    obtain ⟨g, hg, hg'⟩ := Ideal.IsPrime.prod_mem_iff.mp hmem
    exact (hmf g hg).1 hg'
  · intro i hi
    rw [← ht] at hi
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hi
    · intro g hg
      obtain ⟨u, hu⟩ : mf g ∣ ∏ g' ∈ t, mf g' := Finset.dvd_prod_of_mem _ hg
      rw [hu, mul_comm (mf g) u, mul_assoc, (hmf g hg).2, mul_zero]
    · simp
    · intro a b _ _ ha hb
      rw [mul_add, ha, hb, add_zero]
    · intro r a _ ha
      rw [smul_eq_mul, mul_left_comm, ha, mul_zero]

theorem exists_mem_and_ι_comp_eq {X Y : Scheme.{u}} [IsLocallyNoetherian X] (f g : X ⟶ Y)
    (x : X)
    (h : ∀ n : ℕ,
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
          (IsLocalRing.maximalIdeal (X.presheaf.stalk x) ^ n))) ≫ X.fromSpecStalk x ≫ f =
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
          (IsLocalRing.maximalIdeal (X.presheaf.stalk x) ^ n))) ≫ X.fromSpecStalk x ≫ g) :
    ∃ U : X.Opens, x ∈ U ∧ U.ι ≫ f = U.ι ≫ g := by
  classical

  set A : CommRingCat.{u} := X.presheaf.stalk x with hA
  let 𝔪 : Ideal A := IsLocalRing.maximalIdeal A
  let q : ∀ n : ℕ, A ⟶ CommRingCat.of (A ⧸ 𝔪 ^ n) := fun n =>
    CommRingCat.ofHom (Ideal.Quotient.mk (𝔪 ^ n))
  have hq : ∀ n : ℕ, Spec.map (q n) ≫ X.fromSpecStalk x ≫ f =
      Spec.map (q n) ≫ X.fromSpecStalk x ≫ g := h

  have hfg : f x = g x := by
    haveI : Nontrivial (A ⧸ 𝔪 ^ 1) :=
      Ideal.Quotient.nontrivial_iff.mpr (by
        rw [pow_one]; exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top)
    obtain ⟨p⟩ : Nonempty (PrimeSpectrum (A ⧸ 𝔪 ^ 1)) := inferInstance
    have hp : (Spec.map (q 1)) p = IsLocalRing.closedPoint A := by
      apply PrimeSpectrum.ext
      apply ((IsLocalRing.maximalIdeal.isMaximal A).eq_of_le
        (PrimeSpectrum.isPrime _).ne_top ?_).symm
      intro a ha
      change a ∈ Ideal.comap (Ideal.Quotient.mk (𝔪 ^ 1)) p.asIdeal
      rw [Ideal.mem_comap]
      have : Ideal.Quotient.mk (𝔪 ^ 1) a = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [pow_one]; exact ha)
      rw [this]
      exact zero_mem _
    have key : ∀ (φ : X ⟶ Y), (Spec.map (q 1) ≫ X.fromSpecStalk x ≫ φ) p = φ x := by
      intro φ
      rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hp]
      erw [Scheme.fromSpecStalk_closedPoint]
    rw [← key f, ← key g, hq 1]

  obtain ⟨_, ⟨V, hV, rfl⟩, hyV, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f x)) isOpen_univ
  have hxW : x ∈ f ⁻¹ᵁ V ⊓ g ⁻¹ᵁ V := ⟨hyV, show g x ∈ V from hfg ▸ hyV⟩
  obtain ⟨_, ⟨U₀, hU₀, rfl⟩, hxU₀, hU₀W⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hxW (f ⁻¹ᵁ V ⊓ g ⁻¹ᵁ V).isOpen
  have ef : U₀ ≤ f ⁻¹ᵁ V := fun z hz => (hU₀W hz).1
  have eg : U₀ ≤ g ⁻¹ᵁ V := fun z hz => (hU₀W hz).2

  have comp_eq_chart : ∀ (φ : X ⟶ Y) (e : U₀ ≤ φ ⁻¹ᵁ V) (n : ℕ),
      Spec.map (q n) ≫ X.fromSpecStalk x ≫ φ =
        Spec.map (φ.appLE V U₀ e ≫ X.presheaf.germ U₀ x hxU₀ ≫ q n) ≫ hV.fromSpec := by
    intro φ e n
    rw [← hU₀.fromSpecStalk_eq_fromSpecStalk hxU₀, IsAffineOpen.fromSpecStalk,
      Category.assoc, ← IsAffineOpen.SpecMap_appLE_fromSpec φ hV hU₀ e,
      Spec.map_comp_assoc, Spec.map_comp_assoc]
  have hring : ∀ n : ℕ,
      f.appLE V U₀ ef ≫ X.presheaf.germ U₀ x hxU₀ ≫ q n =
        g.appLE V U₀ eg ≫ X.presheaf.germ U₀ x hxU₀ ≫ q n := by
    intro n
    have := hq n
    rw [comp_eq_chart f ef n, comp_eq_chart g eg n, cancel_mono] at this
    exact Spec.map_injective this

  have hstalk : (f.appLE V U₀ ef ≫ X.presheaf.germ U₀ x hxU₀).hom =
      (g.appLE V U₀ eg ≫ X.presheaf.germ U₀ x hxU₀).hom := by
    apply ringHom_ext_of_forall_quotient_pow
    intro n
    have := congrArg (fun φ => CommRingCat.Hom.hom φ) (hring n)
    simp only [CommRingCat.hom_comp, Category.assoc, CommRingCat.hom_ofHom,
      RingHom.comp_assoc] at this
    exact this

  haveI : IsNoetherianRing Γ(X, U₀) := IsLocallyNoetherian.component_noetherian ⟨U₀, hU₀⟩
  letI := X.presheaf.algebra_section_stalk (⟨x, hxU₀⟩ : U₀)
  haveI := hU₀.isLocalization_stalk ⟨x, hxU₀⟩
  set φ : Γ(Y, V) →+* Γ(X, U₀) := (f.appLE V U₀ ef).hom with hφ
  set ψ : Γ(Y, V) →+* Γ(X, U₀) := (g.appLE V U₀ eg).hom with hψ
  let I : Ideal Γ(X, U₀) := Ideal.span (Set.range fun b => φ b - ψ b)
  have hI : ∀ i ∈ I, algebraMap Γ(X, U₀) A i = 0 := by
    intro i hi
    refine Submodule.span_induction ?_ (by simp) ?_ ?_ hi
    · rintro _ ⟨b, rfl⟩
      have := congrArg (fun χ => χ b) hstalk
      simp only [CommRingCat.hom_comp, RingHom.comp_apply] at this
      change (X.presheaf.germ U₀ x hxU₀).hom (φ b - ψ b) = 0
      rw [map_sub, sub_eq_zero]
      exact this
    · intro a b _ _ ha hb
      rw [map_add, ha, hb, add_zero]
    · intro r a _ ha
      rw [smul_eq_mul, map_mul, ha, mul_zero]
  obtain ⟨m, hm𝔭, hmI⟩ := exists_not_mem_and_forall_mul_eq_zero
    (hU₀.primeIdealOf ⟨x, hxU₀⟩).asIdeal I hI

  have hxm : x ∈ X.basicOpen m := by
    rw [X.mem_basicOpen m x hxU₀]
    exact IsLocalization.map_units A (⟨m, hm𝔭⟩ : (hU₀.primeIdealOf ⟨x, hxU₀⟩).asIdeal.primeCompl)
  refine ⟨X.basicOpen m, hxm, ?_⟩

  have hDle : X.basicOpen m ≤ U₀ := X.basicOpen_le m
  have hres : f.appLE V U₀ ef ≫ X.presheaf.map (homOfLE hDle).op =
      g.appLE V U₀ eg ≫ X.presheaf.map (homOfLE hDle).op := by
    ext b
    change algebraMap Γ(X, U₀) Γ(X, X.basicOpen m) (φ b) =
      algebraMap Γ(X, U₀) Γ(X, X.basicOpen m) (ψ b)
    haveI := hU₀.isLocalization_basicOpen m
    rw [← sub_eq_zero, ← map_sub,
      IsLocalization.map_eq_zero_iff (Submonoid.powers m) Γ(X, X.basicOpen m)]
    exact ⟨⟨m, Submonoid.mem_powers m⟩, hmI _ (Ideal.subset_span ⟨b, rfl⟩)⟩
  have hD : IsAffineOpen (X.basicOpen m) := hU₀.basicOpen m
  have key : ∀ (χ : X ⟶ Y) (e : U₀ ≤ χ ⁻¹ᵁ V),
      (X.basicOpen m).ι ≫ χ =
        hD.isoSpec.hom ≫ Spec.map (χ.appLE V U₀ e ≫ X.presheaf.map (homOfLE hDle).op) ≫
          hV.fromSpec := by
    intro χ e
    rw [Scheme.Hom.appLE_map, IsAffineOpen.SpecMap_appLE_fromSpec χ hV hD (hDle.trans e),
      ← IsAffineOpen.isoSpec_inv_ι, Category.assoc, Iso.hom_inv_id_assoc]
  rw [key f ef, key g eg, hres]

end AlgebraicGeometry.InfinitesimalRigidity

theorem solution
    {X Y : Scheme.{u}} [IsLocallyNoetherian X] (f g : X ⟶ Y) (x : X)
    (h : ∀ n : ℕ,
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
          (IsLocalRing.maximalIdeal (X.presheaf.stalk x) ^ n))) ≫ X.fromSpecStalk x ≫ f =
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
          (IsLocalRing.maximalIdeal (X.presheaf.stalk x) ^ n))) ≫ X.fromSpecStalk x ≫ g) :
    ∃ U : X.Opens, x ∈ U ∧ U.ι ≫ f = U.ι ≫ g :=
  AlgebraicGeometry.InfinitesimalRigidity.exists_mem_and_ι_comp_eq f g x h
end S_AlgebraicGeometry_exists_mem_and_iota_comp_eq_of_forall_specMap_quotient_maximalIdeal_pow_comp_eq
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

theorem AlgebraicGeometry.exists_mem_and_iota_comp_eq_of_forall_specMap_quotient_maximalIdeal_pow_comp_eq
    {X Y : Scheme.{u}} [IsLocallyNoetherian X] (f g : X ⟶ Y) (x : X)
    (h : ∀ n : ℕ,
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
          (IsLocalRing.maximalIdeal (X.presheaf.stalk x) ^ n))) ≫ X.fromSpecStalk x ≫ f =
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
          (IsLocalRing.maximalIdeal (X.presheaf.stalk x) ^ n))) ≫ X.fromSpecStalk x ≫ g) :
    ∃ U : X.Opens, x ∈ U ∧ U.ι ≫ f = U.ι ≫ g := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_exists_mem_and_iota_comp_eq_of_forall_specMap_quotient_maximalIdeal_pow_comp_eq.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_eq_of_forall_specMap_quotient_maximalIdeal_pow_comp_eq_of_isSchemeTheoreticallyDominant

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_eq_of_forall_specMap_quotient_maximalIdeal_pow_comp_eq_of_isSchemeTheoreticallyDominant.AlgebraicGeometry TopologicalSpace Opposite"

universe u

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "IsLocallyNoetherian IsClosedImmersion.isIso_iff_ker_eq_bot Scheme.Hom.le_ker_comp Scheme.Hom Opens.isDominant_ι isClosedImmersion_equalizer_ι_left Spec IsIntegral Spec.map Scheme IsSchemeTheoreticallyDominant IsClosedImmersion IsSeparated IsDominant IsSchemeTheoreticallyDominant.of_isDominant exists_mem_and_iota_comp_eq_of_forall_specMap_quotient_maximalIdeal_pow_comp_eq"
namespace InfinitesimalRigidityGlobal
p2m_open "AlgebraicGeometry"

theorem eq_of_isSchemeTheoreticallyDominant_comp_eq {W X Y Z : Scheme.{u}} (ι : W ⟶ X)
    [IsSchemeTheoreticallyDominant ι] (f g : X ⟶ Y) (s : Y ⟶ Z) [IsSeparated s]
    (hs : f ≫ s = g ≫ s) (hU : ι ≫ f = ι ≫ g) : f = g := by
  let X' : Over Z := Over.mk (f ≫ s)
  let Y' : Over Z := Over.mk s
  let U' : Over Z := Over.mk (ι ≫ f ≫ s)
  let f' : X' ⟶ Y' := Over.homMk f
  let g' : X' ⟶ Y' := Over.homMk g hs.symm
  let ι' : U' ⟶ X' := Over.homMk ι
  have : IsSeparated Y'.hom := ‹_›
  have hlift : (equalizer.lift ι' (by ext1; exact hU)).left ≫ (equalizer.ι f' g').left = ι := by
    rw [← Over.comp_left, equalizer.lift_ι]
    rfl
  have hker : (equalizer.ι f' g').left.ker = ⊥ := by
    have := Scheme.Hom.le_ker_comp (equalizer.lift ι' (by ext1; exact hU)).left
      (equalizer.ι f' g').left
    rw [hlift] at this
    exact le_bot_iff.mp (this.trans (le_of_eq ι.ker_eq_bot))
  have : IsIso (equalizer.ι f' g').left := IsClosedImmersion.isIso_iff_ker_eq_bot.mpr hker
  have key : (equalizer.ι f' g').left ≫ f = (equalizer.ι f' g').left ≫ g :=
    congr($(equalizer.condition f' g').left)
  simpa using congrArg (fun φ => inv ((equalizer.ι f' g').left) ≫ φ) key

theorem eq_of_forall_jets_eq {X Y Z : Scheme.{u}} [IsLocallyNoetherian X]
    (hX : ∀ U : X.Opens, (U : Set X).Nonempty → IsSchemeTheoreticallyDominant U.ι)
    (f g : X ⟶ Y) (s : Y ⟶ Z) [IsSeparated s] (hs : f ≫ s = g ≫ s) (x : X)
    (h : ∀ n : ℕ,
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
          (IsLocalRing.maximalIdeal (X.presheaf.stalk x) ^ n))) ≫ X.fromSpecStalk x ≫ f =
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
          (IsLocalRing.maximalIdeal (X.presheaf.stalk x) ^ n))) ≫ X.fromSpecStalk x ≫ g) :
    f = g := by
  obtain ⟨U, hxU, hU⟩ :=
    AlgebraicGeometry.exists_mem_and_iota_comp_eq_of_forall_specMap_quotient_maximalIdeal_pow_comp_eq
      f g x h
  haveI : IsSchemeTheoreticallyDominant U.ι := hX U ⟨x, hxU⟩
  exact eq_of_isSchemeTheoreticallyDominant_comp_eq U.ι f g s hs hU

theorem eq_of_forall_jets_eq_of_isIntegral {X Y Z : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X]
    (f g : X ⟶ Y) (s : Y ⟶ Z) [IsSeparated s] (hs : f ≫ s = g ≫ s) (x : X)
    (h : ∀ n : ℕ,
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
          (IsLocalRing.maximalIdeal (X.presheaf.stalk x) ^ n))) ≫ X.fromSpecStalk x ≫ f =
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
          (IsLocalRing.maximalIdeal (X.presheaf.stalk x) ^ n))) ≫ X.fromSpecStalk x ≫ g) :
    f = g := by
  refine eq_of_forall_jets_eq (fun U hU => ?_) f g s hs x h
  haveI : IsDominant U.ι := AlgebraicGeometry.Opens.isDominant_ι (U.2.dense hU)
  exact IsSchemeTheoreticallyDominant.of_isDominant _

end AlgebraicGeometry.InfinitesimalRigidityGlobal

theorem solution
    {X Y Z : Scheme.{u}} [IsLocallyNoetherian X]
    (hX : ∀ U : X.Opens, (U : Set X).Nonempty → IsSchemeTheoreticallyDominant U.ι)
    (f g : X ⟶ Y) (s : Y ⟶ Z) [IsSeparated s] (hs : f ≫ s = g ≫ s) (x : X)
    (h : ∀ n : ℕ,
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
          (IsLocalRing.maximalIdeal (X.presheaf.stalk x) ^ n))) ≫ X.fromSpecStalk x ≫ f =
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
          (IsLocalRing.maximalIdeal (X.presheaf.stalk x) ^ n))) ≫ X.fromSpecStalk x ≫ g) :
    f = g :=
  AlgebraicGeometry.InfinitesimalRigidityGlobal.eq_of_forall_jets_eq hX f g s hs x h
end S_AlgebraicGeometry_eq_of_forall_specMap_quotient_maximalIdeal_pow_comp_eq_of_isSchemeTheoreticallyDominant
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

theorem AlgebraicGeometry.eq_of_forall_specMap_quotient_maximalIdeal_pow_comp_eq_of_isSchemeTheoreticallyDominant
    {X Y Z : Scheme.{u}} [IsLocallyNoetherian X]
    (hX : ∀ U : X.Opens, (U : Set X).Nonempty → IsSchemeTheoreticallyDominant U.ι)
    (f g : X ⟶ Y) (s : Y ⟶ Z) [IsSeparated s] (hs : f ≫ s = g ≫ s) (x : X)
    (h : ∀ n : ℕ,
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
          (IsLocalRing.maximalIdeal (X.presheaf.stalk x) ^ n))) ≫ X.fromSpecStalk x ≫ f =
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
          (IsLocalRing.maximalIdeal (X.presheaf.stalk x) ^ n))) ≫ X.fromSpecStalk x ≫ g) :
    f = g := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_eq_of_forall_specMap_quotient_maximalIdeal_pow_comp_eq_of_isSchemeTheoreticallyDominant.solution
end
section
namespace FermatProofs.S_GoodReductionJacobian_PartialAction_eq_one_of_forall_act_jet_eq_of_subsingleton
attribute [-simp] GoodReductionJacobian.RelativeGroupLaw.nsmul_zero GoodReductionJacobian.RelativeGroupLaw.mem_torsionSubset GoodReductionJacobian.RelativeGroupLaw.nsmul_succ

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_PartialAction_eq_one_of_forall_act_jet_eq_of_subsingleton.GoodReductionJacobian"
open Topology

universe u

namespace GoodReductionJacobian
p2m_export "GoodReductionJacobian" "schemeHomOverComp schemeHomOverComp_coe RelativeGroupLaw PartialAction RelativeGroupLaw.exists_isOpenImmersion_irreducibleSpace_range_eq_connectedComponent_finiteIndex"
namespace PartialAction
p2m_export "GoodReductionJacobian.PartialAction" "pair Defined liftDom liftDom_ι act act_coe modelPoint modelPoint_coe Compatible hom_comp mk dom hom"
namespace JetFaithfulness
p2m_open "GoodReductionJacobian.PartialAction GoodReductionJacobian"

section OnePoint

variable {k : Type u} [Field k]

theorem fst_injective_of_section {X S : Scheme.{u}} (x : X ⟶ Spec (CommRingCat.of k))
    (s : S ⟶ Spec (CommRingCat.of k)) (σ : Spec (CommRingCat.of k) ⟶ S) (hσ : σ ≫ s = 𝟙 _)
    [Subsingleton ↥S] : Function.Injective (pullback.fst x s) := by
  haveI : Surjective σ := ⟨Function.surjective_to_subsingleton _⟩
  haveI : IsIso (σ ≫ s) := by rw [hσ]; infer_instance
  let π : pullback (pullback.snd x s) σ ⟶ pullback x s := pullback.fst (pullback.snd x s) σ
  have key : π ≫ pullback.fst x s =
      (pullbackLeftPullbackSndIso x s σ).hom ≫ pullback.fst x (σ ≫ s) :=
    (pullbackLeftPullbackSndIso_hom_fst x s σ).symm
  have hinj : Function.Injective (π ≫ pullback.fst x s) := by
    rw [key]
    exact (pullback.fst x (σ ≫ s)).injective.comp (pullbackLeftPullbackSndIso x s σ).hom.injective
  intro z₁ z₂ h
  obtain ⟨w₁, rfl⟩ := π.surjective z₁
  obtain ⟨w₂, rfl⟩ := π.surjective z₂
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply] at h
  rw [hinj h]

theorem isSchemeTheoreticallyDominant_ι {P S Y : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType p] [IsIntegral P]
    (s : S ⟶ Spec (CommRingCat.of k)) (σ : Spec (CommRingCat.of k) ⟶ S) (hσ : σ ≫ s = 𝟙 _)
    [Subsingleton ↥S] (g : Y ⟶ pullback p s) [IsOpenImmersion g]
    (U : Y.Opens) (hU : (U : Set ↥Y).Nonempty) : IsSchemeTheoreticallyDominant U.ι := by
  haveI : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian p
  let q : Y ⟶ P := g ≫ pullback.fst p s
  have hqinj : Function.Injective q :=
    (fst_injective_of_section p s σ hσ).comp g.injective
  have hqopen : IsOpenMap q := q.isOpenMap
  let U₀ : P.Opens := ⟨q '' (U : Set ↥Y), hqopen _ U.isOpen⟩
  have hU₀ : ((U₀ : P.Opens) : Set ↥P).Nonempty := hU.image _
  haveI : IsDominant U₀.ι := by
    rw [isDominant_iff]
    rw [show ⇑U₀.ι = fun z => (U₀.ι : _) z from rfl]
    have : Set.range U₀.ι = (U₀ : Set ↥P) := Scheme.Opens.range_ι U₀
    rw [DenseRange, this]
    exact U₀.isOpen.dense hU₀
  haveI : IsSchemeTheoreticallyDominant U₀.ι := IsSchemeTheoreticallyDominant.of_isDominant _
  have H : IsSchemeTheoreticallyDominant (q ⁻¹ᵁ U₀).ι :=
    IsSchemeTheoreticallyDominant.of_isPullback (isPullback_morphismRestrict q U₀)
  have hUeq : q ⁻¹ᵁ U₀ = U := by
    ext z
    constructor
    · rintro ⟨z', hz', e⟩
      rwa [← hqinj e]
    · intro hz
      exact ⟨z, hz, rfl⟩
  rwa [hUeq] at H

end OnePoint

section Jets

theorem exists_jet_factor {X P : Scheme.{u}} (π : X ⟶ P) (ξ : ↥X) (y : ↥P) (hy : π ξ = y)
    (n : ℕ) :
    ∃ g : Spec (CommRingCat.of (X.presheaf.stalk ξ ⧸
          IsLocalRing.maximalIdeal (X.presheaf.stalk ξ) ^ n)) ⟶
        Spec (CommRingCat.of (P.presheaf.stalk y ⧸ IsLocalRing.maximalIdeal (P.presheaf.stalk y) ^ n)),
      g ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
          (IsLocalRing.maximalIdeal (P.presheaf.stalk y) ^ n))) ≫ P.fromSpecStalk y =
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
          (IsLocalRing.maximalIdeal (X.presheaf.stalk ξ) ^ n))) ≫ X.fromSpecStalk ξ ≫ π := by
  subst hy
  have hle : IsLocalRing.maximalIdeal (P.presheaf.stalk (π ξ)) ^ n ≤
      (IsLocalRing.maximalIdeal (X.presheaf.stalk ξ) ^ n).comap (π.stalkMap ξ).hom := by
    refine le_trans (Ideal.pow_right_mono ?_ n) (Ideal.le_comap_pow _ n)
    intro a ha
    exact map_nonunit (π.stalkMap ξ).hom a ha
  refine ⟨Spec.map (CommRingCat.ofHom (Ideal.quotientMap _ (π.stalkMap ξ).hom hle)), ?_⟩
  have e1 : Spec.map (CommRingCat.ofHom (Ideal.quotientMap _ (π.stalkMap ξ).hom hle)) ≫
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
        (IsLocalRing.maximalIdeal (P.presheaf.stalk (π ξ)) ^ n))) =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
        (IsLocalRing.maximalIdeal (X.presheaf.stalk ξ) ^ n))) ≫ Spec.map (π.stalkMap ξ) := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
  have e2 : Spec.map (π.stalkMap ξ) ≫ P.fromSpecStalk (π ξ) = X.fromSpecStalk ξ ≫ π :=
    Scheme.SpecMap_stalkMap_fromSpecStalk π
  calc _ = (Spec.map (CommRingCat.ofHom (Ideal.quotientMap _ (π.stalkMap ξ).hom hle)) ≫
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
        (IsLocalRing.maximalIdeal (P.presheaf.stalk (π ξ)) ^ n)))) ≫ P.fromSpecStalk (π ξ) :=
        (Category.assoc _ _ _).symm
    _ = (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
        (IsLocalRing.maximalIdeal (X.presheaf.stalk ξ) ^ n))) ≫ Spec.map (π.stalkMap ξ)) ≫
          P.fromSpecStalk (π ξ) := e1 =≫ _
    _ = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
        (IsLocalRing.maximalIdeal (X.presheaf.stalk ξ) ^ n))) ≫ (Spec.map (π.stalkMap ξ) ≫
          P.fromSpecStalk (π ξ)) := Category.assoc _ _ _
    _ = _ := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
        (IsLocalRing.maximalIdeal (X.presheaf.stalk ξ) ^ n))) ≫= e2

end Jets

section Law

variable {k : Type u} [Field k] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)}

theorem inv_natural (L : RelativeGroupLaw k f) {T T' : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of k)) (t' : T' ⟶ Spec (CommRingCat.of k)) (ψ : T' ⟶ T)
    (hψ : ψ ≫ t = t') (x : SchemeHomOver t f) :
    GoodReductionJacobian.schemeHomOverComp ψ hψ (L.inv t x) =
      L.inv t' (GoodReductionJacobian.schemeHomOverComp ψ hψ x) := by
  set y := GoodReductionJacobian.schemeHomOverComp ψ hψ x with hy
  set z := GoodReductionJacobian.schemeHomOverComp ψ hψ (L.inv t x) with hz
  have h : L.mul t' z y = L.one t' := by
    rw [hz, hy, ← L.mul_natural, L.inv_mul_cancel, L.one_natural]
  calc z = L.mul t' z (L.one t') := (L.mul_one t' z).symm
    _ = L.mul t' z (L.mul t' y (L.inv t' y)) := by rw [L.mul_inv_cancel]
    _ = L.mul t' (L.mul t' z y) (L.inv t' y) := by rw [L.mul_assoc]
    _ = L.inv t' y := by rw [h, L.one_mul]

theorem eq_one_of_mul_eq (L : RelativeGroupLaw k f) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of k)) (x g : SchemeHomOver t f) (h : L.mul t x g = g) :
    x = L.one t := by
  calc x = L.mul t x (L.one t) := (L.mul_one t x).symm
    _ = L.mul t x (L.mul t g (L.inv t g)) := by rw [L.mul_inv_cancel]
    _ = L.mul t (L.mul t x g) (L.inv t g) := by rw [L.mul_assoc]
    _ = L.one t := by rw [h, L.mul_inv_cancel]

theorem irreducibleSpace_of_connectedSpace [IsAlgClosed k]
    (f : G ⟶ Spec (CommRingCat.of k)) [QuasiCompact f] [ConnectedSpace ↥G] [Smooth f]
    (L : RelativeGroupLaw k f) : IrreducibleSpace ↥G := by
  obtain ⟨G₀, i, L₀, hoi, -, hirr, hrange, -⟩ :=
    GoodReductionJacobian.RelativeGroupLaw.exists_isOpenImmersion_irreducibleSpace_range_eq_connectedComponent_finiteIndex
      k L
  have hsurj : Function.Surjective i := by
    rw [← Set.range_eq_univ, hrange]
    exact PreconnectedSpace.connectedComponent_eq_univ _
  exact hsurj.irreducibleSpace i.continuous

end Law

section Main

variable {k : Type u} [Field k]

theorem main [IsAlgClosed k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [IsSeparated f] [QuasiCompact f] [ConnectedSpace ↥G] [Smooth f]
    (L : RelativeGroupLaw k f)
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k))
    [IsSeparated p] [LocallyOfFiniteType p] [IsIntegral P]
    (V : G.Opens) [Nonempty (V : Scheme.{u})] (ι : (V : Scheme.{u}) ⟶ P) [IsOpenImmersion ι]
    (hι : ι ≫ p = V.ι ≫ f)
    (a : PartialAction k f p) (hc : a.Compatible L V ι hι)
    (P₀ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) p)
    {T : Scheme.{u}} [Subsingleton ↥T] (t : T ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType t]
    (x : SchemeHomOver t f)
    (hx : ∀ (n : ℕ)
      (jn : Spec (CommRingCat.of (P.presheaf.stalk (P₀.1.base (IsLocalRing.closedPoint k)) ⧸
          IsLocalRing.maximalIdeal (P.presheaf.stalk (P₀.1.base (IsLocalRing.closedPoint k))) ^ n))
          ⟶ P),
      jn = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk _)) ≫ P.fromSpecStalk _ →
      ∃ hd : a.Defined
          (GoodReductionJacobian.schemeHomOverComp (pullback.fst t (jn ≫ p)) rfl x :
            SchemeHomOver (pullback.fst t (jn ≫ p) ≫ t) f)
          (⟨pullback.snd t (jn ≫ p) ≫ jn, by rw [Category.assoc, pullback.condition]⟩ :
            SchemeHomOver (pullback.fst t (jn ≫ p) ≫ t) p),
        (a.act _ _ hd).1 = pullback.snd t (jn ≫ p) ≫ jn) :
    x = L.one t := by

  rcases isEmpty_or_nonempty ↥T with hT | ⟨⟨τ₀⟩⟩
  · exact Subtype.ext ((isInitialOfIsEmpty (X := T)).hom_ext _ _)

  haveI : IrreducibleSpace ↥G := irreducibleSpace_of_connectedSpace f L
  haveI : JacobsonSpace ↥G := LocallyOfFiniteType.jacobsonSpace f

  have hτ₀c : IsClosed ({τ₀} : Set ↥T) := by
    have : ({τ₀} : Set ↥T) = Set.univ := Set.eq_univ_of_forall fun z => Subsingleton.elim z τ₀
    rw [this]; exact isClosed_univ
  let τ : Spec (CommRingCat.of k) ⟶ T := pointOfClosedPoint t τ₀ hτ₀c
  have hτt : τ ≫ t = 𝟙 _ := pointOfClosedPoint_comp t τ₀ hτ₀c
  have hτpt : ∀ z : ↥(Spec (CommRingCat.of k)), τ z = τ₀ := pointOfClosedPoint_apply t τ₀ hτ₀c
  have hpt : ∀ z : ↥T, z = τ (IsLocalRing.closedPoint k) := fun z =>
    (Subsingleton.elim _ _)

  set y : ↥P := P₀.1.base (IsLocalRing.closedPoint k) with hy_def
  set O := P.presheaf.stalk y with hO_def

  let X' : Scheme.{u} := pullback p t
  let Φ : X' ⟶ pullback f p :=
    pullback.lift (pullback.snd p t ≫ x.1) (pullback.fst p t)
      (by rw [Category.assoc, x.2]; exact pullback.condition.symm)
  have hΦ_fst : Φ ≫ pullback.fst f p = pullback.snd p t ≫ x.1 := pullback.lift_fst _ _ _
  have hΦ_snd : Φ ≫ pullback.snd f p = pullback.fst p t := pullback.lift_snd _ _ _
  let D : X'.Opens := Φ ⁻¹ᵁ a.dom
  let Xd : Scheme.{u} := D
  let Φ' : Xd ⟶ (a.dom : Scheme.{u}) := Φ ∣_ a.dom
  have hΦ' : Φ' ≫ a.dom.ι = D.ι ≫ Φ := morphismRestrict_ι Φ a.dom
  obtain ⟨actx, hactx⟩ : ∃ m : Xd ⟶ P, m = Φ' ≫ a.hom := ⟨_, rfl⟩
  obtain ⟨prx, hprx⟩ : ∃ m : Xd ⟶ P, m = D.ι ≫ pullback.fst p t := ⟨_, rfl⟩
  have hover : actx ≫ p = prx ≫ p := by
    rw [hactx, hprx, Category.assoc, a.hom_comp, ← Category.assoc Φ', hΦ', Category.assoc,
      Category.assoc, ← Category.assoc Φ, hΦ_snd]

  have hread : ∀ {T' : Scheme.{u}} {t' : T' ⟶ Spec (CommRingCat.of k)}
      (γ : SchemeHomOver t' f) (z : SchemeHomOver t' p) (ζ : T' ⟶ X')
      (hζ : ζ ≫ Φ = pair γ z) (hd : a.Defined γ z),
      ∃ ζ' : T' ⟶ Xd, ζ' ≫ D.ι = ζ ∧ (a.act γ z hd).1 = ζ' ≫ actx := by
    intro T' t' γ z ζ hζ hd
    have hr : Set.range ζ ⊆ (D : Set ↥X') := by
      rintro _ ⟨w, rfl⟩
      show Φ (ζ w) ∈ (a.dom : Set ↥(pullback f p))
      rw [← Scheme.Hom.comp_apply, hζ]
      exact hd ⟨w, rfl⟩
    let ζ' : T' ⟶ Xd := IsOpenImmersion.lift D.ι ζ (by rw [Scheme.Opens.range_ι]; exact hr)
    have hζ' : ζ' ≫ D.ι = ζ := IsOpenImmersion.lift_fac _ _ _
    refine ⟨ζ', hζ', ?_⟩
    have hl : a.liftDom γ z hd = ζ' ≫ Φ' := by
      rw [← cancel_mono a.dom.ι, liftDom_ι, Category.assoc, hΦ', ← Category.assoc, hζ', hζ]
    rw [act_coe, hl, Category.assoc, hactx]

  haveI : IsLocallyNoetherian X' :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd p t ≫ t)
  haveI : IsLocallyNoetherian Xd := inferInstance
  have hdense : ∀ U : Xd.Opens, (U : Set ↥Xd).Nonempty → IsSchemeTheoreticallyDominant U.ι :=
    fun U hU => isSchemeTheoreticallyDominant_ι p t τ hτt D.ι U hU

  let e₀ : O ⟶ CommRingCat.of k := Scheme.stalkClosedPointTo P₀.1
  have he₀ : ∀ b ∈ IsLocalRing.maximalIdeal O, e₀.hom b = 0 := by
    intro b hb
    have h := map_nonunit e₀.hom b hb
    rwa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_ne_zero, not_not] at h
  have hq : ∀ b ∈ IsLocalRing.maximalIdeal O ^ 1, e₀.hom b = 0 := by
    intro b hb
    exact he₀ b (Ideal.pow_le_self one_ne_zero hb)
  let q₁ : (O ⧸ IsLocalRing.maximalIdeal O ^ 1) →+* k := Ideal.Quotient.lift _ e₀.hom hq
  obtain ⟨j1, hj1⟩ : ∃ j : Spec (CommRingCat.of (O ⧸ IsLocalRing.maximalIdeal O ^ 1)) ⟶ P,
      j = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (IsLocalRing.maximalIdeal O ^ 1))) ≫
        P.fromSpecStalk y := ⟨_, rfl⟩
  have hq₁ : Spec.map (CommRingCat.ofHom q₁) ≫ j1 = P₀.1 := by
    have e1 : Spec.map (CommRingCat.ofHom q₁) ≫
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (IsLocalRing.maximalIdeal O ^ 1))) =
        Spec.map e₀ := by
      rw [← Spec.map_comp]
      congr 1
    calc Spec.map (CommRingCat.ofHom q₁) ≫ j1
        = Spec.map (CommRingCat.ofHom q₁) ≫ (Spec.map (CommRingCat.ofHom
            (Ideal.Quotient.mk (IsLocalRing.maximalIdeal O ^ 1))) ≫ P.fromSpecStalk y) := _ ≫= hj1
      _ = (Spec.map (CommRingCat.ofHom q₁) ≫ Spec.map (CommRingCat.ofHom
            (Ideal.Quotient.mk (IsLocalRing.maximalIdeal O ^ 1)))) ≫ P.fromSpecStalk y :=
          (Category.assoc _ _ _).symm
      _ = Spec.map e₀ ≫ P.fromSpecStalk y := e1 =≫ _
      _ = P₀.1 := Scheme.Spec_stalkClosedPointTo_fromSpecStalk P₀.1

  have hw₁ : 𝟙 T ≫ t = (t ≫ Spec.map (CommRingCat.ofHom q₁)) ≫ (j1 ≫ p) := by
    rw [Category.id_comp, Category.assoc, ← Category.assoc (Spec.map _), hq₁, P₀.2,
      Category.comp_id]
  let lam1 : T ⟶ pullback t (j1 ≫ p) := pullback.lift (𝟙 T) (t ≫ Spec.map (CommRingCat.ofHom q₁)) hw₁
  obtain ⟨hd₁, -⟩ := hx 1 j1 hj1

  let P₀T : SchemeHomOver t p := GoodReductionJacobian.schemeHomOverComp t (Category.comp_id t) P₀
  have hP₀T : P₀T.1 = t ≫ P₀.1 := rfl
  have hdef₀ : a.Defined x P₀T := by
    have hpair : pair x P₀T = lam1 ≫ pair
        (GoodReductionJacobian.schemeHomOverComp (pullback.fst t (j1 ≫ p)) rfl x :
          SchemeHomOver (pullback.fst t (j1 ≫ p) ≫ t) f)
        (⟨pullback.snd t (j1 ≫ p) ≫ j1, by rw [Category.assoc, pullback.condition]⟩ :
          SchemeHomOver (pullback.fst t (j1 ≫ p) ≫ t) p) := by
      apply pullback.hom_ext
      · simp only [pair, pullback.lift_fst, Category.assoc, GoodReductionJacobian.schemeHomOverComp_coe]
        rw [← Category.assoc, pullback.lift_fst, Category.id_comp]
      · simp only [pair, pullback.lift_snd, Category.assoc]
        rw [← Category.assoc lam1, pullback.lift_snd, Category.assoc, hq₁, hP₀T]
    intro w hw
    rw [hpair, Scheme.Hom.comp_base] at hw
    obtain ⟨w', rfl⟩ := hw
    exact hd₁ ⟨lam1 w', rfl⟩

  let ζ₀ : T ⟶ X' := pullback.lift (t ≫ P₀.1) (𝟙 T)
    (by rw [Category.assoc, P₀.2, Category.comp_id, Category.id_comp])
  have hζ₀Φ : ζ₀ ≫ Φ = pair x P₀T := by
    apply pullback.hom_ext
    · rw [Category.assoc, hΦ_fst, ← Category.assoc, pullback.lift_snd, Category.id_comp,
        pullback.lift_fst]
    · rw [Category.assoc, hΦ_snd, pullback.lift_fst, pullback.lift_snd, hP₀T]
  obtain ⟨ζ₀', hζ₀', -⟩ := hread x P₀T ζ₀ hζ₀Φ hdef₀
  let ξ : ↥Xd := ζ₀' τ₀
  have hξ : prx ξ = y := by
    show prx (ζ₀' τ₀) = y
    rw [← Scheme.Hom.comp_apply, hprx, ← Category.assoc, hζ₀', pullback.lift_fst,
      Scheme.Hom.comp_apply, hy_def]
    congr 1
    exact Subsingleton.elim _ _

  have hjets : ∀ n : ℕ,
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
          (IsLocalRing.maximalIdeal (Xd.presheaf.stalk ξ) ^ n))) ≫ Xd.fromSpecStalk ξ ≫ actx =
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
          (IsLocalRing.maximalIdeal (Xd.presheaf.stalk ξ) ^ n))) ≫ Xd.fromSpecStalk ξ ≫ prx := by
    intro n
    obtain ⟨g, hg⟩ := exists_jet_factor prx ξ y hξ n
    obtain ⟨jn, hjn⟩ : ∃ j : Spec (CommRingCat.of (O ⧸ IsLocalRing.maximalIdeal O ^ n)) ⟶ P,
        j = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (IsLocalRing.maximalIdeal O ^ n))) ≫
          P.fromSpecStalk y := ⟨_, rfl⟩
    obtain ⟨sn, hsn⟩ : ∃ s : Spec (CommRingCat.of (Xd.presheaf.stalk ξ ⧸
        IsLocalRing.maximalIdeal (Xd.presheaf.stalk ξ) ^ n)) ⟶ Xd,
        s = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
          (IsLocalRing.maximalIdeal (Xd.presheaf.stalk ξ) ^ n))) ≫ Xd.fromSpecStalk ξ := ⟨_, rfl⟩
    have hg' : g ≫ jn = sn ≫ prx := by rw [hjn, hsn, Category.assoc]; exact hg

    have hwσ : (sn ≫ D.ι ≫ pullback.snd p t) ≫ t = g ≫ (jn ≫ p) := by
      rw [← Category.assoc g, hg', hprx]
      simp only [Category.assoc]
      rw [pullback.condition]
    let σ : _ ⟶ pullback t (jn ≫ p) := pullback.lift (sn ≫ D.ι ≫ pullback.snd p t) g hwσ
    obtain ⟨hd, hact⟩ := hx n jn hjn
    have hpair : σ ≫ pair
        (GoodReductionJacobian.schemeHomOverComp (pullback.fst t (jn ≫ p)) rfl x :
          SchemeHomOver (pullback.fst t (jn ≫ p) ≫ t) f)
        (⟨pullback.snd t (jn ≫ p) ≫ jn, by rw [Category.assoc, pullback.condition]⟩ :
          SchemeHomOver (pullback.fst t (jn ≫ p) ≫ t) p) = sn ≫ D.ι ≫ Φ := by
      apply pullback.hom_ext
      · simp only [pair, Category.assoc, pullback.lift_fst, GoodReductionJacobian.schemeHomOverComp_coe]
        rw [← Category.assoc σ, pullback.lift_fst, hΦ_fst]
        simp only [Category.assoc]
      · simp only [pair, Category.assoc, pullback.lift_snd]
        rw [← Category.assoc σ, pullback.lift_snd, hg', hΦ_snd, hprx]
    have hl : σ ≫ a.liftDom _ _ hd = sn ≫ Φ' := by
      rw [← cancel_mono a.dom.ι, Category.assoc, liftDom_ι, hpair, Category.assoc, hΦ']
    have key : sn ≫ actx = sn ≫ prx := by
      calc sn ≫ actx = (sn ≫ Φ') ≫ a.hom := by rw [hactx, Category.assoc]
        _ = σ ≫ (a.act _ _ hd).1 := by rw [← hl, act_coe, Category.assoc]
        _ = σ ≫ pullback.snd t (jn ≫ p) ≫ jn := by rw [hact]
        _ = g ≫ jn := by rw [← Category.assoc, pullback.lift_snd]
        _ = sn ≫ prx := hg'
    rw [hsn, Category.assoc, Category.assoc] at key
    exact key

  have hagree : actx = prx :=
    AlgebraicGeometry.eq_of_forall_specMap_quotient_maximalIdeal_pow_comp_eq_of_isSchemeTheoreticallyDominant
      hdense actx prx p hover ξ hjets

  let ek : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of k) := 𝟙 _
  let x₀ : SchemeHomOver ek f := ⟨τ ≫ x.1, by rw [Category.assoc, x.2, hτt]⟩
  let x₀G : SchemeHomOver f f := GoodReductionJacobian.schemeHomOverComp f (Category.comp_id f) x₀
  let uG : SchemeHomOver f f := ⟨𝟙 G, Category.id_comp f⟩
  let ψ : G ⟶ G := (L.mul f x₀G uG).1
  have hψ : ∀ z : SchemeHomOver ek f,
      GoodReductionJacobian.schemeHomOverComp z.1 z.2 (L.mul f x₀G uG) = L.mul ek x₀ z := by
    intro z
    have h1 : GoodReductionJacobian.schemeHomOverComp z.1 z.2 x₀G = x₀ := by
      apply Subtype.ext
      simp only [GoodReductionJacobian.schemeHomOverComp_coe, x₀G]
      rw [← Category.assoc, z.2, Category.id_comp]
    have h2 : GoodReductionJacobian.schemeHomOverComp z.1 z.2 uG = z :=
      Subtype.ext (Category.comp_id _)
    rw [L.mul_natural, h1, h2]
  have hψpt : ∀ z : SchemeHomOver ek f,
      ψ (z.1 (IsLocalRing.closedPoint k)) = (L.mul ek x₀ z).1 (IsLocalRing.closedPoint k) := by
    intro z
    have h := congrArg (fun φ : SchemeHomOver ek f => φ.1 (IsLocalRing.closedPoint k)) (hψ z)
    simpa only [GoodReductionJacobian.schemeHomOverComp_coe, Scheme.Hom.comp_apply] using h

  have hVne : ((V : G.Opens) : Set ↥G).Nonempty := by
    rw [← Scheme.Opens.range_ι V]
    exact Set.range_nonempty _
  obtain ⟨g₁, hg₁V, hg₁c⟩ := nonempty_inter_closedPoints hVne V.isOpen.isLocallyClosed
  let v₁ : SchemeHomOver ek f := ⟨pointOfClosedPoint f g₁ hg₁c, pointOfClosedPoint_comp f g₁ hg₁c⟩
  have hv₁pt : v₁.1 (IsLocalRing.closedPoint k) = g₁ := pointOfClosedPoint_apply f g₁ hg₁c _

  have hU : ((V ⊓ ψ ⁻¹ᵁ V : G.Opens) : Set ↥G).Nonempty := by
    have h2 : ((ψ ⁻¹ᵁ V : G.Opens) : Set ↥G).Nonempty := by
      refine ⟨(L.mul ek (L.inv ek x₀) v₁).1 (IsLocalRing.closedPoint k), ?_⟩
      show ψ _ ∈ V
      rw [hψpt, ← L.mul_assoc, L.mul_inv_cancel, L.one_mul, hv₁pt]
      exact hg₁V
    exact nonempty_preirreducible_inter V.isOpen (ψ ⁻¹ᵁ V).isOpen hVne h2
  obtain ⟨g₀, hg₀U, hg₀c⟩ := nonempty_inter_closedPoints hU (V ⊓ ψ ⁻¹ᵁ V).isOpen.isLocallyClosed
  let v₀ : SchemeHomOver ek f := ⟨pointOfClosedPoint f g₀ hg₀c, pointOfClosedPoint_comp f g₀ hg₀c⟩
  have hv₀pt : v₀.1 (IsLocalRing.closedPoint k) = g₀ := pointOfClosedPoint_apply f g₀ hg₀c _
  have hv₀V : v₀.1 (IsLocalRing.closedPoint k) ∈ V := by rw [hv₀pt]; exact hg₀U.1
  have hxv₀V : (L.mul ek x₀ v₀).1 (IsLocalRing.closedPoint k) ∈ V := by
    rw [← hψpt, hv₀pt]
    exact hg₀U.2

  let vT : SchemeHomOver t f := GoodReductionJacobian.schemeHomOverComp t (Category.comp_id t) v₀
  let wT : SchemeHomOver t f := L.mul t x vT
  have hτx : GoodReductionJacobian.schemeHomOverComp τ hτt x = x₀ := Subtype.ext rfl
  have hτv : GoodReductionJacobian.schemeHomOverComp τ hτt vT = v₀ := by
    apply Subtype.ext
    simp only [GoodReductionJacobian.schemeHomOverComp_coe, vT]
    rw [← Category.assoc, hτt, Category.id_comp]
  have hτw : GoodReductionJacobian.schemeHomOverComp τ hτt wT = L.mul ek x₀ v₀ := by
    simp only [wT]
    rw [L.mul_natural, hτx, hτv]
  have hval : ∀ (g : SchemeHomOver t f) (z : ↥T),
      g.1 z = (GoodReductionJacobian.schemeHomOverComp τ hτt g).1 (IsLocalRing.closedPoint k) := by
    intro g z
    rw [GoodReductionJacobian.schemeHomOverComp_coe, Scheme.Hom.comp_apply, hτpt, hpt z, hτpt]
  have hvT : Set.range vT.1 ⊆ (V : Set ↥G) := by
    rintro _ ⟨z, rfl⟩
    rw [hval, hτv]; exact hv₀V
  have hwT : Set.range wT.1 ⊆ (V : Set ↥G) := by
    rintro _ ⟨z, rfl⟩
    rw [hval, hτw]; exact hxv₀V
  let v : SchemeHomOver t (V.ι ≫ f) :=
    ⟨IsOpenImmersion.lift V.ι vT.1 (by rw [Scheme.Opens.range_ι]; exact hvT), by
      rw [← Category.assoc, IsOpenImmersion.lift_fac]; exact vT.2⟩
  let w : SchemeHomOver t (V.ι ≫ f) :=
    ⟨IsOpenImmersion.lift V.ι wT.1 (by rw [Scheme.Opens.range_ι]; exact hwT), by
      rw [← Category.assoc, IsOpenImmersion.lift_fac]; exact wT.2⟩
  have hvι : NeronModelInfra.schemeHomOverComp v (⟨V.ι, rfl⟩ : SchemeHomOver (V.ι ≫ f) f) = vT :=
    Subtype.ext (IsOpenImmersion.lift_fac _ _ _)
  have hwι : NeronModelInfra.schemeHomOverComp w (⟨V.ι, rfl⟩ : SchemeHomOver (V.ι ≫ f) f) = wT :=
    Subtype.ext (IsOpenImmersion.lift_fac _ _ _)
  have hvw : NeronModelInfra.schemeHomOverComp w (⟨V.ι, rfl⟩ : SchemeHomOver (V.ι ≫ f) f) =
      L.mul t x (NeronModelInfra.schemeHomOverComp v (⟨V.ι, rfl⟩ : SchemeHomOver (V.ι ≫ f) f)) := by
    rw [hwι, hvι]

  obtain ⟨hd, hcomp⟩ := hc t x v w hvw
  let ζv : T ⟶ X' := pullback.lift (v.1 ≫ ι) (𝟙 T)
    (by rw [Category.assoc, hι, ← Category.assoc, IsOpenImmersion.lift_fac, Category.id_comp]
        exact vT.2)
  have hζvΦ : ζv ≫ Φ = pair x (modelPoint ι hι v) := by
    apply pullback.hom_ext
    · rw [Category.assoc, hΦ_fst, ← Category.assoc, pullback.lift_snd, Category.id_comp,
        pullback.lift_fst]
    · rw [Category.assoc, hΦ_snd, pullback.lift_fst, pullback.lift_snd, modelPoint_coe]
  obtain ⟨ζv', hζv', hactv⟩ := hread x (modelPoint ι hι v) ζv hζvΦ hd
  have htriv : (a.act x (modelPoint ι hι v) hd).1 = v.1 ≫ ι := by
    rw [hactv, hagree, hprx, ← Category.assoc, hζv', pullback.lift_fst]
  have hwv : w.1 = v.1 := by
    rw [← cancel_mono ι, ← htriv, hcomp, modelPoint_coe]
  have hwTvT : L.mul t x vT = vT := by
    show wT = vT
    rw [← hwι, ← hvι, show w = v from Subtype.ext hwv]
  exact eq_one_of_mul_eq L t x vT hwTvT

end Main

end GoodReductionJacobian.PartialAction.JetFaithfulness

theorem solution
    (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [IsSeparated f] [QuasiCompact f] [ConnectedSpace G] [Smooth f]
    (L : RelativeGroupLaw k f)
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k))
    [IsSeparated p] [LocallyOfFiniteType p] [IsIntegral P]
    (V : G.Opens) [Nonempty (V : Scheme.{u})] (ι : (V : Scheme.{u}) ⟶ P) [IsOpenImmersion ι]
    (hι : ι ≫ p = V.ι ≫ f)
    (a : PartialAction k f p) (hc : a.Compatible L V ι hι)
    (P₀ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) p)
    {T : Scheme.{u}} [Subsingleton ↥T] (t : T ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType t]
    (x : SchemeHomOver t f)
    (hx : ∀ (n : ℕ)
      (jn : Spec (CommRingCat.of (P.presheaf.stalk (P₀.1.base (IsLocalRing.closedPoint k)) ⧸
          IsLocalRing.maximalIdeal (P.presheaf.stalk (P₀.1.base (IsLocalRing.closedPoint k))) ^ n))
          ⟶ P),
      jn = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk _)) ≫ P.fromSpecStalk _ →
      ∃ hd : a.Defined
          (GoodReductionJacobian.schemeHomOverComp (pullback.fst t (jn ≫ p)) rfl x :
            SchemeHomOver (pullback.fst t (jn ≫ p) ≫ t) f)
          (⟨pullback.snd t (jn ≫ p) ≫ jn, by rw [Category.assoc, pullback.condition]⟩ :
            SchemeHomOver (pullback.fst t (jn ≫ p) ≫ t) p),
        (a.act _ _ hd).1 = pullback.snd t (jn ≫ p) ≫ jn) :
    x = L.one t :=
  GoodReductionJacobian.PartialAction.JetFaithfulness.main f L p V ι hι a hc P₀ t x hx
end S_GoodReductionJacobian_PartialAction_eq_one_of_forall_act_jet_eq_of_subsingleton
end FermatProofs
end
section
attribute [-simp] GoodReductionJacobian.RelativeGroupLaw.nsmul_zero GoodReductionJacobian.RelativeGroupLaw.mem_torsionSubset GoodReductionJacobian.RelativeGroupLaw.nsmul_succ

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem GoodReductionJacobian.PartialAction.eq_one_of_forall_act_jet_eq_of_subsingleton
    (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [IsSeparated f] [QuasiCompact f] [ConnectedSpace G] [Smooth f]
    (L : RelativeGroupLaw k f)
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k))
    [IsSeparated p] [LocallyOfFiniteType p] [IsIntegral P]
    (V : G.Opens) [Nonempty (V : Scheme.{u})] (ι : (V : Scheme.{u}) ⟶ P) [IsOpenImmersion ι]
    (hι : ι ≫ p = V.ι ≫ f)
    (a : PartialAction k f p) (hc : a.Compatible L V ι hι)
    (P₀ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) p)
    {T : Scheme.{u}} [Subsingleton ↥T] (t : T ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType t]
    (x : SchemeHomOver t f)
    (hx : ∀ (n : ℕ)
      (jn : Spec (CommRingCat.of (P.presheaf.stalk (P₀.1.base (IsLocalRing.closedPoint k)) ⧸
          IsLocalRing.maximalIdeal (P.presheaf.stalk (P₀.1.base (IsLocalRing.closedPoint k))) ^ n))
          ⟶ P),
      jn = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk _)) ≫ P.fromSpecStalk _ →
      ∃ hd : a.Defined
          (GoodReductionJacobian.schemeHomOverComp (pullback.fst t (jn ≫ p)) rfl x :
            SchemeHomOver (pullback.fst t (jn ≫ p) ≫ t) f)
          (⟨pullback.snd t (jn ≫ p) ≫ jn, by rw [Category.assoc, pullback.condition]⟩ :
            SchemeHomOver (pullback.fst t (jn ≫ p) ≫ t) p),
        (a.act _ _ hd).1 = pullback.snd t (jn ≫ p) ≫ jn) :
    x = L.one t := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_PartialAction_eq_one_of_forall_act_jet_eq_of_subsingleton.solution
end
