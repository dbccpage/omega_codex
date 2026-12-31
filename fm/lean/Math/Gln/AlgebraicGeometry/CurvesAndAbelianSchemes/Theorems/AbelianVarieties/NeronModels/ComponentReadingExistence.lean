import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.NeronModel.TopFormOrder
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.RelativeGroupLaw
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.NeronModel.WeakNeronModel
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheafOfModules.PresheafExteriorPower
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.Determinant
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.SectionsTensor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.KaehlerModule
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.NeronModel.MinimalComponentReadings
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.NeronModels.StalkIndexOneExtension
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.SmoothRelativeDimension.OfGenericFibre
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.TopFormOrder.NeronBasisTopFormGenerates
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Differentials.TopDifferentialsAffineSections
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Differentials.KaehlerLocalBasis
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Differentials.KaehlerAffineSections
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Smooth.Reduced
section
namespace FermatProofs.S_AlgebraicGeometry_SmoothOfRelativeDimension_nonempty_basis_kaehlerDifferential_stalk_of_fromSpecStalk_comp_eq

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry

theorem solution
    {R : Type u} [CommRing R] {Y : Scheme.{u}} (f : Y ⟶ Spec (CommRingCat.of R))
    (n : ℕ) [SmoothOfRelativeDimension n f] (y : Y)
    [Algebra R (Y.presheaf.stalk y)]
    (halg : Y.fromSpecStalk y ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R (Y.presheaf.stalk y)))) :
    Nonempty (Module.Basis (Fin n) (Y.presheaf.stalk y) (Ω[Y.presheaf.stalk y⁄R])) := by
  classical

  obtain ⟨U, hU, V, hV, hyV, e, hf⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := n) (f := f) y

  obtain ⟨r, s, hys, e₁, hf₁⟩ := exists_basicOpen_le_appLE_of_appLE_of_isAffine
    (RingHom.isStandardSmoothOfRelativeDimension_stableUnderCompositionWithLocalizationAway n).right
    (RingHom.isStandardSmoothOfRelativeDimension_localizationPreserves n).away
    y ⟨⊤, isAffineOpen_top _⟩ ⟨U, hU⟩ ⟨V, hV⟩ ⟨V, hV⟩ hyV hyV e hf (by trivial)
  set W : Y.Opens := Y.basicOpen s with hW
  have hWaff : IsAffineOpen W := hV.basicOpen s
  have hyW : y ∈ W := hys
  have eW : W ≤ f ⁻¹ᵁ (⊤ : (Spec (CommRingCat.of R)).Opens) := fun x _ => by simp

  letI algA : Algebra R Γ(Y, W) := ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appLE ⊤ W eW).hom.toAlgebra

  letI algAs : Algebra Γ(Y, W) (Y.presheaf.stalk y) := Y.presheaf.algebra_section_stalk ⟨y, hyW⟩
  have hpin : CommRingCat.ofHom (algebraMap R (Y.presheaf.stalk y)) =
      (Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop ≫ Y.presheaf.germ ⊤ y trivial := by
    have h := congrArg Scheme.Hom.appTop halg
    rw [Scheme.Hom.comp_appTop, Scheme.fromSpecStalk_appTop] at h

    have h' := congrArg (fun k => (Scheme.ΓSpecIso (.of R)).inv ≫ k ≫ (Scheme.ΓSpecIso (Y.presheaf.stalk y)).hom) h
    simp only [Category.assoc] at h'
    rw [← Scheme.ΓSpecIso_inv_naturality_assoc] at h'
    simpa using h'.symm
  haveI : IsScalarTower R Γ(Y, W) (Y.presheaf.stalk y) := IsScalarTower.of_algebraMap_eq fun a => by
    show (CommRingCat.ofHom (algebraMap R (Y.presheaf.stalk y))).hom a =
      (Y.presheaf.germ W y hyW).hom (((Scheme.ΓSpecIso (.of R)).inv ≫ f.appLE ⊤ W eW).hom a)
    rw [hpin, ← CommRingCat.comp_apply, Category.assoc, Scheme.Hom.appLE, Category.assoc,
      TopCat.Presheaf.germ_res]
    rfl

  have hstd : Algebra.IsStandardSmoothOfRelativeDimension n R Γ(Y, W) := by
    have h₁ := (RingHom.isStandardSmoothOfRelativeDimension_stableUnderCompositionWithLocalizationAway n).left
      _ r _ hf₁
    rw [RingHom.algebraMap_toAlgebra, ← CommRingCat.hom_comp, Scheme.Hom.map_appLE] at h₁
    have h₂ : (f.appLE ⊤ W eW).hom.IsStandardSmoothOfRelativeDimension n := h₁
    have h₃ := ((RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := n)).cancel_left_isIso
      (Scheme.ΓSpecIso (.of R)).inv (f.appLE ⊤ W eW)).mpr h₂
    rw [← CommRingCat.hom_comp] at h₃
    exact h₃
  haveI := hstd
  haveI : Algebra.IsStandardSmooth R Γ(Y, W) := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth n
  haveI : Nontrivial Γ(Y, W) := (algebraMap Γ(Y, W) (Y.presheaf.stalk y)).domain_nontrivial
  have hrank : Module.rank Γ(Y, W) Ω[Γ(Y, W)⁄R] = n :=
    Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential n
  haveI : Module.Finite Γ(Y, W) Ω[Γ(Y, W)⁄R] := Module.finite_of_rank_eq_nat hrank
  let bA : Module.Basis (Fin n) Γ(Y, W) Ω[Γ(Y, W)⁄R] :=
    Module.finBasisOfFinrankEq _ _ (Module.finrank_eq_of_rank_eq hrank)

  haveI := hWaff.isLocalization_stalk ⟨y, hyW⟩
  exact ⟨bA.ofIsLocalizedModule (Y.presheaf.stalk y) (hWaff.primeIdealOf ⟨y, hyW⟩).asIdeal.primeCompl
    (KaehlerDifferential.map R R Γ(Y, W) (Y.presheaf.stalk y))⟩
end S_AlgebraicGeometry_SmoothOfRelativeDimension_nonempty_basis_kaehlerDifferential_stalk_of_fromSpecStalk_comp_eq
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry

theorem AlgebraicGeometry.SmoothOfRelativeDimension.nonempty_basis_kaehlerDifferential_stalk_of_fromSpecStalk_comp_eq
    {R : Type u} [CommRing R] {Y : Scheme.{u}} (f : Y ⟶ Spec (CommRingCat.of R))
    (n : ℕ) [SmoothOfRelativeDimension n f] (y : Y)
    [Algebra R (Y.presheaf.stalk y)]
    (halg : Y.fromSpecStalk y ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R (Y.presheaf.stalk y)))) :
    Nonempty (Module.Basis (Fin n) (Y.presheaf.stalk y) (Ω[Y.presheaf.stalk y⁄R])) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_SmoothOfRelativeDimension_nonempty_basis_kaehlerDifferential_stalk_of_fromSpecStalk_comp_eq.solution
end
section
namespace FermatProofs.TopFormMapNonvanishing

set_option autoImplicit false

universe u

open NeronModelInfra NeronModelInfra.TopFormOrder

namespace TopFormFrameNonvanishing

theorem orderEmbedding_fin_eq_id {d : ℕ} (f : Fin d ↪o Fin d) : (f : Fin d → Fin d) = id := by
  have hs : Function.Surjective f := Finite.surjective_of_injective f.injective
  have h1 : Set.range (f : Fin d → Fin d) = Set.range (id : Fin d → Fin d) := by
    rw [Set.range_id, Set.range_eq_univ.mpr hs]
  exact (f.strictMono.range_inj strictMono_id).mp h1

theorem exists_smul_ιMulti_and_smul_injective {A M : Type u} [CommRing A] [AddCommGroup M] [Module A M]
    (d : ℕ) (b : Module.Basis (Fin d) A M) :
    (∀ η : ⋀[A]^d M, ∃ c : A, η = c • exteriorPower.ιMulti A d b) ∧
      ∀ c c' : A, c • exteriorPower.ιMulti A d b = c' • exteriorPower.ιMulti A d b → c = c' := by
  classical
  let B := b.exteriorPower d
  let s₀ : Set.powersetCard (Fin d) d := ⟨Finset.univ, by simp [Set.powersetCard]⟩
  have hs : ∀ s : Set.powersetCard (Fin d) d, s = s₀ := by
    intro s
    apply Subtype.ext
    show s.val = Finset.univ
    exact Finset.eq_univ_of_card s.val (by rw [Fintype.card_fin]; exact s.prop)
  have hB : B s₀ = exteriorPower.ιMulti A d b := by
    rw [show B s₀ = exteriorPower.ιMulti_family A d b s₀ from exteriorPower.basis_apply A d b s₀]
    unfold exteriorPower.ιMulti_family
    congr 1
    funext i
    show b ((Set.powersetCard.ofFinEmbEquiv.symm s₀ : Fin d ↪o Fin d) i) = b i
    rw [orderEmbedding_fin_eq_id]
    rfl
  refine ⟨fun η => ⟨B.repr η s₀, ?_⟩, fun c c' hc => ?_⟩
  · rw [← hB]
    conv_lhs => rw [← B.sum_repr η]
    rw [Fintype.sum_eq_single s₀ (fun s hs' => absurd (hs s) hs')]
  · rw [← hB] at hc
    have h := congrArg (fun x => B.repr x s₀) hc
    simpa [B.repr_self] using h

set_option backward.isDefEq.respectTransparency false in
theorem main
    (K A F : Type u) [Field K] [CommRing A] [Algebra K A] [Field F] [Algebra A F] [Algebra K F]
    [IsScalarTower K A F] (M : Submonoid A) [IsLocalization M F]
    (d : ℕ) (b : Module.Basis (Fin d) A (Ω[A⁄K]))
    (ω : ⋀[A]^d (Ω[A⁄K])) (hω : Function.Bijective fun g : A => g • ω) :
    topFormMap K K A F d ω ≠ 0 := by
  classical
  letI instA := moduleAlong A F (⋀[F]^d (Ω[F⁄K]))
  haveI : IsScalarTower A F (⋀[F]^d (Ω[F⁄K])) := IsScalarTower.of_algebraMap_smul fun _ _ => rfl

  obtain ⟨hspan, hfree⟩ := exists_smul_ιMulti_and_smul_injective d b
  obtain ⟨c, hc⟩ := hspan ω
  obtain ⟨g, hg⟩ := hω.2 (exteriorPower.ιMulti A d b)
  have hgc : g * c = 1 := by
    have h1 : (g * c) • exteriorPower.ιMulti A d b = (1 : A) • exteriorPower.ιMulti A d b := by
      rw [mul_smul, ← hc, one_smul]; exact hg
    exact hfree _ _ h1
  have hcU : IsUnit c := IsUnit.of_mul_eq_one g (by rw [mul_comm]; exact hgc)

  set v : Fin d → Ω[F⁄K] := fun i => KaehlerDifferential.map K K A F (b i) with hv
  have hρ : topFormMap K K A F d (exteriorPower.ιMulti A d b) = exteriorPower.ιMulti F d v := by
    show exteriorPower.alternatingMapLinearEquiv (ιMultiAlong K K A F d) (exteriorPower.ιMulti A d b) = _
    rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    rfl
  haveI : IsLocalizedModule M (KaehlerDifferential.map K K A F) :=
    KaehlerDifferential.isLocalizedModule_map K A F M
  let bF : Module.Basis (Fin d) F (Ω[F⁄K]) := b.ofIsLocalizedModule F M (KaehlerDifferential.map K K A F)
  have hbF : (bF : Fin d → Ω[F⁄K]) = v := by
    funext i
    simp only [bF, Module.Basis.ofIsLocalizedModule_apply, hv]
  obtain ⟨_, hfreeF⟩ := exists_smul_ιMulti_and_smul_injective d bF
  rw [hbF] at hfreeF

  have hω' : topFormMap K K A F d ω = algebraMap A F c • exteriorPower.ιMulti F d v := by
    rw [hc, LinearMap.map_smul, hρ, algebraMap_smul]
  rw [hω']
  intro h0
  have := hfreeF _ 0 (by rw [h0, zero_smul])
  exact (hcU.map (algebraMap A F)).ne_zero this

end TopFormFrameNonvanishing

theorem solution
    (K A F : Type u) [Field K] [CommRing A] [Algebra K A] [Field F] [Algebra A F] [Algebra K F]
    [IsScalarTower K A F] (M : Submonoid A) [IsLocalization M F]
    (d : ℕ) (b : Module.Basis (Fin d) A (Ω[A⁄K]))
    (ω : ⋀[A]^d (Ω[A⁄K])) (hω : Function.Bijective fun g : A => g • ω) :
    NeronModelInfra.TopFormOrder.topFormMap K K A F d ω ≠ 0 :=
  TopFormFrameNonvanishing.main K A F M d b ω hω
end TopFormMapNonvanishing
end FermatProofs
end
section

set_option autoImplicit false

universe u

open NeronModelInfra

theorem NeronModelInfra.TopFormOrder.topFormMap_ne_zero_of_bijective_smul_of_isLocalization
    (K A F : Type u) [Field K] [CommRing A] [Algebra K A] [Field F] [Algebra A F] [Algebra K F]
    [IsScalarTower K A F] (M : Submonoid A) [IsLocalization M F]
    (d : ℕ) (b : Module.Basis (Fin d) A (Ω[A⁄K]))
    (ω : ⋀[A]^d (Ω[A⁄K])) (hω : Function.Bijective fun g : A => g • ω) :
    TopFormOrder.topFormMap K K A F d ω ≠ 0 := by p2m_exact_reverting @_root_.FermatProofs.TopFormMapNonvanishing.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_IsAffineOpen_isLocalization_primeCompl_of_isPreimmersion_of_forall_specializes

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry

theorem solution
    {X : Scheme.{u}} [IsReduced X] {V : X.Opens} (hV : IsAffineOpen V)
    (x : X) (hxV : x ∈ V) (hmax : ∀ y : X, y ⤳ x → y = x)
    (F : Type u) [Field F] (φ : Spec (CommRingCat.of F) ⟶ X) [IsPreimmersion φ]
    (hφx : φ.base (IsLocalRing.closedPoint F) = x)
    [Algebra Γ(X, V) F]
    (hφ : Spec.map (CommRingCat.ofHom (algebraMap Γ(X, V) F)) ≫ hV.fromSpec = φ) :
    IsLocalization (hV.primeIdealOf ⟨x, hxV⟩).asIdeal.primeCompl F := by
  classical

  have hpt : hV.fromSpec.base ((Spec.map (CommRingCat.ofHom (algebraMap Γ(X, V) F))).base (IsLocalRing.closedPoint F)) = x := by
    rw [← hφx, ← hφ]; rfl
  have h𝔭 : hV.primeIdealOf ⟨x, hxV⟩ =
      (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, V) F))).base (IsLocalRing.closedPoint F) := by
    apply hV.fromSpec.isOpenEmbedding.injective
    rw [hpt]
    exact hV.fromSpec_primeIdealOf ⟨x, hxV⟩
  have hmem : ∀ s : Γ(X, V), s ∈ (hV.primeIdealOf ⟨x, hxV⟩).asIdeal ↔ algebraMap Γ(X, V) F s = 0 := by
    intro s
    rw [h𝔭]
    change algebraMap Γ(X, V) F s ∈ IsLocalRing.maximalIdeal F ↔ _
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_ne_zero, not_not]

  haveI : IsPreimmersion (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, V) F)) ≫ hV.fromSpec) := by
    rw [hφ]; infer_instance
  have hpre : IsPreimmersion (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, V) F))) :=
    IsPreimmersion.of_comp _ hV.fromSpec
  have hsos : (algebraMap Γ(X, V) F).SurjectiveOnStalks :=
    ((IsPreimmersion.SpecMap_iff _).mp hpre).2

  set 𝔭 := hV.primeIdealOf ⟨x, hxV⟩ with h𝔭def
  have hkill : ∀ d ∈ 𝔭.asIdeal, ∃ c : 𝔭.asIdeal.primeCompl, (c : Γ(X, V)) * d = 0 := by
    intro d hd
    set L := Localization.AtPrime 𝔭.asIdeal with hL

    have huniq : ∀ Q : Ideal L, Q.IsPrime → Q = IsLocalRing.maximalIdeal L := by
      intro Q hQ
      let q : PrimeSpectrum Γ(X, V) := ⟨Q.comap (algebraMap Γ(X, V) L), Ideal.IsPrime.comap _⟩
      have hq𝔭 : q ≤ 𝔭 := by
        intro s hs
        by_contra hs'
        have hu : IsUnit (algebraMap Γ(X, V) L s) := IsLocalization.map_units L (⟨s, hs'⟩ : 𝔭.asIdeal.primeCompl)
        exact hQ.ne_top (Ideal.eq_top_of_isUnit_mem Q hs hu)
      have hfx : hV.fromSpec.base 𝔭 = x := hV.fromSpec_primeIdealOf ⟨x, hxV⟩
      have hspec : hV.fromSpec.base q ⤳ x := by
        rw [← hfx]
        exact ((PrimeSpectrum.le_iff_specializes q 𝔭).mp hq𝔭).map hV.fromSpec.base.hom.continuous
      have hqx : q = 𝔭 := by
        apply hV.fromSpec.isOpenEmbedding.injective
        rw [hmax _ hspec, hfx]
      apply le_antisymm (IsLocalRing.le_maximalIdeal hQ.ne_top)
      rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_le_iff_le_comap]
      intro s hs
      have hs' : s ∈ q.asIdeal := by rw [hqx]; exact hs
      exact hs'

    have hmax0 : IsLocalRing.maximalIdeal L = ⊥ := by
      rw [eq_bot_iff]
      intro m hm
      have : m ∈ nilradical L := by
        rw [nilradical_eq_sInf, Submodule.mem_sInf]
        intro J hJ
        rw [huniq J hJ]; exact hm
      rw [mem_nilradical] at this
      exact this.eq_zero
    have : algebraMap Γ(X, V) L d = 0 := by
      rw [← Ideal.mem_bot, ← hmax0, ← Localization.AtPrime.map_eq_maximalIdeal]
      exact Ideal.mem_map_of_mem _ hd
    obtain ⟨c, hc⟩ := (IsLocalization.map_eq_zero_iff 𝔭.asIdeal.primeCompl L d).mp this
    exact ⟨c, hc⟩

  constructor; constructor
  · rintro ⟨s, hs⟩
    rw [isUnit_iff_ne_zero]
    exact fun h => hs ((hmem s).mpr h)
  · intro z
    obtain ⟨a, r, c, hc, hr, e⟩ := (RingHom.surjectiveOnStalks_iff_forall_maximal'.mp hsos) ⊥ Ideal.bot_isMaximal z
    have hc0 : c ≠ 0 := fun h => hc (h ▸ Submodule.zero_mem _)
    have hr𝔭 : r ∉ 𝔭.asIdeal := fun h => hr (by rw [(hmem r).mp h]; exact Submodule.zero_mem _)
    refine ⟨(a, ⟨r, hr𝔭⟩), ?_⟩
    show z * algebraMap Γ(X, V) F r = algebraMap Γ(X, V) F a
    have e' : c * (algebraMap Γ(X, V) F r * z) = c * algebraMap Γ(X, V) F a := by rwa [mul_assoc] at e
    have e'' := mul_left_cancel₀ hc0 e'
    rw [mul_comm]; exact e''
  · intro a b hab
    have : a - b ∈ 𝔭.asIdeal := by rw [hmem, map_sub, hab, sub_self]
    obtain ⟨c, hc⟩ := hkill _ this
    refine ⟨c, ?_⟩
    rw [← sub_eq_zero, ← mul_sub, hc]
end S_AlgebraicGeometry_IsAffineOpen_isLocalization_primeCompl_of_isPreimmersion_of_forall_specializes
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry

theorem AlgebraicGeometry.IsAffineOpen.isLocalization_primeCompl_of_isPreimmersion_of_forall_specializes
    {X : Scheme.{u}} [IsReduced X] {V : X.Opens} (hV : IsAffineOpen V)
    (x : X) (hxV : x ∈ V) (hmax : ∀ y : X, y ⤳ x → y = x)
    (F : Type u) [Field F] (φ : Spec (CommRingCat.of F) ⟶ X) [IsPreimmersion φ]
    (hφx : φ.base (IsLocalRing.closedPoint F) = x)
    [Algebra Γ(X, V) F]
    (hφ : Spec.map (CommRingCat.ofHom (algebraMap Γ(X, V) F)) ≫ hV.fromSpec = φ) :
    IsLocalization (hV.primeIdealOf ⟨x, hxV⟩).asIdeal.primeCompl F := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_IsAffineOpen_isLocalization_primeCompl_of_isPreimmersion_of_forall_specializes.solution
end
section
namespace FermatProofs.ComponentReadingDataExistence
attribute [-simp] RegularLocalRingQuotientAscent.dualNumberFst_apply

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

noncomputable section

namespace ComponentReadingExistence

theorem smoothOfRelativeDimension_genericFibre_of_chart
    {R : Type u} [CommRing R] (K : Type u) [Field K] [Algebra R K]
    {XK : Scheme.{u}} (gK : XK ⟶ Spec (CommRingCat.of K)) (d : ℕ) [SmoothOfRelativeDimension d gK]
    {Y : Scheme.{u}} (f : Y ⟶ Spec (CommRingCat.of R))
    (e : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K)) gK) [IsOpenImmersion e.1] :
    SmoothOfRelativeDimension d (pullback.snd f (specGenericFibreInclusion R K)) := by
  rw [← e.2]
  have : SmoothOfRelativeDimension (0 + d) (e.1 ≫ gK) := inferInstance
  simpa using this

theorem injective_algebraMap_of_isIndexOneExtension
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra R O] [IsLocalHom (algebraMap R O)]
    (h : IsIndexOneExtension R O) : Function.Injective (algebraMap R O) := by
  rw [RingHom.injective_iff_ker_eq_bot]

  by_contra hne
  have hprime : (RingHom.ker (algebraMap R O)).IsPrime := RingHom.ker_isPrime _
  have hmax : RingHom.ker (algebraMap R O) = IsLocalRing.maximalIdeal R :=

    IsLocalRing.eq_maximalIdeal (hprime.isMaximal hne)

  have hmap : Ideal.map (algebraMap R O) (IsLocalRing.maximalIdeal R) = ⊥ := by
    rw [← hmax, Ideal.map_eq_bot_iff_le_ker]
  apply IsDiscreteValuationRing.not_a_field O
  rw [← h.map_maximalIdeal, hmap]

theorem exists_omegaU {K : Type u} [Field K] {XK : Scheme.{u}} (gK : XK ⟶ Spec (CommRingCat.of K)) (d : ℕ)
    (ω : Γ(gK.topDifferentials d, ⊤)) (U : XK.Opens) (hU : IsAffineOpen U) :
    ∃ ωU : ⋀[Γ(XK, U)]^d (gK.kaehlerPresheaf.obj (op U)),
      gK.topToSections d U ωU = (gK.topDifferentials d).presheaf.map (homOfLE le_top).op ω :=
  (Scheme.Hom.topToSections_bijective_of_isAffineOpen gK d hU).2 _

section A

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
  {XK : Scheme.{u}} (gK : XK ⟶ Spec (CommRingCat.of K))
  {Y : Scheme.{u}} (f : Y ⟶ Spec (CommRingCat.of R)) [Smooth f] [LocallyOfFiniteType f]
  (e : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K)) gK) [IsOpenImmersion e.1]
  (y : Y) (hy : f.base y = IsLocalRing.closedPoint R)
  (hmax : ∀ y' : Y, y' ⤳ y → f.base y' = IsLocalRing.closedPoint R → y' = y)
  [algR : Algebra R (Y.presheaf.stalk y)]
  (halg : Y.fromSpecStalk y ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R (Y.presheaf.stalk y))))

include f y hy hmax algR halg

theorem stalk_facts : ∃ (_ : IsDomain (Y.presheaf.stalk y)) (_ : IsDiscreteValuationRing (Y.presheaf.stalk y)),
    Function.Injective (algebraMap R (Y.presheaf.stalk y)) := by
  obtain ⟨hdom, hdvr, hloc, hidx⟩ :=
    NeronModelInfra.isIndexOneExtension_stalk_of_smooth_of_forall_specializes f y hy hmax halg
  exact ⟨hdom, hdvr, injective_algebraMap_of_isIndexOneExtension (Y.presheaf.stalk y) hidx⟩

theorem injective_toFrac : Function.Injective (algebraMap R (FractionRing (Y.presheaf.stalk y))) := by
  obtain ⟨hdom, hdvr, hinj⟩ := stalk_facts f y hy hmax halg
  rw [IsScalarTower.algebraMap_eq R (Y.presheaf.stalk y) (FractionRing (Y.presheaf.stalk y))]
  exact (IsFractionRing.injective (Y.presheaf.stalk y) (FractionRing (Y.presheaf.stalk y))).comp hinj

variable [hdomI : IsDomain (Y.presheaf.stalk y)]

include K hdomI

@[reducible] def algK : Algebra K (FractionRing (Y.presheaf.stalk y)) :=
  (IsFractionRing.lift (K := K) (g := algebraMap R (FractionRing (Y.presheaf.stalk y)))
    (injective_toFrac f y hy hmax halg)).toAlgebra

theorem isScalarTower_base_fraction_functionField : letI := algK K f y hy hmax halg
    IsScalarTower R K (FractionRing (Y.presheaf.stalk y)) :=
  letI := algK K f y hy hmax halg
  IsScalarTower.of_algebraMap_eq fun x =>
    (IsFractionRing.lift_algebraMap (K := K) (injective_toFrac f y hy hmax halg) x).symm

include gK e

@[reducible] def xF : letI := algK K f y hy hmax halg; letI := isScalarTower_base_fraction_functionField K f y hy hmax halg
    SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap K (FractionRing (Y.presheaf.stalk y))))) gK :=
  letI := algK K f y hy hmax halg; letI := isScalarTower_base_fraction_functionField K f y hy hmax halg
  NeronModelInfra.schemeHomOverComp
    (NeronModelInfra.pointGenericFibre (K := K) (K' := FractionRing (Y.presheaf.stalk y))
      (⟨Y.fromSpecStalk y, halg⟩ :
        SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R (Y.presheaf.stalk y)))) f)) e

@[reducible] def xpt : XK := (xF K gK f e y hy hmax halg).1.base (IsLocalRing.closedPoint (FractionRing (Y.presheaf.stalk y)))

theorem exists_chart (U₀ : XK.Opens) (hxU₀ : xpt K gK f e y hy hmax halg ∈ U₀) :
    letI := algK K f y hy hmax halg
    ∃ (U : XK.Opens) (hU : IsAffineOpen U) (algU : Algebra Γ(XK, U) (FractionRing (Y.presheaf.stalk y)))
      (_ : letI := gK.sectionsAlgebra U; IsScalarTower K Γ(XK, U) (FractionRing (Y.presheaf.stalk y)))
      (_ : Spec.map (CommRingCat.ofHom (algebraMap Γ(XK, U) (FractionRing (Y.presheaf.stalk y)))) ≫ hU.fromSpec =
        (xF K gK f e y hy hmax halg).1),
      xpt K gK f e y hy hmax halg ∈ U ∧ U ≤ U₀ := by
  letI algK' := algK K f y hy hmax halg
  haveI := isScalarTower_base_fraction_functionField K f y hy hmax halg
  obtain ⟨U'', hUmem, hxU, hUU₀⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp XK.isBasis_affineOpens) hxU₀
  let U : XK.Opens := U''
  have hUaff : IsAffineOpen U := hUmem
  change xpt K gK f e y hy hmax halg ∈ U at hxU
  change U ≤ U₀ at hUU₀

  have hrange : Set.range (xF K gK f e y hy hmax halg).1.base ⊆ Set.range U.ι.base := by
    rintro _ ⟨p, rfl⟩
    rw [Scheme.Opens.range_ι]
    have : p = IsLocalRing.closedPoint (FractionRing (Y.presheaf.stalk y)) := Subsingleton.elim _ _
    rw [this]; exact hxU
  let xU : Spec (CommRingCat.of (FractionRing (Y.presheaf.stalk y))) ⟶ (U : Scheme.{u}) :=
    IsOpenImmersion.lift U.ι (xF K gK f e y hy hmax halg).1 hrange
  have hxU_fac : xU ≫ U.ι = (xF K gK f e y hy hmax halg).1 := IsOpenImmersion.lift_fac U.ι _ hrange
  let φ : Γ(XK, U) ⟶ CommRingCat.of (FractionRing (Y.presheaf.stalk y)) := Spec.homEquiv (xU ≫ hUaff.isoSpec.hom)
  have hφ : Spec.map φ = xU ≫ hUaff.isoSpec.hom := Spec.homEquiv.symm_apply_apply (xU ≫ hUaff.isoSpec.hom)
  letI algU : Algebra Γ(XK, U) (FractionRing (Y.presheaf.stalk y)) := φ.hom.toAlgebra
  have hφ' : CommRingCat.ofHom (algebraMap Γ(XK, U) (FractionRing (Y.presheaf.stalk y))) = φ := rfl
  have hxfac : Spec.map (CommRingCat.ofHom (algebraMap Γ(XK, U) (FractionRing (Y.presheaf.stalk y)))) ≫
      hUaff.fromSpec = (xF K gK f e y hy hmax halg).1 := by
    rw [hφ', hφ, Category.assoc, ← IsAffineOpen.isoSpec_inv_ι, Iso.hom_inv_id_assoc, hxU_fac]

  letI algKU : Algebra K Γ(XK, U) := gK.sectionsAlgebra U
  have halgKU : algebraMap K Γ(XK, U) = ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ gK.appLE ⊤ U le_top).hom :=
    rfl
  have key : (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ gK.appLE ⊤ U le_top ≫ φ =
      CommRingCat.ofHom (algebraMap K (FractionRing (Y.presheaf.stalk y))) := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp, ← (xF K gK f e y hy hmax halg).2, ← hxfac, hφ']
    simp only [Category.assoc]
    rw [← IsAffineOpen.SpecMap_appLE_fromSpec gK (isAffineOpen_top _) hUaff le_top,
      IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv]
  have ecomp : (algebraMap Γ(XK, U) (FractionRing (Y.presheaf.stalk y))).comp (algebraMap K Γ(XK, U)) =
      algebraMap K (FractionRing (Y.presheaf.stalk y)) := by
    have h := congrArg CommRingCat.Hom.hom key
    rw [halgKU]
    first | exact h | (simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_assoc] at h ⊢; exact h)
  haveI towKUF := IsScalarTower.of_algebraMap_eq' (R := K) (S := Γ(XK, U))
    (A := FractionRing (Y.presheaf.stalk y)) ecomp.symm
  exact ⟨U, hUaff, algU, towKUF, hxfac, hxU, hUU₀⟩

end A

theorem topToSections_smul {A : Type u} [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A))
    (d : ℕ) (U : X.Opens) (g : Γ(X, U)) (s : ⋀[Γ(X, U)]^d (f.kaehlerPresheaf.obj (op U))) :
    f.topToSections d U (g • s) = g • f.topToSections d U s := by
  unfold Scheme.Hom.topToSections
  rw [LinearMap.map_smul]
  exact LinearMap.map_smul _ g _

noncomputable def basisKaehlerPresheaf {A : Type u} [CommRing A] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of A)) (d : ℕ) {U : X.Opens} (hU : IsAffineOpen U)
    (bU : Module.Basis (Fin d) Γ(X, U) Γ(f.kaehler, U)) :
    Module.Basis (Fin d) Γ(X, U) (f.kaehlerPresheaf.obj (op U)) :=
  bU.map (LinearEquiv.ofBijective (f.kaehlerToSectionsₗ U)
    (Scheme.Hom.kaehlerToSections_bijective_of_isAffineOpen f hU)).symm

theorem bijective_smul_of_isFrameOn {A : Type u} [CommRing A] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of A)) (d : ℕ) {U : X.Opens} (hU : IsAffineOpen U)
    (ω : Γ(f.topDifferentials d, ⊤)) (hω : Scheme.Modules.IsFrameOn ω ⊤)
    (ωU : ⋀[Γ(X, U)]^d (f.kaehlerPresheaf.obj (op U)))
    (hωU : f.topToSections d U ωU = (f.topDifferentials d).presheaf.map (homOfLE le_top).op ω) :
    Function.Bijective fun g : Γ(X, U) => g • ωU := by
  have hbij := Scheme.Hom.topToSections_bijective_of_isAffineOpen f d hU
  have hfr := hω.bijective (W := U) le_top le_top
  have hcomp : (f.topToSections d U) ∘ (fun g : Γ(X, U) => g • ωU) =
      fun g : Γ(X, U) => g • ((f.topDifferentials d).presheaf.map (homOfLE le_top).op ω : Γ(f.topDifferentials d, U)) := by
    funext g
    simp only [Function.comp_apply, topToSections_smul, hωU]
  have h2 : Function.Bijective ((f.topToSections d U) ∘ (fun g : Γ(X, U) => g • ωU)) := by rw [hcomp]; exact hfr
  exact ⟨fun a b hab => h2.1 (by simp only [Function.comp_apply, hab]),
    fun s => by obtain ⟨g, hg⟩ := h2.2 (f.topToSections d U s); exact ⟨g, hbij.1 hg⟩⟩

end ComponentReadingExistence

theorem ComponentReadingExistence.topFormMap_ne_zero_of_isFrameOn
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {XK : Scheme.{u}} (gK : XK ⟶ Spec (CommRingCat.of K)) (d : ℕ) [SmoothOfRelativeDimension d gK]
    (ω : Γ(gK.topDifferentials d, ⊤)) (hω : Scheme.Modules.IsFrameOn ω ⊤)
    {Y : Scheme.{u}} (f : Y ⟶ Spec (CommRingCat.of R)) [Smooth f] [LocallyOfFiniteType f]
    (e : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K)) gK) [IsOpenImmersion e.1]
    (y : Y) (hy : f.base y = IsLocalRing.closedPoint R)
    (hmax : ∀ y' : Y, y' ⤳ y → f.base y' = IsLocalRing.closedPoint R → y' = y)
    [Algebra R (Y.presheaf.stalk y)]
    (halg : Y.fromSpecStalk y ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R (Y.presheaf.stalk y))))
    [IsDomain (Y.presheaf.stalk y)] [IsDiscreteValuationRing (Y.presheaf.stalk y)]
    [Algebra K (FractionRing (Y.presheaf.stalk y))] [IsScalarTower R K (FractionRing (Y.presheaf.stalk y))]
    (U : XK.Opens) (hU : IsAffineOpen U)
    (bU : Module.Basis (Fin d) Γ(XK, U) Γ(gK.kaehler, U))
    [Algebra Γ(XK, U) (FractionRing (Y.presheaf.stalk y))]
    (hT : letI := gK.sectionsAlgebra U; IsScalarTower K Γ(XK, U) (FractionRing (Y.presheaf.stalk y)))
    (hx : Spec.map (CommRingCat.ofHom (algebraMap Γ(XK, U) (FractionRing (Y.presheaf.stalk y)))) ≫ hU.fromSpec =
      (NeronModelInfra.schemeHomOverComp
        (NeronModelInfra.pointGenericFibre (K := K) (K' := FractionRing (Y.presheaf.stalk y))
          (⟨Y.fromSpecStalk y, halg⟩ :
            SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R (Y.presheaf.stalk y)))) f))
        e).1)
    (ωU : ⋀[Γ(XK, U)]^d (gK.kaehlerPresheaf.obj (op U)))
    (hωU : gK.topToSections d U ωU = (gK.topDifferentials d).presheaf.map (homOfLE le_top).op ω) :
    letI := gK.sectionsAlgebra U
    TopFormOrder.topFormMap K K Γ(XK, U) (FractionRing (Y.presheaf.stalk y)) d ωU ≠ 0 := by
  classical
  letI algKU : Algebra K Γ(XK, U) := gK.sectionsAlgebra U
  haveI := hT

  haveI : Smooth gK := SmoothOfRelativeDimension.smooth (n := d) (f := gK)
  haveI : IsReduced XK := AlgebraicGeometry.Smooth.isReduced_of_isReduced_of_isLocallyNoetherian gK

  let y₀ : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R (Y.presheaf.stalk y)))) f :=
    ⟨Y.fromSpecStalk y, halg⟩
  let pG := NeronModelInfra.pointGenericFibre (K := K) (K' := FractionRing (Y.presheaf.stalk y)) y₀
  let xF := NeronModelInfra.schemeHomOverComp pG e
  have hxF : xF.1 = pG.1 ≫ e.1 := rfl
  let pt := IsLocalRing.closedPoint (FractionRing (Y.presheaf.stalk y))
  let x : XK := xF.1.base pt

  have happ : ∀ {A B C : Scheme.{u}} (f₁ : A ⟶ B) (f₂ : B ⟶ C) (z : A), (f₁ ≫ f₂).base z = f₂.base (f₁.base z) :=
    fun _ _ _ => rfl
  have hxU : x ∈ U := by
    have : x ∈ Set.range hU.fromSpec.base := by
      refine ⟨(Spec.map (CommRingCat.ofHom (algebraMap Γ(XK, U) (FractionRing (Y.presheaf.stalk y))))).base pt, ?_⟩
      exact (happ (Spec.map (CommRingCat.ofHom (algebraMap Γ(XK, U) (FractionRing (Y.presheaf.stalk y))))) hU.fromSpec pt).symm.trans
        (congrArg (fun h : Spec (CommRingCat.of (FractionRing (Y.presheaf.stalk y))) ⟶ XK => h.base pt) hx)
    rwa [IsAffineOpen.range_fromSpec] at this

  haveI : IsPreimmersion (specGenericFibreInclusion R K) := by
    rw [specGenericFibreInclusion_eq]; exact IsPreimmersion.of_isLocalization (nonZeroDivisors R)
  have hpG : pG.1 ≫ pullback.fst f (specGenericFibreInclusion R K) =
      Spec.map (CommRingCat.ofHom (algebraMap (Y.presheaf.stalk y) (FractionRing (Y.presheaf.stalk y)))) ≫
        Y.fromSpecStalk y :=
    NeronModelInfra.pointGenericFibre_coe_comp_fst y₀
  haveI : IsPreimmersion (Spec.map (CommRingCat.ofHom
      (algebraMap (Y.presheaf.stalk y) (FractionRing (Y.presheaf.stalk y))))) :=
    IsPreimmersion.of_isLocalization (nonZeroDivisors (Y.presheaf.stalk y))
  haveI : IsPreimmersion (pG.1 ≫ pullback.fst f (specGenericFibreInclusion R K)) := by
    rw [hpG]; infer_instance
  haveI : IsPreimmersion pG.1 := IsPreimmersion.of_comp _ (pullback.fst f (specGenericFibreInclusion R K))
  haveI : IsPreimmersion xF.1 := by rw [hxF]; infer_instance

  have hxmax : ∀ y' : XK, y' ⤳ x → y' = x := by
    intro y' hy'

    have hy'range : y' ∈ Set.range e.1.base :=
      hy'.mem_open e.1.isOpenEmbedding.isOpen_range ⟨pG.1.base pt, by show _ = xF.1.base pt; rw [hxF, happ]⟩
    obtain ⟨z', rfl⟩ := hy'range
    have hxz : x = e.1.base (pG.1.base pt) := by
      show xF.1.base pt = _; rw [hxF, happ]
    rw [hxz] at hy' ⊢
    have hz' : z' ⤳ pG.1.base pt := e.1.isEmbedding.isInducing.specializes_iff.mp hy'

    let fst := pullback.fst f (specGenericFibreInclusion R K)
    let sp := Spec.map (CommRingCat.ofHom (algebraMap (Y.presheaf.stalk y) (FractionRing (Y.presheaf.stalk y))))
    let η : Y := fst.base (pG.1.base pt)
    have hηeq : η = (Y.fromSpecStalk y).base (sp.base pt) :=
      (happ pG.1 fst pt).symm.trans ((congrArg (fun h : Spec (CommRingCat.of (FractionRing (Y.presheaf.stalk y))) ⟶ Y => h.base pt) hpG).trans (happ sp (Y.fromSpecStalk y) pt))
    have hηy : η ⤳ y := by
      rw [hηeq]; exact (Scheme.range_fromSpecStalk (x := y)).le ⟨_, rfl⟩

    have hpt : pt.asIdeal = ⊥ := Ideal.eq_bot_of_prime _
    have hp : (sp.base pt).asIdeal = ⊥ := by
      show (PrimeSpectrum.comap _ pt).asIdeal = ⊥
      rw [PrimeSpectrum.comap_asIdeal, hpt]
      exact Ideal.comap_bot_of_injective _ (IsFractionRing.injective (Y.presheaf.stalk y) (FractionRing (Y.presheaf.stalk y)))
    have hmaxη : ∀ w : Y, w ⤳ η → w = η := by
      intro w hw
      obtain ⟨q, hq⟩ : w ∈ Set.range (Y.fromSpecStalk y).base := by
        rw [Scheme.range_fromSpecStalk]; exact hw.trans hηy
      by_cases hqbot : q.asIdeal = ⊥
      · rw [← hq, hηeq]; congr 1; apply PrimeSpectrum.ext; rw [hqbot, hp]
      · have hqmax : q = IsLocalRing.closedPoint (Y.presheaf.stalk y) := by
          apply PrimeSpectrum.ext
          exact IsLocalRing.eq_maximalIdeal (IsPrime.to_maximal_ideal (hpi := q.2) hqbot)
        have hwy : w = y := by rw [← hq, hqmax]; exact Scheme.fromSpecStalk_closedPoint
        rw [hwy] at hw ⊢
        exact ((hw.antisymm hηy).eq).symm ▸ rfl
    have h1 : fst.base z' ⤳ η := hz'.map fst.continuous
    have h2 : fst.base z' = fst.base (pG.1.base pt) := hmaxη _ h1
    have h3 : z' = pG.1.base pt := fst.isEmbedding.injective h2
    rw [h3]

  haveI hloc := AlgebraicGeometry.IsAffineOpen.isLocalization_primeCompl_of_isPreimmersion_of_forall_specializes
    hU x hxU hxmax (FractionRing (Y.presheaf.stalk y)) xF.1 rfl hx

  have hbij := bijective_smul_of_isFrameOn gK d hU ω hω ωU hωU
  let b := basisKaehlerPresheaf gK d hU bU
  exact NeronModelInfra.TopFormOrder.topFormMap_ne_zero_of_bijective_smul_of_isLocalization K Γ(XK, U)
    (FractionRing (Y.presheaf.stalk y)) (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl d b ωU hbij

open ComponentReadingExistence in
theorem solution
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {XK : Scheme.{u}} (gK : XK ⟶ Spec (CommRingCat.of K))
    (d : ℕ) [SmoothOfRelativeDimension d gK]
    (ω : Γ(gK.topDifferentials d, ⊤)) (hω : Scheme.Modules.IsFrameOn ω ⊤)
    {Y : Scheme.{u}} (f : Y ⟶ Spec (CommRingCat.of R)) [Smooth f] [LocallyOfFiniteType f]
    (e : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K)) gK) [IsOpenImmersion e.1]
    (y : Y) (hy : f.base y = IsLocalRing.closedPoint R)
    (hmax : ∀ y' : Y, y' ⤳ y → f.base y' = IsLocalRing.closedPoint R → y' = y) :
    ∃ (_ : IsDomain (Y.presheaf.stalk y)) (_ : IsDiscreteValuationRing (Y.presheaf.stalk y))
      (algebra : Algebra R (Y.presheaf.stalk y))
      (halg : Y.fromSpecStalk y ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R (Y.presheaf.stalk y))))
      (algebraK : Algebra K (FractionRing (Y.presheaf.stalk y)))
      (_ : IsScalarTower R K (FractionRing (Y.presheaf.stalk y)))
      (b : Module.Basis (Fin d) (Y.presheaf.stalk y) (Ω[Y.presheaf.stalk y⁄R]))
      (U : XK.Opens) (hU : IsAffineOpen U)
      (algebraU : Algebra Γ(XK, U) (FractionRing (Y.presheaf.stalk y)))
      (_ : letI := gK.sectionsAlgebra U; IsScalarTower K Γ(XK, U) (FractionRing (Y.presheaf.stalk y)))
      (_ : Spec.map (CommRingCat.ofHom (algebraMap Γ(XK, U) (FractionRing (Y.presheaf.stalk y)))) ≫ hU.fromSpec =
        (schemeHomOverComp
          (pointGenericFibre (K := K) (K' := FractionRing (Y.presheaf.stalk y))
            (⟨Y.fromSpecStalk y, halg⟩ :
              SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R (Y.presheaf.stalk y)))) f))
          e).1)
      (ωU : ⋀[Γ(XK, U)]^d (gK.kaehlerPresheaf.obj (op U)))
      (_ : gK.topToSections d U ωU = (gK.topDifferentials d).presheaf.map (homOfLE le_top).op ω)
      (a : FractionRing (Y.presheaf.stalk y)),
      (letI := gK.sectionsAlgebra U;
        TopFormOrder.topFormMap K K Γ(XK, U) (FractionRing (Y.presheaf.stalk y)) d ωU =
          a • TopFormOrder.topFormMap R K (Y.presheaf.stalk y) (FractionRing (Y.presheaf.stalk y)) d
            (exteriorPower.ιMulti (Y.presheaf.stalk y) d b)) ∧
      a ≠ 0 := by
  classical
  letI algR : Algebra R (Y.presheaf.stalk y) := stalkAlgebra f y
  have halg : Y.fromSpecStalk y ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R (Y.presheaf.stalk y))) :=
    fromSpecStalk_comp_eq_specMap_algebraMap_stalkAlgebra f y
  obtain ⟨hdom, hdvr, hinj⟩ := stalk_facts f y hy hmax halg

  haveI := smoothOfRelativeDimension_genericFibre_of_chart K gK d f e
  haveI : SmoothOfRelativeDimension d f := AlgebraicGeometry.smoothOfRelativeDimension_of_smooth_of_genericFibre K f d
  obtain ⟨b⟩ := AlgebraicGeometry.SmoothOfRelativeDimension.nonempty_basis_kaehlerDifferential_stalk_of_fromSpecStalk_comp_eq
    f d y halg

  letI algK' := algK K f y hy hmax halg
  haveI towRKF := isScalarTower_base_fraction_functionField K f y hy hmax halg

  obtain ⟨U₀, hxU₀, eΩ, hbasis⟩ :=
    AlgebraicGeometry.Scheme.Hom.exists_basis_kaehler_of_isAffineOpen_of_smoothOfRelativeDimension gK d
      (xpt K gK f e y hy hmax halg)
  obtain ⟨U, hU, algU, towKUF, hx, hxU, hUU₀⟩ := exists_chart K gK f e y hy hmax halg U₀ hxU₀
  letI := algU

  have hω' := exists_omegaU gK d ω U hU
  cases hω' with
  | intro ωU hωU =>

  have hline := (NeronModelInfra.TopFormOrder.topFormMap_iotaMulti_ne_zero_and_forall_exists_smul_eq
    R K (Y.presheaf.stalk y) (FractionRing (Y.presheaf.stalk y)) d b).2
    (letI := gK.sectionsAlgebra U; TopFormOrder.topFormMap K K Γ(XK, U) (FractionRing (Y.presheaf.stalk y)) d ωU)
  cases hline with
  | intro a ha =>
  have hbU := hbasis U hUU₀ hU
  cases hbU with
  | intro bU _ =>
  have hne := topFormMap_ne_zero_of_isFrameOn K gK d ω hω f e y hy hmax halg U hU bU towKUF hx ωU hωU
  have ha0 : a ≠ 0 := by
    rintro rfl
    apply hne
    rw [ha, zero_smul]
  exact ⟨hdom, hdvr, algR, halg, algK', towRKF, b, U, hU, algU, towKUF, hx, ωU, hωU, a, ha, ha0⟩

end
end ComponentReadingDataExistence
end FermatProofs
end
section
attribute [-simp] RegularLocalRingQuotientAscent.dualNumberFst_apply

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite open AlgebraicGeometry hiding smoothOfRelativeDimension_of_smooth_of_genericFibre open NeronModelInfra hiding isIndexOneExtension_stalk_of_smooth_of_forall_specializes open GoodReductionJacobian

universe u

theorem NeronModelInfra.exists_componentReading_of_smooth_of_maximal_point
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {XK : Scheme.{u}} (gK : XK ⟶ Spec (CommRingCat.of K))
    (d : ℕ) [SmoothOfRelativeDimension d gK]
    (ω : Γ(gK.topDifferentials d, ⊤)) (hω : Scheme.Modules.IsFrameOn ω ⊤)
    {Y : Scheme.{u}} (f : Y ⟶ Spec (CommRingCat.of R)) [Smooth f] [LocallyOfFiniteType f]
    (e : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K)) gK) [IsOpenImmersion e.1]
    (y : Y) (hy : f.base y = IsLocalRing.closedPoint R)
    (hmax : ∀ y' : Y, y' ⤳ y → f.base y' = IsLocalRing.closedPoint R → y' = y) :
    ∃ (_ : IsDomain (Y.presheaf.stalk y)) (_ : IsDiscreteValuationRing (Y.presheaf.stalk y))
      (algebra : Algebra R (Y.presheaf.stalk y))
      (halg : Y.fromSpecStalk y ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R (Y.presheaf.stalk y))))
      (algebraK : Algebra K (FractionRing (Y.presheaf.stalk y)))
      (_ : IsScalarTower R K (FractionRing (Y.presheaf.stalk y)))
      (b : Module.Basis (Fin d) (Y.presheaf.stalk y) (Ω[Y.presheaf.stalk y⁄R]))
      (U : XK.Opens) (hU : IsAffineOpen U)
      (algebraU : Algebra Γ(XK, U) (FractionRing (Y.presheaf.stalk y)))
      (_ : letI := gK.sectionsAlgebra U; IsScalarTower K Γ(XK, U) (FractionRing (Y.presheaf.stalk y)))
      (_ : Spec.map (CommRingCat.ofHom (algebraMap Γ(XK, U) (FractionRing (Y.presheaf.stalk y)))) ≫ hU.fromSpec =
        (schemeHomOverComp
          (pointGenericFibre (K := K) (K' := FractionRing (Y.presheaf.stalk y))
            (⟨Y.fromSpecStalk y, halg⟩ :
              SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R (Y.presheaf.stalk y)))) f))
          e).1)
      (ωU : ⋀[Γ(XK, U)]^d (gK.kaehlerPresheaf.obj (op U)))
      (_ : gK.topToSections d U ωU = (gK.topDifferentials d).presheaf.map (homOfLE le_top).op ω)
      (a : FractionRing (Y.presheaf.stalk y)),
      (letI := gK.sectionsAlgebra U;
        TopFormOrder.topFormMap K K Γ(XK, U) (FractionRing (Y.presheaf.stalk y)) d ωU =
          a • TopFormOrder.topFormMap R K (Y.presheaf.stalk y) (FractionRing (Y.presheaf.stalk y)) d
            (exteriorPower.ιMulti (Y.presheaf.stalk y) d b)) ∧
      a ≠ 0 := by p2m_exact_reverting @_root_.FermatProofs.ComponentReadingDataExistence.solution
end
