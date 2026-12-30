import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.NeronModel.AffineDilatation
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.AffineDilatation.UniversalProperty
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.AffineDilatation.Localization
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.NeronModel.WeakNeronModel
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.NeronModel.SmoothnessDefect
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.NeronModels.SmoothnessDefectDilatation
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.NeronModels.IndexOneStratification
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.NeronModels.SmoothnessDefectZero
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Morphisms.SmoothLocusFlatBaseChange
section
namespace FermatProofs.S_AffineDilatation_finiteType_of_fg

set_option autoImplicit false

universe u v

namespace AffineDilatation
p2m_export "AffineDilatation" "subalgebra Ring gen_subset"
namespace FiniteTypeProof
p2m_open "AffineDilatation"

variable {A : Type v} [CommRing A]

theorem fg_of_fg (I : Ideal A) (a : A) (hI : I.FG) : (subalgebra I a).FG := by
  classical
  obtain ⟨T, hT⟩ := hI
  let aa : Submonoid.powers a := ⟨a, Submonoid.mem_powers a⟩
  let f : A → Localization.Away a := fun g => IsLocalization.mk' (Localization.Away a) g aa
  refine ⟨T.image f, le_antisymm ?_ ?_⟩
  · apply Algebra.adjoin_le
    intro x hx
    rw [Finset.coe_image] at hx
    obtain ⟨g, hg, rfl⟩ := hx
    exact gen_subset I a ⟨g, hT ▸ Ideal.subset_span hg, rfl⟩
  · apply Algebra.adjoin_le
    rintro x ⟨g, hg, rfl⟩
    have hg' : g ∈ Ideal.span (T : Set A) := hT ▸ hg
    clear hg
    change f g ∈ Algebra.adjoin A (↑(T.image f) : Set (Localization.Away a))
    have hu : ∀ g : A, f g = algebraMap A (Localization.Away a) g * f 1 := fun g =>
      IsLocalization.mk'_eq_mul_mk'_one g aa
    rw [hu]
    induction hg' using Submodule.span_induction with
    | mem t ht =>
        rw [← hu]
        exact Algebra.subset_adjoin (by rw [Finset.coe_image]; exact ⟨t, ht, rfl⟩)
    | zero => rw [map_zero, zero_mul]; exact Subalgebra.zero_mem _
    | add x y _ _ hx hy => rw [map_add, add_mul]; exact Subalgebra.add_mem _ hx hy
    | smul c x _ hx =>
        rw [smul_eq_mul, map_mul, mul_assoc]
        exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ c) hx

theorem finiteType (I : Ideal A) (a : A) (hI : I.FG) : Algebra.FiniteType A (Ring I a) :=
  (Subalgebra.fg_iff_finiteType _).mp (fg_of_fg I a hI)

end AffineDilatation.FiniteTypeProof

theorem solution
    {R : Type u} [CommRing R] {A : Type v} [CommRing A] [Algebra R A]
    [Algebra.FiniteType R A] (I : Ideal A) (a : A) (hI : I.FG) :
    Algebra.FiniteType R (AffineDilatation.Ring I a) :=
  Algebra.FiniteType.trans (S := A) inferInstance
    (AffineDilatation.FiniteTypeProof.finiteType I a hI)
end S_AffineDilatation_finiteType_of_fg
end FermatProofs
end
section

set_option autoImplicit false

universe u v

theorem AffineDilatation.finiteType_of_fg
    {R : Type u} [CommRing R] {A : Type v} [CommRing A] [Algebra R A]
    [Algebra.FiniteType R A] (I : Ideal A) (a : A) (hI : I.FG) :
    Algebra.FiniteType R (AffineDilatation.Ring I a) := by p2m_exact_reverting @_root_.FermatProofs.S_AffineDilatation_finiteType_of_fg.solution
end
section
namespace FermatProofs.AffineDilatationOfClosed

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

noncomputable section

namespace AffineDilatationGluing

section RingLevel

variable {A : Type u} [CommRing A]

open AffineDilatation

theorem isSMulRegular_ring (I : Ideal A) (a : A) : IsSMulRegular (Ring I a) a := by
  intro x y h
  apply Subtype.ext
  have h' : ((a • x : Ring I a) : Localization.Away a) = ((a • y : Ring I a) : Localization.Away a) :=
    congrArg Subtype.val h
  simp only [Algebra.smul_def] at h'
  change algebraMap A (Localization.Away a) a * (x : Localization.Away a) =
    algebraMap A (Localization.Away a) a * (y : Localization.Away a) at h'
  exact (IsLocalization.Away.algebraMap_isUnit a).mul_left_cancel h'

theorem mul_left_cancel_algebraMap (I : Ideal A) (a : A) {x y : Ring I a}
    (h : algebraMap A (Ring I a) a * x = algebraMap A (Ring I a) a * y) : x = y := by
  refine isSMulRegular_ring I a (?_ : a • x = a • y)
  rwa [Algebra.smul_def, Algebra.smul_def]

theorem ringHom_ext {C : Type*} [CommRing C] (I : Ideal A) (a : A) (φ ψ : Ring I a →+* C)
    (hA : ∀ r : A, φ (algebraMap A (Ring I a) r) = ψ (algebraMap A (Ring I a) r))
    (hreg : ∀ c c' : C, φ (algebraMap A (Ring I a) a) * c = φ (algebraMap A (Ring I a) a) * c' → c = c') :
    φ = ψ := by
  apply RingHom.ext
  rintro ⟨x, hx⟩
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
      obtain ⟨g, hg, rfl⟩ := hx
      change φ (divElem I a g hg) = ψ (divElem I a g hg)
      have h := congrArg φ (algebraMap_mul_divElem I a g hg)
      have h' := congrArg ψ (algebraMap_mul_divElem I a g hg)
      rw [map_mul] at h h'
      apply hreg
      rw [h, hA g, ← h', hA a]
  | algebraMap r => exact hA r
  | add x y hx hy ihx ihy =>
      have : (⟨x + y, Subalgebra.add_mem _ hx hy⟩ : Ring I a) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
      rw [this, map_add, map_add, ihx, ihy]
  | mul x y hx hy ihx ihy =>
      have : (⟨x * y, Subalgebra.mul_mem _ hx hy⟩ : Ring I a) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
      rw [this, map_mul, map_mul, ihx, ihy]

theorem exists_ringHom {C : Type u} [CommRing C] (I : Ideal A) (a : A) (v : A →+* C)
    (hreg : ∀ c c' : C, v a * c = v a * c' → c = c')
    (hI : ∀ g ∈ I, ∃ c : C, v g = v a * c) :
    ∃ φ : Ring I a →+* C, φ.comp (algebraMap A (Ring I a)) = v := by
  letI : Algebra A C := v.toAlgebra
  have hreg' : IsSMulRegular C a := by
    intro c c' h
    exact hreg c c' (by simpa [Algebra.smul_def, RingHom.algebraMap_toAlgebra] using h)
  have hI' : I.map (algebraMap A C) ≤ Ideal.span {algebraMap A C a} := by
    rw [Ideal.map_le_iff_le_comap]
    intro g hg
    obtain ⟨c, hc⟩ := hI g hg
    rw [Ideal.mem_comap, Ideal.mem_span_singleton']
    exact ⟨c, by rw [mul_comm, RingHom.algebraMap_toAlgebra]; exact hc.symm⟩
  obtain ⟨⟨φ⟩, -⟩ := AffineDilatation.nonempty_algHom_and_subsingleton_of_isSMulRegular I a hreg' hI'
  exact ⟨φ.toRingHom, RingHom.ext fun r => φ.commutes r⟩

theorem algebraMap_bijective_of_isUnit (I : Ideal A) {a : A} (ha : IsUnit a) :
    Function.Bijective (algebraMap A (Ring I a)) := by
  have hle : Submonoid.powers a ≤ IsUnit.submonoid A := by
    rw [Submonoid.powers_le]; exact ha
  let e : A ≃ₐ[A] Localization.Away a := IsLocalization.atUnits A (Submonoid.powers a) hle
  have he : ∀ r : A, e r = algebraMap A (Localization.Away a) r := fun r => e.commutes r
  constructor
  · intro r s h
    have h' : (algebraMap A (Localization.Away a) r) = algebraMap A (Localization.Away a) s :=
      congrArg Subtype.val h
    rw [← he, ← he] at h'
    exact e.injective h'
  · rintro ⟨x, hx⟩
    refine ⟨e.symm x, Subtype.ext ?_⟩
    change algebraMap A (Localization.Away a) (e.symm x) = x
    rw [← he, AlgEquiv.apply_symm_apply]

theorem exists_ringEquiv_of_eq_unit_mul (I : Ideal A) (a b : A) (u : Aˣ) (hb : b = u * a)
    (ha : a ∈ I) :
    ∃ e : Ring I a ≃+* Ring I b,
      e.toRingHom.comp (algebraMap A (Ring I a)) = algebraMap A (Ring I b) := by
  have hb' : a = (u⁻¹ : Aˣ) * b := by rw [hb, ← mul_assoc, Units.inv_mul, one_mul]
  have hbI : b ∈ I := by rw [hb]; exact I.mul_mem_left _ ha

  have reg : ∀ (c d : A) (w : Aˣ), d = w * c → ∀ x y : Ring I c,
      algebraMap A (Ring I c) d * x = algebraMap A (Ring I c) d * y → x = y := by
    intro c d w hd x y h
    rw [hd, map_mul, mul_assoc, mul_assoc] at h
    have h2 := (((Units.map (algebraMap A (Ring I c)).toMonoidHom w).isUnit).mul_left_cancel h)
    exact mul_left_cancel_algebraMap I c h2
  have dvd : ∀ (c d : A) (w : Aˣ), d = w * c → ∀ g ∈ I, ∃ z : Ring I c,
      algebraMap A (Ring I c) g = algebraMap A (Ring I c) d * z := by
    intro c d w hd g hg
    refine ⟨algebraMap A (Ring I c) ((w⁻¹ : Aˣ) : A) * divElem I c g hg, ?_⟩
    rw [hd, map_mul, mul_assoc, ← mul_assoc (algebraMap A _ c), mul_comm (algebraMap A _ c),
      mul_assoc, algebraMap_mul_divElem, ← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]
  obtain ⟨φ, hφ⟩ := exists_ringHom I a (algebraMap A (Ring I b)) (reg b a u⁻¹ hb') (dvd b a u⁻¹ hb')
  obtain ⟨ψ, hψ⟩ := exists_ringHom I b (algebraMap A (Ring I a)) (reg a b u hb) (dvd a b u hb)
  have hφr : ∀ r, φ (algebraMap A _ r) = algebraMap A _ r := fun r => RingHom.congr_fun hφ r
  have hψr : ∀ r, ψ (algebraMap A _ r) = algebraMap A _ r := fun r => RingHom.congr_fun hψ r
  have h1 : ψ.comp φ = RingHom.id _ := by
    apply ringHom_ext I a
    · intro r; simp [hφr, hψr]
    · intro c c' h
      simp only [RingHom.comp_apply, hφr, hψr] at h
      exact mul_left_cancel_algebraMap I a h
  have h2 : φ.comp ψ = RingHom.id _ := by
    apply ringHom_ext I b
    · intro r; simp [hφr, hψr]
    · intro c c' h
      simp only [RingHom.comp_apply, hφr, hψr] at h
      exact mul_left_cancel_algebraMap I b h
  refine ⟨RingEquiv.ofRingHom φ ψ h2 h1, ?_⟩
  exact hφ

theorem nonempty_algEquiv_of_eq {I I' : Ideal A} {a a' : A} (hI : I = I') (ha : a = a') :
    Nonempty (Ring I a ≃ₐ[A] Ring I' a') := by
  subst hI ha
  exact ⟨AlgEquiv.refl⟩

theorem exists_ringEquiv_of_eq {I I' : Ideal A} {a a' : A} (hI : I = I') (ha : a = a') :
    ∃ e : Ring I a ≃+* Ring I' a', e.toRingHom.comp (algebraMap A (Ring I a)) = algebraMap A (Ring I' a') := by
  subst hI ha
  exact ⟨RingEquiv.refl _, rfl⟩

end RingLevel

section AutomorphicFormDictionary

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))

noncomputable def secTop (π : R) : Γ(X, ⊤) :=
  f.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom π)

noncomputable def sec (π : R) (U : X.Opens) : Γ(X, U) :=
  (X.presheaf.map (homOfLE le_top).op).hom (secTop f π)

omit [IsDomain R] [IsDiscreteValuationRing R] in
theorem sec_def (π : R) (U : X.Opens) : sec f π U =
    (X.presheaf.map (homOfLE le_top).op).hom (f.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom π)) :=
  rfl

noncomputable def toSec (U : X.Opens) : R →+* Γ(X, U) :=
  (X.presheaf.map (homOfLE le_top).op).hom.comp
    (f.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom)

omit [IsDomain R] [IsDiscreteValuationRing R] in
theorem toSec_apply (π : R) (U : X.Opens) : toSec f U π = sec f π U := rfl

omit [IsDomain R] [IsDiscreteValuationRing R] in
theorem map_sec (π : R) {U V : X.Opens} (i : op U ⟶ op V) :
    (X.presheaf.map i).hom (sec f π U) = sec f π V := by
  simp only [sec, ← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

omit [IsDomain R] [IsDiscreteValuationRing R] in
theorem mem_basicOpen_secTop_iff (π : R) (x : X) :
    x ∈ X.basicOpen (secTop f π) ↔ π ∉ (f x).asIdeal := by
  have h : f ⁻¹ᵁ (Spec (CommRingCat.of R)).basicOpen ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom π) =
      X.basicOpen (secTop f π) := Scheme.preimage_basicOpen f _
  rw [← h, basicOpen_eq_of_affine]
  exact PrimeSpectrum.mem_basicOpen π (f x)

theorem eq_closedPoint_iff {π : R} (hπ : IsLocalRing.maximalIdeal R = Ideal.span {π})
    (q : PrimeSpectrum R) : q = IsLocalRing.closedPoint R ↔ π ∈ q.asIdeal := by
  constructor
  · rintro rfl
    change π ∈ IsLocalRing.maximalIdeal R
    rw [hπ]; exact Ideal.mem_span_singleton_self π
  · intro h
    apply PrimeSpectrum.ext
    change q.asIdeal = IsLocalRing.maximalIdeal R
    have hle : IsLocalRing.maximalIdeal R ≤ q.asIdeal := by
      rw [hπ, Ideal.span_singleton_le_iff_mem]; exact h
    exact ((IsLocalRing.maximalIdeal.isMaximal R).eq_of_le q.isPrime.ne_top hle).symm

theorem mem_basicOpen_secTop_iff' {π : R} (hπ : IsLocalRing.maximalIdeal R = Ideal.span {π}) (x : X) :
    x ∈ X.basicOpen (secTop f π) ↔ f x ≠ IsLocalRing.closedPoint R :=
  (mem_basicOpen_secTop_iff f π x).trans (eq_closedPoint_iff hπ (f x)).symm.not

omit [IsDomain R] [IsDiscreteValuationRing R] in
theorem basicOpen_sec (π : R) (U : X.Opens) :
    X.basicOpen (sec f π U) = U ⊓ X.basicOpen (secTop f π) :=
  Scheme.basicOpen_res X _ _

variable {U : X.Opens} (hU : IsAffineOpen U)

theorem primeIdealOf_fromSpec (q : PrimeSpectrum Γ(X, U))
    (hq : hU.fromSpec q ∈ U) : hU.primeIdealOf ⟨hU.fromSpec q, hq⟩ = q := by
  apply hU.fromSpec.isOpenEmbedding.injective
  rw [IsAffineOpen.fromSpec_primeIdealOf]

theorem fromSpec_mem (q : PrimeSpectrum Γ(X, U)) : hU.fromSpec q ∈ U := by
  rw [← SetLike.mem_coe, ← hU.range_fromSpec]; exact ⟨q, rfl⟩

theorem mem_basicOpen_iff_notMem (s : Γ(X, U)) (y : X) (hy : y ∈ U) :
    y ∈ X.basicOpen s ↔ s ∉ (hU.primeIdealOf ⟨y, hy⟩).asIdeal := by
  rw [← PrimeSpectrum.mem_basicOpen, ← hU.fromSpec_preimage_basicOpen s]
  change _ ↔ hU.fromSpec (hU.primeIdealOf ⟨y, hy⟩) ∈ X.basicOpen s
  rw [IsAffineOpen.fromSpec_primeIdealOf]

theorem sec_mem_asIdeal_iff {π : R} (hπ : IsLocalRing.maximalIdeal R = Ideal.span {π}) (y : X) (hy : y ∈ U) :
    sec f π U ∈ (hU.primeIdealOf ⟨y, hy⟩).asIdeal ↔ f y = IsLocalRing.closedPoint R := by
  have h := mem_basicOpen_iff_notMem hU (sec f π U) y hy
  rw [basicOpen_sec, TopologicalSpace.Opens.mem_inf, mem_basicOpen_secTop_iff' f hπ] at h
  tauto

variable (Y : Set X) (hY : IsClosed Y)

noncomputable def idealY : X.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal ⟨Y, hY⟩

theorem idealY_ideal (V : X.affineOpens) :
    (idealY Y hY).ideal V = PrimeSpectrum.vanishingIdeal (V.2.fromSpec ⁻¹' Y) :=
  Scheme.IdealSheafData.vanishingIdeal_ideal _ _

theorem idealY_ideal' : (idealY Y hY).ideal ⟨U, hU⟩ = PrimeSpectrum.vanishingIdeal (hU.fromSpec ⁻¹' Y) :=
  Scheme.IdealSheafData.vanishingIdeal_ideal _ _

theorem mem_iff_ideal_le (y : X) (hy : y ∈ U) :
    y ∈ Y ↔ (idealY Y hY).ideal ⟨U, hU⟩ ≤ (hU.primeIdealOf ⟨y, hy⟩).asIdeal := by
  rw [idealY_ideal', ← SetLike.coe_subset_coe, ← PrimeSpectrum.mem_zeroLocus,
    PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure]
  have hc : IsClosed (hU.fromSpec ⁻¹' Y) := hY.preimage hU.fromSpec.continuous
  erw [hc.closure_eq, Set.mem_preimage]
  change _ ↔ hU.fromSpec (hU.primeIdealOf ⟨y, hy⟩) ∈ Y
  rw [IsAffineOpen.fromSpec_primeIdealOf]

theorem vanishingIdeal_image_eq :
    PrimeSpectrum.vanishingIdeal ((fun y : U => hU.primeIdealOf y) '' {y : U | (y : X) ∈ Y}) =
      (idealY Y hY).ideal ⟨U, hU⟩ := by
  rw [idealY_ideal']
  congr 1
  ext q
  constructor
  · rintro ⟨y, hy, rfl⟩
    change hU.fromSpec (hU.primeIdealOf y) ∈ Y
    rw [IsAffineOpen.fromSpec_primeIdealOf]; exact hy
  · intro hq
    exact ⟨⟨hU.fromSpec q, fromSpec_mem hU q⟩, hq, primeIdealOf_fromSpec hU q _⟩

variable (hYs : ∀ y ∈ Y, f y = IsLocalRing.closedPoint R)
include hYs

theorem sec_mem_ideal {π : R} (hπ : IsLocalRing.maximalIdeal R = Ideal.span {π}) :
    sec f π U ∈ (idealY Y hY).ideal ⟨U, hU⟩ := by
  rw [idealY_ideal', PrimeSpectrum.mem_vanishingIdeal]
  intro q hq
  have := (sec_mem_asIdeal_iff f hU hπ (hU.fromSpec q) (fromSpec_mem hU q)).mpr (hYs _ hq)
  rwa [primeIdealOf_fromSpec] at this

end AutomorphicFormDictionary

section Global

p2m_open "AlgebraicGeometry.Scheme.AffineZariskiSite AffineDilatation"

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
variable (Y : Set X) (hY : IsClosed Y) (π : R)

abbrev idl (U : X.AffineZariskiSite) : Ideal Γ(X, U.1) := (idealY Y hY).ideal ⟨U.1, U.2⟩

abbrev objRing (U : X.AffineZariskiSite) : Type u := AffineDilatation.Ring (idl Y hY U) (sec f π U.1)

abbrev res {V U : X.AffineZariskiSite} (h : V ≤ U) : Γ(X, U.1) →+* Γ(X, V.1) :=
  (X.presheaf.map (homOfLE (toOpens_mono h)).op).hom

omit [IsDomain R] [IsDiscreteValuationRing R] in
theorem res_sec {V U : X.AffineZariskiSite} (h : V ≤ U) : res h (sec f π U.1) = sec f π V.1 :=
  map_sec f π _

theorem idl_map_res_eq {V U : X.AffineZariskiSite} (h : V ≤ U) : (idl Y hY U).map (res h) = idl Y hY V :=
  (idealY Y hY).map_ideal (U := ⟨V.1, V.2⟩) (V := ⟨U.1, U.2⟩) (Scheme.AffineZariskiSite.toOpens_mono h)

omit [IsDomain R] [IsDiscreteValuationRing R] in
theorem exists_transition {V U : X.AffineZariskiSite} (h : V ≤ U) :
    ∃ φ : objRing f Y hY π U →+* objRing f Y hY π V,
      φ.comp (algebraMap _ _) = (algebraMap _ (objRing f Y hY π V)).comp (res h) := by
  apply exists_ringHom
  · intro c c' hc
    rw [RingHom.comp_apply, res_sec] at hc
    exact mul_left_cancel_algebraMap _ _ hc
  · intro g hg
    have hg' : res h g ∈ idl Y hY V := by rw [← idl_map_res_eq Y hY h]; exact Ideal.mem_map_of_mem _ hg
    exact ⟨divElem _ _ (res h g) hg', by
      rw [RingHom.comp_apply, RingHom.comp_apply, res_sec, algebraMap_mul_divElem]⟩

def transition {V U : X.AffineZariskiSite} (h : V ≤ U) : objRing f Y hY π U →+* objRing f Y hY π V :=
  (exists_transition f Y hY π h).choose

omit [IsDomain R] [IsDiscreteValuationRing R] in
theorem transition_algebraMap {V U : X.AffineZariskiSite} (h : V ≤ U) (g : Γ(X, U.1)) :
    transition f Y hY π h (algebraMap _ _ g) = algebraMap _ _ (res h g) :=
  RingHom.congr_fun (exists_transition f Y hY π h).choose_spec g

omit [IsDomain R] [IsDiscreteValuationRing R] in
theorem transition_unique {V U : X.AffineZariskiSite} (h : V ≤ U)
    (φ : objRing f Y hY π U →+* objRing f Y hY π V)
    (hφ : ∀ g, φ (algebraMap _ _ g) = algebraMap _ _ (res h g)) : φ = transition f Y hY π h := by
  apply ringHom_ext
  · intro g; rw [hφ, transition_algebraMap]
  · intro c c' hc
    rw [hφ, res_sec] at hc
    exact mul_left_cancel_algebraMap _ _ hc

omit [IsDomain R] [IsDiscreteValuationRing R] in
theorem transition_refl (U : X.AffineZariskiSite) : transition f Y hY π (le_refl U) = RingHom.id _ := by
  symm; apply transition_unique
  intro g
  have : res (le_refl U) g = g := by
    change (X.presheaf.map (𝟙 (op U.1))).hom g = g
    rw [X.presheaf.map_id]; rfl
  rw [this]; rfl

omit [IsDomain R] [IsDiscreteValuationRing R] in
theorem transition_trans {W V U : X.AffineZariskiSite} (h : W ≤ V) (h' : V ≤ U) :
    (transition f Y hY π h).comp (transition f Y hY π h') = transition f Y hY π (h.trans h') := by
  apply transition_unique
  intro g
  rw [RingHom.comp_apply, transition_algebraMap, transition_algebraMap]
  congr 1
  change ((X.presheaf.map (homOfLE _).op) ≫ X.presheaf.map (homOfLE _).op).hom g = _
  rw [← Functor.map_comp, ← op_comp, homOfLE_comp]

def diagram : X.AffineZariskiSiteᵒᵖ ⥤ CommRingCat.{u} where
  obj U := CommRingCat.of (objRing f Y hY π (unop U))
  map {U V} i := CommRingCat.ofHom (transition f Y hY π i.unop.le)
  map_id U := by
    ext1
    exact transition_refl f Y hY π (unop U)
  map_comp {U V W} i j := by
    ext1
    exact (transition_trans f Y hY π j.unop.le i.unop.le).symm

def toDiagram : (toOpensFunctor X).op ⋙ X.presheaf ⟶ diagram f Y hY π where
  app U := CommRingCat.ofHom (algebraMap Γ(X, (unop U).1) (objRing f Y hY π (unop U)))
  naturality {U V} i := by
    ext g
    exact (transition_algebraMap f Y hY π i.unop.le g).symm

variable {π}
variable (hπ : IsLocalRing.maximalIdeal R = Ideal.span {π})
variable (hYs : ∀ y ∈ Y, f y = IsLocalRing.closedPoint R)
include hπ hYs

theorem sec_mem_idl_affineOpen (U : X.AffineZariskiSite) : sec f π U.1 ∈ idl Y hY U :=
  sec_mem_ideal f U.2 Y hY hYs hπ

theorem coequifibered : (toDiagram f Y hY π).Coequifibered := by
  refine coequifibered_iff_forall_isLocalizationAway.mpr fun U r => ?_
  change @IsLocalization.Away (objRing f Y hY π U) _ (algebraMap Γ(X, U.1) (objRing f Y hY π U) r)
    (objRing f Y hY π (U.basicOpen r)) _ (transition f Y hY π (U.basicOpen_le r)).toAlgebra
  haveI : IsLocalization.Away r Γ(X, X.basicOpen r) := U.2.isLocalization_basicOpen r
  obtain ⟨φ, hφ⟩ := AffineDilatation.exists_algHom_isLocalization_map (idl Y hY U) (sec f π U.1)
    (sec_mem_idl_affineOpen f Y hY hπ hYs U) (Submonoid.powers r) Γ(X, X.basicOpen r)
  have hI : (idl Y hY U).map (algebraMap Γ(X, U.1) Γ(X, X.basicOpen r)) = idl Y hY (U.basicOpen r) :=
    (idealY Y hY).map_ideal_basicOpen ⟨U.1, U.2⟩ r
  have ha : algebraMap Γ(X, U.1) Γ(X, X.basicOpen r) (sec f π U.1) = sec f π (U.basicOpen r).1 :=
    map_sec f π _
  obtain ⟨e⟩ := nonempty_algEquiv_of_eq (A := Γ(X, X.basicOpen r)) hI ha
  have key : transition f Y hY π (U.basicOpen_le r) = e.toRingEquiv.toRingHom.comp φ.toRingHom := by
    symm
    apply transition_unique
    intro g
    change e (φ (algebraMap _ _ g)) = _
    rw [φ.commutes g, IsScalarTower.algebraMap_apply Γ(X, U.1) Γ(X, X.basicOpen r) _ g, e.commutes]
    rfl
  rw [key]
  letI : Algebra (objRing f Y hY π U)
      (AffineDilatation.Ring ((idl Y hY U).map (algebraMap Γ(X, U.1) Γ(X, X.basicOpen r)))
        (algebraMap Γ(X, U.1) Γ(X, X.basicOpen r) (sec f π U.1))) := φ.toRingHom.toAlgebra
  letI : Algebra (objRing f Y hY π U) (objRing f Y hY π (U.basicOpen r)) :=
    (e.toRingEquiv.toRingHom.comp φ.toRingHom).toAlgebra
  have hM : Algebra.algebraMapSubmonoid (objRing f Y hY π U) (Submonoid.powers r) =
      Submonoid.powers (algebraMap Γ(X, U.1) (objRing f Y hY π U) r) := Submonoid.map_powers _ _
  haveI : IsLocalization (Submonoid.powers (algebraMap Γ(X, U.1) (objRing f Y hY π U) r))
      (AffineDilatation.Ring ((idl Y hY U).map (algebraMap Γ(X, U.1) Γ(X, X.basicOpen r)))
        (algebraMap Γ(X, U.1) Γ(X, X.basicOpen r) (sec f π U.1))) := hM ▸ hφ
  exact IsLocalization.isLocalization_of_algEquiv (Submonoid.powers _)
    { e.toRingEquiv with commutes' := fun x => rfl }

def glueData : (directedCover X).RelativeGluingData :=
  relativeGluingData (coequifibered f Y hY hπ hYs)

scoped instance : ((glueData f Y hY hπ hYs).functor ⋙ Scheme.forget).IsLocallyDirected :=
  Scheme.Cover.RelativeGluingData.instIsLocallyDirectedI₀CompFunctorForgetOfIsThin ..

def D : Scheme.{u} := (glueData f Y hY hπ hYs).glued

def p : D f Y hY hπ hYs ⟶ X := (glueData f Y hY hπ hYs).toBase

def chart (U : X.AffineZariskiSite) : Spec (CommRingCat.of (objRing f Y hY π U)) ⟶ D f Y hY hπ hYs :=
  (glueData f Y hY hπ hYs).cover.f U

scoped instance (U : X.AffineZariskiSite) : IsOpenImmersion (chart f Y hY hπ hYs U) :=
  (glueData f Y hY hπ hYs).cover.map_prop U

theorem chart_def (U : X.AffineZariskiSite) :
    chart f Y hY hπ hYs U = colimit.ι (glueData f Y hY hπ hYs).functor U := rfl

theorem chart_p (U : X.AffineZariskiSite) :
    chart f Y hY hπ hYs U ≫ p f Y hY hπ hYs =
      Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U.1) (objRing f Y hY π U))) ≫ U.2.fromSpec := by
  exact colimit.ι_desc _ _

theorem preimage_p (U : X.AffineZariskiSite) :
    p f Y hY hπ hYs ⁻¹ᵁ U.1 = (chart f Y hY hπ hYs U).opensRange := by
  ext1
  rw [Scheme.Hom.coe_opensRange]
  have h := (glueData f Y hY hπ hYs).preimage_toBase_eq_range_ι U
  change (p f Y hY hπ hYs) ⁻¹' Set.range (U.1.ι) = Set.range (chart f Y hY hπ hYs U) at h
  rw [Scheme.Opens.range_ι] at h
  exact h

theorem isPullback_chart (U : X.AffineZariskiSite) :
    IsPullback (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U.1) (objRing f Y hY π U))) ≫ U.2.isoSpec.inv)
      (chart f Y hY hπ hYs U) U.1.ι (p f Y hY hπ hYs) :=
  (glueData f Y hY hπ hYs).isPullback_natTrans_ι_toBase U

theorem restrict_iff (P : MorphismProperty Scheme.{u}) [P.RespectsIso] (U : X.AffineZariskiSite) :
    P (p f Y hY hπ hYs ∣_ U.1) ↔
      P (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U.1) (objRing f Y hY π U)))) := by
  have h₁ := isPullback_chart f Y hY hπ hYs U
  have h₂ := isPullback_morphismRestrict (p f Y hY hπ hYs) U.1
  let e := h₂.isoIsPullback _ _ h₁
  have he : e.hom ≫ (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U.1) (objRing f Y hY π U))) ≫
      U.2.isoSpec.inv) = p f Y hY hπ hYs ∣_ U.1 := h₂.isoIsPullback_hom_fst _ _ h₁
  rw [← he, ← Category.assoc, P.cancel_right_of_respectsIso, P.cancel_left_of_respectsIso]

scoped instance isAffineHom_p : IsAffineHom (p f Y hY hπ hYs) := by
  refine ⟨fun U hU => ?_⟩
  rw [preimage_p f Y hY hπ hYs ⟨U, hU⟩]
  exact isAffineOpen_opensRange _

theorem locallyOfFiniteType_p [LocallyOfFiniteType f] : LocallyOfFiniteType (p f Y hY hπ hYs) := by
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := @LocallyOfFiniteType) (fun U : X.affineOpens => U.1)
    (iSup_affineOpens_eq_top X) fun U => (restrict_iff f Y hY hπ hYs _ ⟨U.1, U.2⟩).mpr ?_
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  change (algebraMap Γ(X, U.1) (objRing f Y hY π ⟨U.1, U.2⟩)).FiniteType
  rw [RingHom.finiteType_algebraMap]
  haveI : IsNoetherianRing Γ(X, U.1) := IsLocallyNoetherian.component_noetherian U
  exact AffineDilatation.finiteType_of_fg _ _ (IsNoetherian.noetherian _)

omit hYs in
theorem isUnit_sec {U : X.Opens} (hU : ∀ x ∈ U, f x ≠ IsLocalRing.closedPoint R) : IsUnit (sec f π U) := by
  have hle : U ≤ X.basicOpen (secTop f π) := fun x hx => (mem_basicOpen_secTop_iff' f hπ x).mpr (hU x hx)
  have h1 : IsUnit (sec f π (X.basicOpen (secTop f π))) := RingedSpace.isUnit_res_basicOpen _ _
  have h2 := h1.map (X.presheaf.map (homOfLE hle).op).hom
  rwa [map_sec] at h2

theorem isIso_restrict_affine (U : X.AffineZariskiSite) (hU : ∀ x ∈ U.1, f x ≠ IsLocalRing.closedPoint R) :
    IsIso (p f Y hY hπ hYs ∣_ U.1) := by
  refine (restrict_iff f Y hY hπ hYs (MorphismProperty.isomorphisms Scheme.{u}) U).mpr ?_
  have hb := algebraMap_bijective_of_isUnit (idl Y hY U) (isUnit_sec f hπ hU)
  change IsIso (Spec.map (RingEquiv.ofBijective _ hb).toCommRingCatIso.hom)
  infer_instance

theorem isIso_restrict (W : X.Opens) (hW : ∀ x ∈ W, f x ≠ IsLocalRing.closedPoint R) :
    IsIso (p f Y hY hπ hYs ∣_ W) := by
  have hcov : ⨆ U : {U : X.affineOpens // U.1 ≤ W}, W.ι ⁻¹ᵁ U.1.1 = ⊤ := by
    rw [← top_le_iff]
    rintro w -
    obtain ⟨_, ⟨U, hU, rfl⟩, hwU, hUW⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open w.2 W.isOpen
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨⟨U, hU⟩, hUW⟩, hwU⟩
  refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := MorphismProperty.isomorphisms Scheme.{u}) _ hcov ?_
  intro U
  have hUeq : W.ι ''ᵁ (W.ι ⁻¹ᵁ U.1.1) = U.1.1 := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_eq_right.mpr U.2]
  rw [(MorphismProperty.isomorphisms Scheme.{u}).arrow_mk_iso_iff
    (morphismRestrictRestrict _ _ _ ≪≫ morphismRestrictEq _ hUeq)]
  exact isIso_restrict_affine f Y hY hπ hYs ⟨U.1.1, U.1.2⟩ (fun x hx => hW x (U.2 hx))

theorem apply_mem (d : D f Y hY hπ hYs) (hd : f (p f Y hY hπ hYs d) = IsLocalRing.closedPoint R) :
    p f Y hY hπ hYs d ∈ Y := by
  obtain ⟨U, z, rfl⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective (glueData f Y hY hπ hYs).functor d
  change f (p f Y hY hπ hYs (chart f Y hY hπ hYs U z)) = _ at hd
  change p f Y hY hπ hYs (chart f Y hY hπ hYs U z) ∈ Y
  have h1 : p f Y hY hπ hYs (chart f Y hY hπ hYs U z) =
      U.2.fromSpec (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U.1) (objRing f Y hY π U))) z) := by
    rw [← Scheme.Hom.comp_apply, chart_p, Scheme.Hom.comp_apply]
  rw [h1] at hd ⊢
  set q := Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U.1) (objRing f Y hY π U))) z with hq
  have hyU := fromSpec_mem U.2 q
  rw [← sec_mem_asIdeal_iff f U.2 hπ _ hyU, primeIdealOf_fromSpec] at hd
  rw [mem_iff_ideal_le U.2 Y hY _ hyU, primeIdealOf_fromSpec]
  intro g hg
  have hq' : q.asIdeal = Ideal.comap (algebraMap Γ(X, U.1) (objRing f Y hY π U)) z.asIdeal := by
    rw [hq, Spec.map_apply]; rfl
  rw [hq'] at hd ⊢
  change (algebraMap Γ(X, U.1) (objRing f Y hY π U)) (sec f π U.1) ∈ z.asIdeal at hd
  change (algebraMap Γ(X, U.1) (objRing f Y hY π U)) g ∈ z.asIdeal
  have hmul : (algebraMap Γ(X, U.1) (objRing f Y hY π U)) g =
      (algebraMap Γ(X, U.1) (objRing f Y hY π U)) (sec f π U.1) * divElem (idl Y hY U) (sec f π U.1) g hg :=
    (algebraMap_mul_divElem _ _ g hg).symm
  rw [hmul]
  exact z.asIdeal.mul_mem_right _ hd

omit hπ hYs in

theorem exists_specIso {A B B' : Type u} [CommRing A] [CommRing B] [CommRing B'] [Algebra A B]
    [Algebra A B'] (E : B ≃+* B') (hE : E.toRingHom.comp (algebraMap A B) = algebraMap A B') :
    ∃ e : Spec (CommRingCat.of B) ≅ Spec (CommRingCat.of B'),
      e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap A B')) = Spec.map (CommRingCat.ofHom (algebraMap A B)) := by
  refine ⟨Scheme.Spec.mapIso E.symm.toCommRingCatIso.op, ?_⟩
  change Spec.map (CommRingCat.ofHom E.symm.toRingHom) ≫ _ = _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  rw [← hE]
  ext x
  simp

theorem exists_chartIso (U : X.Opens) (hU : IsAffineOpen U) (ϖ : R)
    (hϖ : IsLocalRing.maximalIdeal R = Ideal.span {ϖ}) :
    ∃ e : (↑(p f Y hY hπ hYs ⁻¹ᵁ U) : Scheme.{u}) ≅
        Spec (CommRingCat.of (AffineDilatation.Ring
          (PrimeSpectrum.vanishingIdeal ((fun y : U => hU.primeIdealOf y) '' {y : U | (y : X) ∈ Y}))
          ((X.presheaf.map (homOfLE le_top).op).hom
            (f.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom ϖ))))),
      (p f Y hY hπ hYs ⁻¹ᵁ U).ι ≫ p f Y hY hπ hYs = e.hom ≫
        Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U) (AffineDilatation.Ring
          (PrimeSpectrum.vanishingIdeal ((fun y : U => hU.primeIdealOf y) '' {y : U | (y : X) ∈ Y}))
          ((X.presheaf.map (homOfLE le_top).op).hom
            (f.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom ϖ)))))) ≫ hU.fromSpec := by
  let U' : X.AffineZariskiSite := ⟨U, hU⟩

  let e₁ : (↑(p f Y hY hπ hYs ⁻¹ᵁ U) : Scheme.{u}) ≅ Spec (CommRingCat.of (objRing f Y hY π U')) :=
    IsOpenImmersion.isoOfRangeEq (p f Y hY hπ hYs ⁻¹ᵁ U).ι (chart f Y hY hπ hYs U') (by
      rw [Scheme.Opens.range_ι, ← Scheme.Hom.coe_opensRange]
      exact congrArg SetLike.coe (preimage_p f Y hY hπ hYs U'))
  have he₁ : e₁.hom ≫ chart f Y hY hπ hYs U' = (p f Y hY hπ hYs ⁻¹ᵁ U).ι :=
    IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

  have hassoc : Associated π ϖ := by
    rw [← Ideal.span_singleton_eq_span_singleton, ← hπ, ← hϖ]
  obtain ⟨u, hu⟩ := hassoc
  have hb : sec f ϖ U = (Units.map (toSec f U).toMonoidHom u : Γ(X, U)ˣ) * sec f π U := by
    rw [← toSec_apply, ← toSec_apply, ← hu, map_mul, mul_comm]; rfl
  obtain ⟨e', he'⟩ := exists_ringEquiv_of_eq_unit_mul (idl Y hY U') (sec f π U) (sec f ϖ U) _ hb
    (sec_mem_idl_affineOpen f Y hY hπ hYs U')
  obtain ⟨e'', he''⟩ := exists_ringEquiv_of_eq (A := Γ(X, U)) (a := sec f ϖ U) (a' := sec f ϖ U)
    (vanishingIdeal_image_eq hU Y hY).symm rfl
  let E : objRing f Y hY π U' ≃+* AffineDilatation.Ring
      (PrimeSpectrum.vanishingIdeal ((fun y : U => hU.primeIdealOf y) '' {y : U | (y : X) ∈ Y}))
      (sec f ϖ U) := e'.trans e''
  have hE : E.toRingHom.comp (algebraMap Γ(X, U) (objRing f Y hY π U')) = algebraMap _ _ := by
    have hEt : E.toRingHom = e''.toRingHom.comp e'.toRingHom := RingHom.ext fun x => rfl
    rw [hEt, RingHom.comp_assoc, he', he'']
  obtain ⟨e₂, he₂⟩ := exists_specIso (A := Γ(X, U)) E hE
  refine ⟨e₁ ≪≫ e₂, ?_⟩
  rw [← he₁, Category.assoc, chart_p, Iso.trans_hom, Category.assoc]
  exact congrArg (e₁.hom ≫ ·)
    ((congrArg (· ≫ hU.fromSpec) he₂).symm.trans (Category.assoc _ _ _))

end Global

end AffineDilatationGluing
p2m_reactivate "FermatProofs.AffineDilatationOfClosed.AffineDilatationGluing"

end
p2m_reactivate "FermatProofs.AffineDilatationOfClosed.AffineDilatationGluing"

theorem solution
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType f]
    (Y : Set X) (hY : IsClosed Y) (hYs : ∀ y ∈ Y, f y = IsLocalRing.closedPoint R) :
    ∃ (D : Scheme.{u}) (p : D ⟶ X),
      IsAffineHom p ∧ LocallyOfFiniteType p ∧
      (∀ W : X.Opens, (∀ x ∈ W, f x ≠ IsLocalRing.closedPoint R) → IsIso (p ∣_ W)) ∧
      (∀ d : D, f (p d) = IsLocalRing.closedPoint R → p d ∈ Y) ∧
      (∀ (U : X.Opens) (hU : IsAffineOpen U) (π : R),
        IsLocalRing.maximalIdeal R = Ideal.span {π} →
        ∃ e : (↑(p ⁻¹ᵁ U) : Scheme.{u}) ≅
            Spec (CommRingCat.of (AffineDilatation.Ring
              (PrimeSpectrum.vanishingIdeal ((fun y : U => hU.primeIdealOf y) '' {y : U | (y : X) ∈ Y}))
              ((X.presheaf.map (homOfLE le_top).op).hom
                (f.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom π))))),
          (p ⁻¹ᵁ U).ι ≫ p = e.hom ≫
            Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U) (AffineDilatation.Ring
              (PrimeSpectrum.vanishingIdeal ((fun y : U => hU.primeIdealOf y) '' {y : U | (y : X) ∈ Y}))
              ((X.presheaf.map (homOfLE le_top).op).hom
                (f.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom π)))))) ≫ hU.fromSpec) := by
  obtain ⟨π, hπirr⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hπ : IsLocalRing.maximalIdeal R = Ideal.span {π} := hπirr.maximalIdeal_eq
  exact ⟨_, AffineDilatationGluing.p f Y hY hπ hYs, inferInstance,
    AffineDilatationGluing.locallyOfFiniteType_p f Y hY hπ hYs, AffineDilatationGluing.isIso_restrict f Y hY hπ hYs,
    AffineDilatationGluing.apply_mem f Y hY hπ hYs, AffineDilatationGluing.exists_chartIso f Y hY hπ hYs⟩
end AffineDilatationOfClosed
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

theorem NeronModelInfra.exists_isAffineHom_isIso_morphismRestrict_iso_affineDilatation_of_isClosed
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType f]
    (Y : Set X) (hY : IsClosed Y) (hYs : ∀ y ∈ Y, f y = IsLocalRing.closedPoint R) :
    ∃ (D : Scheme.{u}) (p : D ⟶ X),
      IsAffineHom p ∧ LocallyOfFiniteType p ∧
      (∀ W : X.Opens, (∀ x ∈ W, f x ≠ IsLocalRing.closedPoint R) → IsIso (p ∣_ W)) ∧
      (∀ d : D, f (p d) = IsLocalRing.closedPoint R → p d ∈ Y) ∧
      (∀ (U : X.Opens) (hU : IsAffineOpen U) (π : R),
        IsLocalRing.maximalIdeal R = Ideal.span {π} →
        ∃ e : (↑(p ⁻¹ᵁ U) : Scheme.{u}) ≅
            Spec (CommRingCat.of (AffineDilatation.Ring
              (PrimeSpectrum.vanishingIdeal ((fun y : U => hU.primeIdealOf y) '' {y : U | (y : X) ∈ Y}))
              ((X.presheaf.map (homOfLE le_top).op).hom
                (f.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom π))))),
          (p ⁻¹ᵁ U).ι ≫ p = e.hom ≫
            Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U) (AffineDilatation.Ring
              (PrimeSpectrum.vanishingIdeal ((fun y : U => hU.primeIdealOf y) '' {y : U | (y : X) ∈ Y}))
              ((X.presheaf.map (homOfLE le_top).op).hom
                (f.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom π)))))) ≫ hU.fromSpec) := by p2m_exact_reverting @_root_.FermatProofs.AffineDilatationOfClosed.solution
end
section
namespace FermatProofs.StratifiedAffineDilatation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite NeronModelInfra

universe u

noncomputable section

namespace StrataDilatationGluing

section SeparatedCriterion

variable {X₁ X : Scheme.{u}} (v : X₁ ⟶ X) (𝒲 : X₁.OpenCover)

abbrev sqMap (i : 𝒲.I₀) : pullback (𝒲.f i ≫ v) (𝒲.f i ≫ v) ⟶ pullback v v :=
  pullback.map _ _ _ _ (𝒲.f i) (𝒲.f i) (𝟙 X) (Category.comp_id _) (Category.comp_id _)

scoped instance (i : 𝒲.I₀) : IsOpenImmersion (sqMap v 𝒲 i) :=
  MorphismProperty.pullbackMap (P := @IsOpenImmersion) inferInstance inferInstance rfl rfl

theorem isSeparated_of_openCover [∀ i, IsSeparated (𝒲.f i ≫ v)]
    (h : ∀ z₁ z₂ : X₁, v z₁ = v z₂ → ∃ i, z₁ ∈ Set.range (𝒲.f i) ∧ z₂ ∈ Set.range (𝒲.f i)) :
    IsSeparated v := by
  have hcov : ⨆ i, (sqMap v 𝒲 i).opensRange = ⊤ := by
    rw [← top_le_iff]
    rintro z -
    obtain ⟨i, h₁, h₂⟩ := h (pullback.fst v v z) (pullback.snd v v z)
      (by rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.condition])
    refine TopologicalSpace.Opens.mem_iSup.mpr ⟨i, ?_⟩
    change z ∈ ((sqMap v 𝒲 i).opensRange : Set _)
    rw [Scheme.Hom.coe_opensRange, Scheme.Pullback.range_map]
    exact ⟨h₁, h₂⟩
  have key : ∀ i, IsClosedImmersion (pullback.diagonal v ∣_ (sqMap v 𝒲 i).opensRange) := by
    intro i
    rw [MorphismProperty.arrow_mk_iso_iff (P := @IsClosedImmersion) (morphismRestrictOpensRange _ _)]
    have H := pullback_map_diagonal_isPullback (𝒲.f i) (𝒲.f i) v
    have e : pullback.snd (pullback.diagonal v) (sqMap v 𝒲 i) = H.isoPullback.inv ≫
        pullback.map _ _ _ _ (𝟙 _) (𝟙 _) v (Category.id_comp _).symm (Category.id_comp _).symm := by
      rw [Iso.eq_inv_comp, IsPullback.isoPullback_hom_snd]
    rw [e, MorphismProperty.cancel_left_of_respectsIso @IsClosedImmersion]
    haveI : IsIso (pullback.diagonal (𝒲.f i)) := (pullback.isIso_diagonal_iff _).mpr inferInstance
    have e2 : pullback.map _ _ _ _ (𝟙 _) (𝟙 _) v (Category.id_comp (𝒲.f i ≫ v)).symm
        (Category.id_comp (𝒲.f i ≫ v)).symm =
        inv (pullback.diagonal (𝒲.f i)) ≫ pullback.diagonal (𝒲.f i ≫ v) := by
      rw [IsIso.eq_inv_comp]
      ext <;> simp
    rw [e2, MorphismProperty.cancel_left_of_respectsIso @IsClosedImmersion]
    exact IsSeparated.isClosedImmersion_diagonal
  exact ⟨IsZariskiLocalAtTarget.of_iSup_eq_top _ hcov key⟩

end SeparatedCriterion

section Restrict

variable {X₁ X : Scheme.{u}} (v : X₁ ⟶ X)

theorem isIso_morphismRestrict_of_le {U W : X.Opens} (hW : IsIso (v ∣_ W)) (h : U ≤ W) : IsIso (v ∣_ U) := by
  have hUeq : W.ι ''ᵁ (W.ι ⁻¹ᵁ U) = U := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_eq_right.mpr h]
  have h1 : (MorphismProperty.isomorphisms Scheme.{u}) ((v ∣_ W) ∣_ (W.ι ⁻¹ᵁ U)) :=
    IsZariskiLocalAtTarget.restrict (P := MorphismProperty.isomorphisms Scheme.{u}) hW _
  rwa [(MorphismProperty.isomorphisms Scheme.{u}).arrow_mk_iso_iff
    (morphismRestrictRestrict _ _ _ ≪≫ morphismRestrictEq _ hUeq)] at h1

theorem isIso_pullback_snd_of_range_subset {T : Scheme.{u}} (k : T ⟶ X) (W : X.Opens) (hW : IsIso (v ∣_ W))
    (hk : ∀ t : T, k t ∈ W) : IsIso (pullback.snd v k) := by
  have hr : Set.range k ⊆ Set.range W.ι := by
    rintro _ ⟨t, rfl⟩; rw [Scheme.Opens.range_ι]; exact hk t
  let g := IsOpenImmersion.lift W.ι k hr
  have hg : g ≫ W.ι = k := IsOpenImmersion.lift_fac _ _ _
  haveI : IsIso (pullback.snd v W.ι) := by
    rw [← pullbackRestrictIsoRestrict_hom_morphismRestrict]; infer_instance
  have : ∀ (k' : T ⟶ X), k' = g ≫ W.ι → IsIso (pullback.snd v k') := by
    rintro k' rfl
    have e : pullback.snd v (g ≫ W.ι) =
        (pullbackLeftPullbackSndIso v W.ι g).inv ≫ pullback.snd (pullback.snd v W.ι) g := by
      rw [Iso.eq_inv_comp, pullbackLeftPullbackSndIso_hom_snd]
    rw [e]
    infer_instance
  exact this k hg.symm

theorem isIso_pullback_map {S T : Scheme.{u}} (f : X ⟶ S) (ι : T ⟶ S) (W : X.Opens) (hW : IsIso (v ∣_ W))
    (hι : ∀ t : ↥(pullback f ι), pullback.fst f ι t ∈ W) :
    IsIso (pullback.map (v ≫ f) ι f ι v (𝟙 T) (𝟙 S) (Category.comp_id _)
      ((Category.comp_id _).trans (Category.id_comp _).symm)) := by
  haveI := isIso_pullback_snd_of_range_subset v (pullback.fst f ι) W hW hι
  have e : pullback.map (v ≫ f) ι f ι v (𝟙 T) (𝟙 S) (Category.comp_id _)
      ((Category.comp_id _).trans (Category.id_comp _).symm) =
      (pullbackRightPullbackFstIso f ι v).inv ≫ pullback.snd v (pullback.fst f ι) := by
    apply pullback.hom_ext
    · simp [pullbackRightPullbackFstIso_inv_snd_fst]
    · simp [pullbackRightPullbackFstIso_inv_snd_snd]
  rw [e]
  infer_instance

theorem isIso_of_isOpenImmersion_of_surjective {Y Z : Scheme.{u}} (g : Y ⟶ Z) [IsOpenImmersion g]
    (h : Function.Surjective g) : IsIso g := by
  haveI : Epi g.base := (TopCat.epi_iff_surjective _).mpr h
  exact (isIso_iff_isOpenImmersion_and_epi_base g).mpr ⟨inferInstance, inferInstance⟩

theorem isIso_ι_morphismRestrict (U W : X.Opens) (h : W ≤ U) : IsIso (U.ι ∣_ W) := by
  refine isIso_of_isOpenImmersion_of_surjective _ ?_
  rintro ⟨x, hx⟩
  refine ⟨⟨⟨x, h hx⟩, show U.ι ⟨x, h hx⟩ ∈ W from hx⟩, Subtype.ext ?_⟩
  rw [morphismRestrict_base_coe]
  rfl

theorem isIso_morphismRestrict_of_comp {Q : Scheme.{u}} (j : Q ⟶ X₁) [IsOpenImmersion j] (w : Q ⟶ X)
    (hw : j ≫ v = w) (W : X.Opens) (hW : IsIso (w ∣_ W)) (hcov : ∀ z : X₁, v z ∈ W → z ∈ Set.range j) :
    IsIso (v ∣_ W) := by
  subst hw
  let e := IsOpenImmersion.isoOfRangeEq (v ⁻¹ᵁ W).ι (((j ≫ v) ⁻¹ᵁ W).ι ≫ j) (by
    rw [Scheme.Opens.range_ι]
    ext z
    constructor
    · intro hz
      obtain ⟨q, rfl⟩ := hcov z hz
      exact ⟨⟨q, show (j ≫ v) q ∈ W by rwa [Scheme.Hom.comp_apply]⟩,
        by rw [Scheme.Hom.comp_apply, Scheme.Opens.ι_apply]⟩
    · rintro ⟨q, rfl⟩
      have hq : (j ≫ v) q.1 ∈ W := q.2
      rw [Scheme.Hom.comp_apply] at hq
      rw [Scheme.Hom.comp_apply, Scheme.Opens.ι_apply]
      exact hq)
  have he : e.hom ≫ ((j ≫ v) ⁻¹ᵁ W).ι ≫ j = (v ⁻¹ᵁ W).ι := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  have : v ∣_ W = e.hom ≫ ((j ≫ v) ∣_ W) := by
    rw [← cancel_mono W.ι, Category.assoc, morphismRestrict_ι, morphismRestrict_ι, ← Category.assoc _ j v,
      ← Category.assoc e.hom, ← Category.assoc e.hom, Category.assoc e.hom, he]
  rw [this]
  infer_instance

end Restrict

section Points

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

theorem algebraMap_injective {R' : Type u} [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R']
    [Algebra R R'] (h : Ideal.map (algebraMap R R') (IsLocalRing.maximalIdeal R) = IsLocalRing.maximalIdeal R') :
    Function.Injective (algebraMap R R') := by
  rw [injective_iff_map_eq_zero]
  intro r hr
  by_contra hne
  have hprime : (RingHom.ker (algebraMap R R')).IsPrime := RingHom.ker_isPrime _
  have hne' : RingHom.ker (algebraMap R R') ≠ ⊥ := fun h0 => hne (by
    have : r ∈ RingHom.ker (algebraMap R R') := hr
    rw [h0] at this; exact this)
  have hmax := hprime.isMaximal hne'
  have heq : RingHom.ker (algebraMap R R') = IsLocalRing.maximalIdeal R := IsLocalRing.eq_maximalIdeal hmax
  have : Ideal.map (algebraMap R R') (IsLocalRing.maximalIdeal R) = ⊥ := by
    rw [← heq, Ideal.map_eq_bot_iff_le_ker]
  rw [this] at h
  exact IsDiscreteValuationRing.not_a_field R' h.symm

theorem specMap_apply_ne_closedPoint {R' : Type u} [CommRing R'] (g : R →+* R')
    (hinj : Function.Injective g) (q : PrimeSpectrum R') (hq : q.asIdeal = ⊥) :
    (Spec.map (CommRingCat.ofHom g)) q ≠ IsLocalRing.closedPoint R := by
  intro h
  have h' := congrArg PrimeSpectrum.asIdeal h
  rw [Spec.map_apply] at h'
  change Ideal.comap g q.asIdeal = IsLocalRing.maximalIdeal R at h'
  rw [hq, Ideal.comap_bot_of_injective _ hinj] at h'
  exact IsDiscreteValuationRing.not_a_field R h'.symm

theorem range_subset_of_apply_closedPoint_mem {X : Scheme.{u}} {R' : Type u} [CommRing R'] [IsLocalRing R']
    {W : X.Opens} (x : Spec (CommRingCat.of R') ⟶ X)
    (hx : x (IsLocalRing.closedPoint R') ∈ W) : Set.range x ⊆ Set.range W.ι := by
  rintro _ ⟨t, rfl⟩
  rw [Scheme.Opens.range_ι]
  exact ((IsLocalRing.specializes_closedPoint t).map x.continuous).mem_open W.isOpen hx

end Points

section AutomorphicFormDictionary

variable {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)

theorem primeIdealOf_fromSpec (q : PrimeSpectrum Γ(X, U)) (hq : hU.fromSpec q ∈ U) :
    hU.primeIdealOf ⟨hU.fromSpec q, hq⟩ = q := by
  apply hU.fromSpec.isOpenEmbedding.injective
  rw [IsAffineOpen.fromSpec_primeIdealOf]

theorem fromSpec_mem (q : PrimeSpectrum Γ(X, U)) : hU.fromSpec q ∈ U := by
  rw [← SetLike.mem_coe, ← hU.range_fromSpec]; exact ⟨q, rfl⟩

theorem mem_iff_vanishingIdeal_le (Z : Set X) (hZ : IsClosed Z) (y : X) (hy : y ∈ U) :
    y ∈ Z ↔ PrimeSpectrum.vanishingIdeal ((fun y : U => hU.primeIdealOf y) '' {y : U | (y : X) ∈ Z}) ≤
      (hU.primeIdealOf ⟨y, hy⟩).asIdeal := by
  have hset : (fun y : U => hU.primeIdealOf y) '' {y : U | (y : X) ∈ Z} = hU.fromSpec ⁻¹' Z := by
    ext q
    constructor
    · rintro ⟨y, hy, rfl⟩
      change hU.fromSpec (hU.primeIdealOf y) ∈ Z
      rw [IsAffineOpen.fromSpec_primeIdealOf]; exact hy
    · intro hq
      exact ⟨⟨hU.fromSpec q, fromSpec_mem hU q⟩, hq, primeIdealOf_fromSpec hU q _⟩
  rw [hset, ← SetLike.coe_subset_coe, ← PrimeSpectrum.mem_zeroLocus,
    PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure]
  have hc : IsClosed (hU.fromSpec ⁻¹' Z) := hZ.preimage hU.fromSpec.continuous
  erw [hc.closure_eq, Set.mem_preimage]
  change _ ↔ hU.fromSpec (hU.primeIdealOf ⟨y, hy⟩) ∈ Z
  rw [IsAffineOpen.fromSpec_primeIdealOf]

end AutomorphicFormDictionary

section Setup

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))

def XK : X.Opens :=
  f ⁻¹ᵁ ⟨{IsLocalRing.closedPoint R}ᶜ, (IsLocalRing.isClosed_singleton_closedPoint R).isOpen_compl⟩

theorem mem_genericFibreOpen_iff {x : X} : x ∈ XK f ↔ f x ≠ IsLocalRing.closedPoint R := Iff.rfl

variable (Y : ℕ → Set X) (hY : ∀ i, IsClosed (Y i))

def C (m : ℕ) : X.Opens := ⟨(Y m)ᶜ, (hY m).isOpen_compl⟩

omit [IsDomain R] [IsDiscreteValuationRing R] in
theorem mem_C {m : ℕ} {x : X} : x ∈ C Y hY m ↔ x ∉ Y m := Iff.rfl

theorem XK_le_C_of_subset_specialFibre (hYs : ∀ m, ∀ y ∈ Y m, f y = IsLocalRing.closedPoint R) (m : ℕ) : XK f ≤ C Y hY m :=
  fun x hx hxY => hx (hYs m x hxY)

abbrev idealOf (U : X.Opens) (hU : IsAffineOpen U) (Z : Set X) : Ideal Γ(X, U) :=
  PrimeSpectrum.vanishingIdeal ((fun y : U => hU.primeIdealOf y) '' {y : U | (y : X) ∈ Z})

abbrev secOf (U : X.Opens) (π : R) : Γ(X, U) :=
  (X.presheaf.map (homOfLE le_top).op).hom (f.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom π))

structure Dil (Z : Set X) where
  D : Scheme.{u}
  p : D ⟶ X
  affine : IsAffineHom p
  loft : LocallyOfFiniteType p
  isIso_restrict : ∀ W : X.Opens, (∀ x ∈ W, f x ≠ IsLocalRing.closedPoint R) → IsIso (p ∣_ W)
  apply_mem : ∀ d : D, f (p d) = IsLocalRing.closedPoint R → p d ∈ Z
  chart : ∀ (U : X.Opens) (hU : IsAffineOpen U) (π : R), IsLocalRing.maximalIdeal R = Ideal.span {π} →
    ∃ e : (↑(p ⁻¹ᵁ U) : Scheme.{u}) ≅
        Spec (CommRingCat.of (AffineDilatation.Ring (idealOf U hU Z) (secOf f U π))),
      (p ⁻¹ᵁ U).ι ≫ p = e.hom ≫
        Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U)
          (AffineDilatation.Ring (idealOf U hU Z) (secOf f U π)))) ≫ hU.fromSpec

attribute [scoped instance] Dil.affine Dil.loft

def IsDilatationOnChart {X₁ : Scheme.{u}} (v : X₁ ⟶ X) (i : ℕ) (U : X.Opens) (hU : IsAffineOpen U) (π : R) : Prop :=
  ∃ (W : X₁.Opens)
    (e : (W : Scheme.{u}) ≅ Spec (CommRingCat.of (AffineDilatation.Ring (idealOf U hU (Y i)) (secOf f U π)))),
    W.ι ≫ v = e.hom ≫
      Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U)
        (AffineDilatation.Ring (idealOf U hU (Y i)) (secOf f U π)))) ≫ hU.fromSpec ∧
    ∀ (R' : Type u) [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R'] [Algebra R R'],
      Ideal.map (algebraMap R R') (IsLocalRing.maximalIdeal R) = IsLocalRing.maximalIdeal R' →
      ∀ x₁ : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R R'))) (v ≫ f),
        (x₁.1 ≫ v) (IsLocalRing.closedPoint R') ∈ Y i →
        (x₁.1 ≫ v) (IsLocalRing.closedPoint R') ∈ U →
        x₁.1 (IsLocalRing.closedPoint R') ∈ W

structure Prev (n : ℕ) where
  Q : Scheme.{u}
  w : Q ⟶ X
  sep : IsSeparated w
  loft : LocallyOfFiniteType w
  qc : QuasiCompact w
  isoK : IsIso (w ∣_ XK f)
  isoC : IsIso (w ∣_ C Y hY 0)
  notMem : ∀ q : Q, w q ∉ Y n
  lift : ∀ (R' : Type u) [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R'] [Algebra R R'],
    Ideal.map (algebraMap R R') (IsLocalRing.maximalIdeal R) = IsLocalRing.maximalIdeal R' →
    ∀ x : Spec (CommRingCat.of R') ⟶ X, x ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R R')) →
      x (IsLocalRing.closedPoint R') ∉ Y n → ∃ x₁ : Spec (CommRingCat.of R') ⟶ Q, x₁ ≫ w = x
  chart : ∀ i, i < n → ∀ (U : X.Opens) (hU : IsAffineOpen U), (∀ y ∈ U, y ∉ Y (i + 1)) →
    ∀ π : R, IsLocalRing.maximalIdeal R = Ideal.span {π} → IsDilatationOnChart f Y w i U hU π

attribute [scoped instance] Prev.sep Prev.loft Prev.qc Prev.isoK Prev.isoC

end Setup

section Base

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType f]
variable (Y : ℕ → Set X) (hY : ∀ i, IsClosed (Y i)) (hYs : ∀ m, ∀ y ∈ Y m, f y = IsLocalRing.closedPoint R)

def prevZero : Prev f Y hY 0 where
  Q := ↑(C Y hY 0)
  w := (C Y hY 0).ι
  sep := inferInstance
  loft := inferInstance
  qc := by
    haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
    infer_instance
  isoK := isIso_ι_morphismRestrict _ _ (XK_le_C_of_subset_specialFibre f Y hY hYs 0)
  isoC := isIso_ι_morphismRestrict _ _ le_rfl
  notMem := fun q => q.2
  lift := by
    intro R' _ _ _ _ _ x _ hx₀
    exact ⟨IsOpenImmersion.lift (C Y hY 0).ι x (range_subset_of_apply_closedPoint_mem (W := C Y hY 0) x hx₀),
      IsOpenImmersion.lift_fac _ _ _⟩
  chart := fun i hi => absurd hi (Nat.not_lt_zero i)

end Base

section Step

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)}
variable {Y : ℕ → Set X} (hY : ∀ i, IsClosed (Y i)) (hYs : ∀ m, ∀ y ∈ Y m, f y = IsLocalRing.closedPoint R)
variable {n : ℕ} (𝔓 : Prev f Y hY n) (𝔇 : Dil f (Y n))

def E : 𝔇.D.Opens := 𝔇.p ⁻¹ᵁ C Y hY (n + 1)

abbrev U₀ : 𝔇.D.Opens := 𝔇.p ⁻¹ᵁ XK f

include hYs in
theorem U₀_le_E : U₀ 𝔇 ≤ E hY 𝔇 := fun _ hd => XK_le_C_of_subset_specialFibre f Y hY hYs (n + 1) hd

scoped instance : IsIso (𝔇.p ∣_ XK f) := 𝔇.isIso_restrict _ fun _ hx => hx

def iE : (↑(U₀ 𝔇) : Scheme.{u}) ⟶ ↑(E hY 𝔇) := 𝔇.D.homOfLE (U₀_le_E hY hYs 𝔇)

scoped instance : IsOpenImmersion (iE hY hYs 𝔇) := by
  delta iE; infer_instance

def iQ : (↑(U₀ 𝔇) : Scheme.{u}) ⟶ 𝔓.Q := (𝔇.p ∣_ XK f) ≫ inv (𝔓.w ∣_ XK f) ≫ (𝔓.w ⁻¹ᵁ XK f).ι

scoped instance : IsOpenImmersion (iQ hY 𝔓 𝔇) := by
  delta iQ; infer_instance

theorem iQ_comp_w_eq : iQ hY 𝔓 𝔇 ≫ 𝔓.w = (U₀ 𝔇).ι ≫ 𝔇.p := by
  rw [iQ, Category.assoc, Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc, morphismRestrict_ι]

theorem iE_comp_incl_comp_p : iE hY hYs 𝔇 ≫ (E hY 𝔇).ι ≫ 𝔇.p = (U₀ 𝔇).ι ≫ 𝔇.p := by
  rw [iE, ← Category.assoc, Scheme.homOfLE_ι]

def X₁ : Scheme.{u} := pushout (iE hY hYs 𝔇) (iQ hY 𝔓 𝔇)

def jE : (↑(E hY 𝔇) : Scheme.{u}) ⟶ X₁ hY hYs 𝔓 𝔇 := pushout.inl _ _

def jQ : 𝔓.Q ⟶ X₁ hY hYs 𝔓 𝔇 := pushout.inr _ _

scoped instance : IsOpenImmersion (jE hY hYs 𝔓 𝔇) :=
  inferInstanceAs (IsOpenImmersion (colimit.ι (span (iE hY hYs 𝔇) (iQ hY 𝔓 𝔇)) WalkingSpan.left))

scoped instance : IsOpenImmersion (jQ hY hYs 𝔓 𝔇) :=
  inferInstanceAs (IsOpenImmersion (colimit.ι (span (iE hY hYs 𝔇) (iQ hY 𝔓 𝔇)) WalkingSpan.right))

def v : X₁ hY hYs 𝔓 𝔇 ⟶ X :=
  pushout.desc ((E hY 𝔇).ι ≫ 𝔇.p) 𝔓.w (by rw [iE_comp_incl_comp_p, iQ_comp_w_eq])

@[scoped simp] theorem jE_comp_v_eq : jE hY hYs 𝔓 𝔇 ≫ v hY hYs 𝔓 𝔇 = (E hY 𝔇).ι ≫ 𝔇.p := pushout.inl_desc _ _ _
@[scoped simp] theorem jQ_comp_v_eq : jQ hY hYs 𝔓 𝔇 ≫ v hY hYs 𝔓 𝔇 = 𝔓.w := pushout.inr_desc _ _ _

theorem iE_comp_jE_eq_iQ_comp_jQ : iE hY hYs 𝔇 ≫ jE hY hYs 𝔓 𝔇 = iQ hY 𝔓 𝔇 ≫ jQ hY hYs 𝔓 𝔇 := pushout.condition

theorem gluedMap_firstChart_apply (e : ↥(E hY 𝔇)) : v hY hYs 𝔓 𝔇 (jE hY hYs 𝔓 𝔇 e) = 𝔇.p e.1 := by
  rw [← Scheme.Hom.comp_apply, jE_comp_v_eq, Scheme.Hom.comp_apply, Scheme.Opens.ι_apply]

theorem gluedMap_secondChart_apply (q : 𝔓.Q) : v hY hYs 𝔓 𝔇 (jQ hY hYs 𝔓 𝔇 q) = 𝔓.w q := by
  rw [← Scheme.Hom.comp_apply, jQ_comp_v_eq]

theorem cover (z : X₁ hY hYs 𝔓 𝔇) : (∃ e, jE hY hYs 𝔓 𝔇 e = z) ∨ ∃ q, jQ hY hYs 𝔓 𝔇 q = z := by
  obtain ⟨i, xi, rfl⟩ :=
    Scheme.IsLocallyDirected.ι_jointly_surjective (span (iE hY hYs 𝔇) (iQ hY 𝔓 𝔇)) z
  rcases i with (_ | _ | _)
  · left
    refine ⟨iE hY hYs 𝔇 xi, ?_⟩
    change (iE hY hYs 𝔇 ≫ pushout.inl (iE hY hYs 𝔇) (iQ hY 𝔓 𝔇)) xi = _
    rw [← colimit.w (span (iE hY hYs 𝔇) (iQ hY 𝔓 𝔇)) WalkingSpan.Hom.fst]
    rfl
  · exact Or.inl ⟨xi, rfl⟩
  · exact Or.inr ⟨xi, rfl⟩

theorem mem_U₀ (e : ↥(E hY 𝔇)) (he : 𝔇.p e.1 ∉ Y n) : e.1 ∈ U₀ 𝔇 := fun h => he (𝔇.apply_mem _ h)

theorem jE_mem_range_jQ_of_not_mem (e : ↥(E hY 𝔇)) (he : 𝔇.p e.1 ∉ Y n) :
    jE hY hYs 𝔓 𝔇 e ∈ Set.range (jQ hY hYs 𝔓 𝔇) := by
  refine ⟨iQ hY 𝔓 𝔇 ⟨e.1, mem_U₀ hY 𝔇 e he⟩, ?_⟩
  rw [← Scheme.Hom.comp_apply, ← iE_comp_jE_eq_iQ_comp_jQ, Scheme.Hom.comp_apply]
  congr 1
  exact 𝔇.D.homOfLE_apply' _ e.1 _

theorem mem_range_firstChart_of_mem (z : X₁ hY hYs 𝔓 𝔇) (hz : v hY hYs 𝔓 𝔇 z ∈ Y n) :
    z ∈ Set.range (jE hY hYs 𝔓 𝔇) := by
  rcases cover hY hYs 𝔓 𝔇 z with ⟨e, rfl⟩ | ⟨q, rfl⟩
  · exact ⟨e, rfl⟩
  · rw [gluedMap_secondChart_apply] at hz; exact absurd hz (𝔓.notMem q)

theorem mem_range_secondChart_of_notMem (z : X₁ hY hYs 𝔓 𝔇) (hz : v hY hYs 𝔓 𝔇 z ∉ Y n) :
    z ∈ Set.range (jQ hY hYs 𝔓 𝔇) := by
  rcases cover hY hYs 𝔓 𝔇 z with ⟨e, rfl⟩ | ⟨q, rfl⟩
  · rw [gluedMap_firstChart_apply] at hz
    exact jE_mem_range_jQ_of_not_mem hY hYs 𝔓 𝔇 e hz
  · exact ⟨q, rfl⟩

theorem v_notMem (hanti : ∀ i, Y (i + 1) ⊆ Y i) (z : X₁ hY hYs 𝔓 𝔇) : v hY hYs 𝔓 𝔇 z ∉ Y (n + 1) := by
  rcases cover hY hYs 𝔓 𝔇 z with ⟨e, rfl⟩ | ⟨q, rfl⟩
  · rw [gluedMap_firstChart_apply]; exact e.2
  · rw [gluedMap_secondChart_apply]; exact fun h => 𝔓.notMem q (hanti n h)

def cov : (X₁ hY hYs 𝔓 𝔇).OpenCover :=
  Scheme.IsLocallyDirected.openCover (span (iE hY hYs 𝔇) (iQ hY 𝔓 𝔇))

theorem cov_f_zero : (cov hY hYs 𝔓 𝔇).f WalkingSpan.zero = iE hY hYs 𝔇 ≫ jE hY hYs 𝔓 𝔇 :=
  (colimit.w (span (iE hY hYs 𝔇) (iQ hY 𝔓 𝔇)) WalkingSpan.Hom.fst).symm

theorem cov_f_left : (cov hY hYs 𝔓 𝔇).f WalkingSpan.left = jE hY hYs 𝔓 𝔇 := rfl

theorem cov_f_right : (cov hY hYs 𝔓 𝔇).f WalkingSpan.right = jQ hY hYs 𝔓 𝔇 := rfl

scoped instance isSeparated_v : IsSeparated (v hY hYs 𝔓 𝔇) := by
  haveI : ∀ i, IsSeparated ((cov hY hYs 𝔓 𝔇).f i ≫ v hY hYs 𝔓 𝔇) := by
    rintro (_ | _ | _)
    · rw [cov_f_zero, Category.assoc, jE_comp_v_eq]; infer_instance
    · rw [cov_f_left, jE_comp_v_eq]; infer_instance
    · rw [cov_f_right, jQ_comp_v_eq]; infer_instance
  refine isSeparated_of_openCover (v hY hYs 𝔓 𝔇) (cov hY hYs 𝔓 𝔇) ?_
  intro z₁ z₂ h
  by_cases h₁ : v hY hYs 𝔓 𝔇 z₁ ∈ Y n
  · refine ⟨WalkingSpan.left, ?_, ?_⟩ <;> rw [cov_f_left]
    · exact mem_range_firstChart_of_mem hY hYs 𝔓 𝔇 z₁ h₁
    · exact mem_range_firstChart_of_mem hY hYs 𝔓 𝔇 z₂ (h ▸ h₁)
  · refine ⟨WalkingSpan.right, ?_, ?_⟩ <;> rw [cov_f_right]
    · exact mem_range_secondChart_of_notMem hY hYs 𝔓 𝔇 z₁ h₁
    · exact mem_range_secondChart_of_notMem hY hYs 𝔓 𝔇 z₂ (h ▸ h₁)

scoped instance locallyOfFiniteType_v : LocallyOfFiniteType (v hY hYs 𝔓 𝔇) := by
  refine IsZariskiLocalAtSource.of_openCover (cov hY hYs 𝔓 𝔇) ?_
  rintro (_ | _ | _)
  · rw [cov_f_zero, Category.assoc, jE_comp_v_eq]; infer_instance
  · rw [cov_f_left, jE_comp_v_eq]; infer_instance
  · rw [cov_f_right, jQ_comp_v_eq]; infer_instance

scoped instance quasiCompact_v [LocallyOfFiniteType f] : QuasiCompact (v hY hYs 𝔓 𝔇) := by
  haveI : IsLocallyNoetherian 𝔇.D := LocallyOfFiniteType.isLocallyNoetherian (𝔇.p ≫ f)
  haveI : QuasiCompact ((E hY 𝔇).ι ≫ 𝔇.p) := inferInstance
  constructor
  intro U hUo hUc
  have hset : v hY hYs 𝔓 𝔇 ⁻¹' U =
      jE hY hYs 𝔓 𝔇 '' (((E hY 𝔇).ι ≫ 𝔇.p) ⁻¹' U) ∪ jQ hY hYs 𝔓 𝔇 '' (𝔓.w ⁻¹' U) := by
    ext z
    constructor
    · intro hz
      rcases cover hY hYs 𝔓 𝔇 z with ⟨e, rfl⟩ | ⟨q, rfl⟩
      · left; refine ⟨e, ?_, rfl⟩
        rw [Set.mem_preimage, ← Scheme.Hom.comp_apply, jE_comp_v_eq] at hz; exact hz
      · right; refine ⟨q, ?_, rfl⟩
        rw [Set.mem_preimage, ← gluedMap_secondChart_apply hY hYs 𝔓 𝔇 q]; exact hz
    · rintro (⟨e, he, rfl⟩ | ⟨q, hq, rfl⟩)
      · show (jE hY hYs 𝔓 𝔇 ≫ v hY hYs 𝔓 𝔇) e ∈ U
        rw [jE_comp_v_eq]; exact he
      · show v hY hYs 𝔓 𝔇 (jQ hY hYs 𝔓 𝔇 q) ∈ U
        rw [gluedMap_secondChart_apply]; exact hq
  rw [hset]
  exact ((QuasiCompact.isCompact_preimage (f := (E hY 𝔇).ι ≫ 𝔇.p) U hUo hUc).image
    (jE hY hYs 𝔓 𝔇).continuous).union
    ((QuasiCompact.isCompact_preimage (f := 𝔓.w) U hUo hUc).image (jQ hY hYs 𝔓 𝔇).continuous)

theorem isIso_restrict_genericFibreOpen : IsIso (v hY hYs 𝔓 𝔇 ∣_ XK f) :=
  isIso_morphismRestrict_of_comp (v hY hYs 𝔓 𝔇) (jQ hY hYs 𝔓 𝔇) 𝔓.w (jQ_comp_v_eq hY hYs 𝔓 𝔇) (XK f) 𝔓.isoK
    fun z hz => mem_range_secondChart_of_notMem hY hYs 𝔓 𝔇 z fun h => hz (hYs n _ h)

theorem isIso_restrict_C (hanti : ∀ i, Y (i + 1) ⊆ Y i) : IsIso (v hY hYs 𝔓 𝔇 ∣_ C Y hY 0) :=
  isIso_morphismRestrict_of_comp (v hY hYs 𝔓 𝔇) (jQ hY hYs 𝔓 𝔇) 𝔓.w (jQ_comp_v_eq hY hYs 𝔓 𝔇) (C Y hY 0) 𝔓.isoC
    fun z hz => mem_range_secondChart_of_notMem hY hYs 𝔓 𝔇 z fun h => hz ((antitone_nat_of_succ_le hanti) (Nat.zero_le n) h)

section Lift

variable (R' : Type u) [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R'] [Algebra R R']
variable (hR' : Ideal.map (algebraMap R R') (IsLocalRing.maximalIdeal R) = IsLocalRing.maximalIdeal R')

include hR' in
theorem algebraMap_ne_zero {π : R} (hπ : IsLocalRing.maximalIdeal R = Ideal.span {π}) :
    algebraMap R R' π ≠ 0 := by
  intro h0
  rw [hπ, Ideal.map_span, Set.image_singleton, h0, Ideal.span_singleton_zero] at hR'
  exact IsDiscreteValuationRing.not_a_field R' hR'.symm

include hY hR' in

theorem exists_lift_D (x : Spec (CommRingCat.of R') ⟶ X)
    (hx : x ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R R')))
    (hx₀ : x (IsLocalRing.closedPoint R') ∈ Y n) :
    ∃ x₁ : Spec (CommRingCat.of R') ⟶ 𝔇.D, x₁ ≫ 𝔇.p = x := by
  obtain ⟨π, hπirr⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hπ : IsLocalRing.maximalIdeal R = Ideal.span {π} := hπirr.maximalIdeal_eq
  obtain ⟨_, ⟨U, hU, rfl⟩, hx₀U, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (x (IsLocalRing.closedPoint R'))) isOpen_univ
  obtain ⟨e, he⟩ := 𝔇.chart U hU π hπ
  have hle : (⊤ : (Spec (CommRingCat.of R')).Opens) ≤ x ⁻¹ᵁ U := by
    rintro t -
    have := range_subset_of_apply_closedPoint_mem (W := U) x hx₀U ⟨t, rfl⟩
    rwa [Scheme.Opens.range_ι] at this

  let φ' : Γ(X, U) ⟶ CommRingCat.of R' := x.appLE U ⊤ hle ≫ (Scheme.ΓSpecIso (CommRingCat.of R')).hom
  have hφ'x : Spec.map φ' ≫ hU.fromSpec = x := by
    rw [Spec.map_comp, Category.assoc, IsAffineOpen.SpecMap_appLE_fromSpec x hU (isAffineOpen_top _) hle,
      IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp_assoc, Iso.inv_hom_id,
      Spec.map_id, Category.id_comp]
  let I : Ideal Γ(X, U) := idealOf U hU (Y n)
  let a : Γ(X, U) := secOf f U π
  have hφ'a : φ'.hom a = algebraMap R R' π := by
    simp only [φ', a, CommRingCat.hom_comp, RingHom.comp_apply]
    rw [← CommRingCat.comp_apply (X.presheaf.map _) (x.appLE U ⊤ hle), Scheme.Hom.map_appLE]
    have h1 : x.appLE ⊤ ⊤ (hle.trans (x.preimage_mono le_top)) = x.appTop := by
      rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]; rfl
    rw [h1, ← CommRingCat.comp_apply f.appTop x.appTop, ← Scheme.Hom.comp_appTop, hx,
      ← CommRingCat.comp_apply _ (Scheme.ΓSpecIso (CommRingCat.of R')).hom, Scheme.ΓSpecIso_naturality,
      CommRingCat.comp_apply, ← CommRingCat.comp_apply _ (Scheme.ΓSpecIso (CommRingCat.of R)).hom,
      Iso.inv_hom_id]
    rfl
  letI alg : Algebra Γ(X, U) R' := φ'.hom.toAlgebra
  have hreg : IsSMulRegular R' a := by
    intro r s hrs
    simp only [Algebra.smul_def, RingHom.algebraMap_toAlgebra, hφ'a] at hrs
    exact mul_left_cancel₀ (algebraMap_ne_zero R' hR' hπ) hrs

  have hIle : I.map (algebraMap Γ(X, U) R') ≤ Ideal.span {algebraMap Γ(X, U) R' a} := by
    rw [RingHom.algebraMap_toAlgebra, hφ'a, ← Set.image_singleton, ← Ideal.map_span, ← hπ, hR',
      Ideal.map_le_iff_le_comap]
    set q := Spec.map φ' (IsLocalRing.closedPoint R') with hq
    have hq0 : hU.fromSpec q = x (IsLocalRing.closedPoint R') := by
      rw [hq, ← Scheme.Hom.comp_apply, hφ'x]
    have hqY : hU.fromSpec q ∈ Y n := hq0 ▸ hx₀
    have h := (mem_iff_vanishingIdeal_le hU (Y n) (hY n) (hU.fromSpec q) (fromSpec_mem hU q)).mp hqY
    rw [primeIdealOf_fromSpec] at h
    have hq' : q.asIdeal = Ideal.comap φ'.hom (IsLocalRing.maximalIdeal R') := by
      rw [hq, Spec.map_apply]; rfl
    rw [← hq']
    exact h
  obtain ⟨⟨ψ⟩, -⟩ := AffineDilatation.nonempty_algHom_and_subsingleton_of_isSMulRegular I a hreg hIle
  have hψ : CommRingCat.ofHom (algebraMap Γ(X, U) (AffineDilatation.Ring I a)) ≫
      CommRingCat.ofHom ψ.toRingHom = φ' := by
    ext g
    change ψ (algebraMap Γ(X, U) (AffineDilatation.Ring I a) g) = φ'.hom g
    rw [ψ.commutes]
    rfl
  refine ⟨Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ e.inv ≫ (𝔇.p ⁻¹ᵁ U).ι, ?_⟩
  rw [Category.assoc, Category.assoc, he, Iso.inv_hom_id_assoc, ← Spec.map_comp_assoc, hψ, hφ'x]

include hR' in

theorem exists_lift (x : Spec (CommRingCat.of R') ⟶ X)
    (hx : x ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R R')))
    (hxn : x (IsLocalRing.closedPoint R') ∉ Y (n + 1)) :
    ∃ x₁ : Spec (CommRingCat.of R') ⟶ X₁ hY hYs 𝔓 𝔇, x₁ ≫ v hY hYs 𝔓 𝔇 = x := by
  by_cases hx₀ : x (IsLocalRing.closedPoint R') ∈ Y n
  swap
  ·
    obtain ⟨x₁, hx₁⟩ := 𝔓.lift R' hR' x hx hx₀
    exact ⟨x₁ ≫ jQ hY hYs 𝔓 𝔇, by rw [Category.assoc, jQ_comp_v_eq, hx₁]⟩

  obtain ⟨xD, hxD⟩ := exists_lift_D hY 𝔇 R' hR' x hx hx₀
  have hmem : xD (IsLocalRing.closedPoint R') ∈ E hY 𝔇 := by
    change 𝔇.p (xD (IsLocalRing.closedPoint R')) ∉ Y (n + 1)
    rwa [← Scheme.Hom.comp_apply, hxD]
  have hr := range_subset_of_apply_closedPoint_mem (W := E hY 𝔇) xD hmem
  refine ⟨IsOpenImmersion.lift (E hY 𝔇).ι xD hr ≫ jE hY hYs 𝔓 𝔇, ?_⟩
  rw [Category.assoc, jE_comp_v_eq, ← Category.assoc, IsOpenImmersion.lift_fac, hxD]

end Lift

theorem chart_new (U : X.Opens) (hU : IsAffineOpen U) (hUY : ∀ y ∈ U, y ∉ Y (n + 1)) (π : R)
    (hπ : IsLocalRing.maximalIdeal R = Ideal.span {π}) : IsDilatationOnChart f Y (v hY hYs 𝔓 𝔇) n U hU π := by
  obtain ⟨e, he⟩ := 𝔇.chart U hU π hπ
  have hle : 𝔇.p ⁻¹ᵁ U ≤ E hY 𝔇 := fun d hd => hUY _ hd
  let g := 𝔇.D.homOfLE hle ≫ jE hY hYs 𝔓 𝔇
  let e₀ := IsOpenImmersion.isoOfRangeEq g.opensRange.ι g (by rw [Scheme.Opens.range_ι]; rfl)
  have he₀ : e₀.hom ≫ g = g.opensRange.ι := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  refine ⟨g.opensRange, e₀ ≪≫ e, ?_, ?_⟩
  · rw [Iso.trans_hom, Category.assoc, ← he, ← he₀, Category.assoc, Category.assoc, jE_comp_v_eq, ← Category.assoc _ _ 𝔇.p,
      Scheme.homOfLE_ι]
  · intro R' _ _ _ _ _ x₁ hMapsIntoDomain hUmem
    obtain ⟨d, hd⟩ := mem_range_firstChart_of_mem hY hYs 𝔓 𝔇 (x₁.1 (IsLocalRing.closedPoint R')) hMapsIntoDomain
    have hdU : d.1 ∈ 𝔇.p ⁻¹ᵁ U := by
      change 𝔇.p d.1 ∈ U
      rwa [← gluedMap_firstChart_apply hY hYs 𝔓 𝔇 d, hd]
    change x₁.1 (IsLocalRing.closedPoint R') ∈ Set.range g
    refine ⟨⟨d.1, hdU⟩, ?_⟩
    change jE hY hYs 𝔓 𝔇 (𝔇.D.homOfLE hle ⟨d.1, hdU⟩) = _
    rw [Scheme.homOfLE_apply']
    exact hd

theorem isDilatationOnChart_glued_of_disjoint (hanti : ∀ i, Y (i + 1) ⊆ Y i) (i : ℕ) (hi : i < n) (U : X.Opens) (hU : IsAffineOpen U)
    (hUY : ∀ y ∈ U, y ∉ Y (i + 1)) (π : R) (hπ : IsLocalRing.maximalIdeal R = Ideal.span {π}) :
    IsDilatationOnChart f Y (v hY hYs 𝔓 𝔇) i U hU π := by
  obtain ⟨W', e', he', hcatch⟩ := 𝔓.chart i hi U hU hUY π hπ
  let j := jQ hY hYs 𝔓 𝔇
  refine ⟨j ''ᵁ W', (j.isoImage W').symm ≪≫ e', ?_, ?_⟩
  · rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, ← he', ← Scheme.Hom.isoImage_inv_ι j W',
      Category.assoc, Category.assoc, jQ_comp_v_eq]
  · intro R' _ _ _ _ hR' x₁ hMapsIntoDomain hUmem

    have hnot : (x₁.1 ≫ v hY hYs 𝔓 𝔇) (IsLocalRing.closedPoint R') ∉ Y n := fun h =>
      hUY _ hUmem ((antitone_nat_of_succ_le hanti) (Nat.succ_le_of_lt hi) h)
    have hrange : Set.range x₁.1 ⊆ Set.range j := by
      have h1 : x₁.1 (IsLocalRing.closedPoint R') ∈ j.opensRange :=
        mem_range_secondChart_of_notMem hY hYs 𝔓 𝔇 _ (by rwa [Scheme.Hom.comp_apply] at hnot)
      have h2 := range_subset_of_apply_closedPoint_mem (W := j.opensRange) x₁.1 h1
      rwa [Scheme.Opens.range_ι] at h2
    let y := IsOpenImmersion.lift j x₁.1 hrange
    have hy : y ≫ j = x₁.1 := IsOpenImmersion.lift_fac _ _ _
    have hyover : y ≫ 𝔓.w ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R R')) := by
      rw [← jQ_comp_v_eq hY hYs 𝔓 𝔇, ← Category.assoc, ← Category.assoc, hy, Category.assoc]; exact x₁.2
    have h1 : (y ≫ 𝔓.w) (IsLocalRing.closedPoint R') = (x₁.1 ≫ v hY hYs 𝔓 𝔇) (IsLocalRing.closedPoint R') := by
      rw [← jQ_comp_v_eq hY hYs 𝔓 𝔇, ← Category.assoc, hy]
    have hW' := hcatch R' hR' ⟨y, hyover⟩ (by rw [h1]; exact hMapsIntoDomain) (by rw [h1]; exact hUmem)
    change x₁.1 (IsLocalRing.closedPoint R') ∈ j ''ᵁ W'
    rw [← hy, Scheme.Hom.comp_apply]
    exact ⟨_, hW', rfl⟩

def prevSucc [LocallyOfFiniteType f] (hanti : ∀ i, Y (i + 1) ⊆ Y i) : Prev f Y hY (n + 1) where
  Q := X₁ hY hYs 𝔓 𝔇
  w := v hY hYs 𝔓 𝔇
  sep := inferInstance
  loft := inferInstance
  qc := inferInstance
  isoK := isIso_restrict_genericFibreOpen hY hYs 𝔓 𝔇
  isoC := isIso_restrict_C hY hYs 𝔓 𝔇 hanti
  notMem := v_notMem hY hYs 𝔓 𝔇 hanti
  lift := fun R' _ _ _ _ hR' x hx hxn => exists_lift hY hYs 𝔓 𝔇 R' hR' x hx hxn
  chart := by
    intro i hi U hU hUY π hπ
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact isDilatationOnChart_glued_of_disjoint hY hYs 𝔓 𝔇 hanti i hi U hU hUY π hπ
    · exact chart_new hY hYs 𝔓 𝔇 U hU hUY π hπ

end Step

section Consequences

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)}
variable {Y : ℕ → Set X} (hY : ∀ i, IsClosed (Y i)) (hYs : ∀ m, ∀ y ∈ Y m, f y = IsLocalRing.closedPoint R)
variable {X₁ : Scheme.{u}} (v : X₁ ⟶ X) (hC : IsIso (v ∣_ C Y hY 0))

include hYs hC in

theorem isIso_genericFibre (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K] :
    IsIso (pullback.map (v ≫ f) (specGenericFibreInclusion R K) f (specGenericFibreInclusion R K)
      v (𝟙 _) (𝟙 _) (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm)) := by
  refine isIso_pullback_map v f _ (C Y hY 0) hC fun t => ?_
  intro hmem
  have h1 : f (pullback.fst f (specGenericFibreInclusion R K) t) =
      (specGenericFibreInclusion R K) (pullback.snd f (specGenericFibreInclusion R K) t) := by
    rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
  have h2 := hYs 0 _ hmem
  rw [h1] at h2
  exact specMap_apply_ne_closedPoint (algebraMap R K) (IsFractionRing.injective R K) _
    (Ideal.eq_bot_of_prime _) h2

variable [IsSeparated v]
variable (R' : Type u) [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R'] [Algebra R R']
variable (hR' : Ideal.map (algebraMap R R') (IsLocalRing.maximalIdeal R) = IsLocalRing.maximalIdeal R')

include hYs hC hR' in

theorem lift_unique (x₁ x₂ : Spec (CommRingCat.of R') ⟶ X₁) (h : x₁ ≫ v = x₂ ≫ v)
    (hx : x₁ ≫ v ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R R'))) : x₁ = x₂ := by
  haveI := hC
  let K' := FractionRing R'
  let ι := Spec.map (CommRingCat.ofHom (algebraMap R' K'))
  have happ : ι.appTop = (Scheme.ΓSpecIso _).hom ≫ CommRingCat.ofHom (algebraMap R' K') ≫
      (Scheme.ΓSpecIso _).inv := by
    rw [← Scheme.ΓSpecIso_naturality_assoc, Iso.hom_inv_id, Category.comp_id]
  haveI : IsDominant ι := isDominant_of_of_appTop_injective (by
    rw [happ]
    exact (Scheme.ΓSpecIso (CommRingCat.of K')).commRingCatIsoToRingEquiv.symm.injective.comp
      ((IsFractionRing.injective R' K').comp
        (Scheme.ΓSpecIso (CommRingCat.of R')).commRingCatIsoToRingEquiv.injective))
  refine ext_of_isDominant_of_isSeparated v h ι ?_

  have hinj : Function.Injective ((algebraMap R' K').comp (algebraMap R R')) :=
    (IsFractionRing.injective R' K').comp (algebraMap_injective hR')
  have hmem : ∀ y : Spec (CommRingCat.of R') ⟶ X₁,
      y ≫ v ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R R')) →
      Set.range (ι ≫ y) ⊆ Set.range (v ⁻¹ᵁ C Y hY 0).ι := by
    rintro y hy _ ⟨t, rfl⟩
    rw [Scheme.Opens.range_ι]
    change v ((ι ≫ y) t) ∉ Y 0
    intro hmemY
    have h1 := hYs 0 _ hmemY
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, Category.assoc, hy, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp] at h1
    exact specMap_apply_ne_closedPoint _ hinj t (Ideal.eq_bot_of_prime _) h1
  have hx₂ : x₂ ≫ v ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R R')) := by
    rw [← Category.assoc, ← h, Category.assoc, hx]
  let a := IsOpenImmersion.lift (v ⁻¹ᵁ C Y hY 0).ι (ι ≫ x₁) (hmem x₁ hx)
  let b := IsOpenImmersion.lift (v ⁻¹ᵁ C Y hY 0).ι (ι ≫ x₂) (hmem x₂ hx₂)
  have ha : a ≫ (v ⁻¹ᵁ C Y hY 0).ι = ι ≫ x₁ := IsOpenImmersion.lift_fac _ _ _
  have hb : b ≫ (v ⁻¹ᵁ C Y hY 0).ι = ι ≫ x₂ := IsOpenImmersion.lift_fac _ _ _
  have hab : a = b := by
    rw [← cancel_mono (v ∣_ C Y hY 0), ← cancel_mono (C Y hY 0).ι, Category.assoc, Category.assoc,
      morphismRestrict_ι, reassoc_of% ha, reassoc_of% hb, h]
  rw [← ha, ← hb, hab]

end Consequences

section Main

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType f]
variable (Y : ℕ → Set X) (hY : ∀ i, IsClosed (Y i)) (hanti : ∀ i, Y (i + 1) ⊆ Y i)
  (hYs : ∀ m, ∀ y ∈ Y m, f y = IsLocalRing.closedPoint R)

include hanti hYs in
theorem nonempty_prev : ∀ n, Nonempty (Prev f Y hY n)
  | 0 => ⟨prevZero f Y hY hYs⟩
  | n + 1 => by
    obtain ⟨𝔓⟩ := nonempty_prev n
    obtain ⟨D, p, h1, h2, h3, h4, h5⟩ :=
      NeronModelInfra.exists_isAffineHom_isIso_morphismRestrict_iso_affineDilatation_of_isClosed f (Y n) (hY n)
        (hYs n)
    let 𝔇 : Dil f (Y n) := ⟨D, p, h1, h2, h3, h4, h5⟩
    exact ⟨prevSucc hY hYs 𝔓 𝔇 hanti⟩

end Main

end StrataDilatationGluing
p2m_reactivate "FermatProofs.StratifiedAffineDilatation.StrataDilatationGluing"

end
p2m_reactivate "FermatProofs.StratifiedAffineDilatation.StrataDilatationGluing"

theorem solution
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType f]
    (t : ℕ) (Y : ℕ → Set X) (hY : ∀ i, IsClosed (Y i)) (hanti : ∀ i, Y (i + 1) ⊆ Y i) (hYt : Y t = ∅)
    (hYs : ∀ y ∈ Y 0, f y = IsLocalRing.closedPoint R) :
    ∃ (X₁ : Scheme.{u}) (v : X₁ ⟶ X),
      IsSeparated v ∧ LocallyOfFiniteType v ∧ QuasiCompact v ∧
      IsIso (pullback.map (v ≫ f) (specGenericFibreInclusion R K) f (specGenericFibreInclusion R K) v
        (𝟙 _) (𝟙 _) (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm)) ∧
      IsIso (v ∣_ ⟨(Y 0)ᶜ, (hY 0).isOpen_compl⟩) ∧
      (∀ (R' : Type u) [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R'] [Algebra R R'],
        Ideal.map (algebraMap R R') (IsLocalRing.maximalIdeal R) = IsLocalRing.maximalIdeal R' →
        ∀ x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R R'))) f,
          ∃! x₁ : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R R'))) (v ≫ f), x₁.1 ≫ v = x.1) ∧
      (∀ (i : ℕ), i < t → ∀ (U : X.Opens) (hU : IsAffineOpen U), (∀ y ∈ (U : Set X), y ∉ Y (i + 1)) →
        ∀ (π : R), IsLocalRing.maximalIdeal R = Ideal.span {π} →
        ∃ (W : X₁.Opens)
          (e : (W : Scheme.{u}) ≅
            Spec (CommRingCat.of (AffineDilatation.Ring
              (PrimeSpectrum.vanishingIdeal ((fun y : U => hU.primeIdealOf y) '' {y : U | (y : X) ∈ Y i}))
              ((X.presheaf.map (homOfLE le_top).op).hom
                (f.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom π)))))),
          W.ι ≫ v = e.hom ≫
            Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U) (AffineDilatation.Ring
              (PrimeSpectrum.vanishingIdeal ((fun y : U => hU.primeIdealOf y) '' {y : U | (y : X) ∈ Y i}))
              ((X.presheaf.map (homOfLE le_top).op).hom
                (f.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom π)))))) ≫ hU.fromSpec ∧
          ∀ (R' : Type u) [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R'] [Algebra R R'],
            Ideal.map (algebraMap R R') (IsLocalRing.maximalIdeal R) = IsLocalRing.maximalIdeal R' →
            ∀ x₁ : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R R'))) (v ≫ f),
              (x₁.1 ≫ v) (IsLocalRing.closedPoint R') ∈ Y i →
              (x₁.1 ≫ v) (IsLocalRing.closedPoint R') ∈ U →
              x₁.1 (IsLocalRing.closedPoint R') ∈ W) := by
  have hYs' : ∀ m, ∀ y ∈ Y m, f y = IsLocalRing.closedPoint R :=
    fun m y hy => hYs y ((antitone_nat_of_succ_le hanti) (Nat.zero_le m) hy)
  obtain ⟨𝔓⟩ := StrataDilatationGluing.nonempty_prev f Y hY hanti hYs' t
  refine ⟨𝔓.Q, 𝔓.w, 𝔓.sep, 𝔓.loft, 𝔓.qc, StrataDilatationGluing.isIso_genericFibre hY hYs' 𝔓.w 𝔓.isoC K, 𝔓.isoC, ?_,
    fun i hi U hU hUY π hπ => 𝔓.chart i hi U hU hUY π hπ⟩
  intro R' _ _ _ _ hR' x
  obtain ⟨x₁, hx₁⟩ := 𝔓.lift R' hR' x.1 x.2 (by rw [hYt]; exact Set.notMem_empty _)
  refine ⟨⟨x₁, by rw [← Category.assoc, hx₁]; exact x.2⟩, hx₁, ?_⟩
  rintro ⟨x₂, hx₂'⟩ hx₂
  exact Subtype.ext (StrataDilatationGluing.lift_unique hY hYs' 𝔓.w 𝔓.isoC R' hR' x₂ x₁ (hx₂.trans hx₁.symm) hx₂')
end StratifiedAffineDilatation
end FermatProofs
end
section

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra~exists_isAffineHom_isIso_morphismRestrict_iso_affineDilatation_of_isClosed"

universe u

theorem NeronModelInfra.exists_hom_isIso_morphismRestrict_compl_iso_affineDilatation_of_antitone_isClosed
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType f]
    (t : ℕ) (Y : ℕ → Set X) (hY : ∀ i, IsClosed (Y i)) (hanti : ∀ i, Y (i + 1) ⊆ Y i) (hYt : Y t = ∅)
    (hYs : ∀ y ∈ Y 0, f y = IsLocalRing.closedPoint R) :
    ∃ (X₁ : Scheme.{u}) (v : X₁ ⟶ X),
      IsSeparated v ∧ LocallyOfFiniteType v ∧ QuasiCompact v ∧
      IsIso (pullback.map (v ≫ f) (specGenericFibreInclusion R K) f (specGenericFibreInclusion R K) v
        (𝟙 _) (𝟙 _) (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm)) ∧
      IsIso (v ∣_ ⟨(Y 0)ᶜ, (hY 0).isOpen_compl⟩) ∧
      (∀ (R' : Type u) [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R'] [Algebra R R'],
        Ideal.map (algebraMap R R') (IsLocalRing.maximalIdeal R) = IsLocalRing.maximalIdeal R' →
        ∀ x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R R'))) f,
          ∃! x₁ : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R R'))) (v ≫ f), x₁.1 ≫ v = x.1) ∧
      (∀ (i : ℕ), i < t → ∀ (U : X.Opens) (hU : IsAffineOpen U), (∀ y ∈ (U : Set X), y ∉ Y (i + 1)) →
        ∀ (π : R), IsLocalRing.maximalIdeal R = Ideal.span {π} →
        ∃ (W : X₁.Opens)
          (e : (W : Scheme.{u}) ≅
            Spec (CommRingCat.of (AffineDilatation.Ring
              (PrimeSpectrum.vanishingIdeal ((fun y : U => hU.primeIdealOf y) '' {y : U | (y : X) ∈ Y i}))
              ((X.presheaf.map (homOfLE le_top).op).hom
                (f.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom π)))))),
          W.ι ≫ v = e.hom ≫
            Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U) (AffineDilatation.Ring
              (PrimeSpectrum.vanishingIdeal ((fun y : U => hU.primeIdealOf y) '' {y : U | (y : X) ∈ Y i}))
              ((X.presheaf.map (homOfLE le_top).op).hom
                (f.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom π)))))) ≫ hU.fromSpec ∧
          ∀ (R' : Type u) [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R'] [Algebra R R'],
            Ideal.map (algebraMap R R') (IsLocalRing.maximalIdeal R) = IsLocalRing.maximalIdeal R' →
            ∀ x₁ : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R R'))) (v ≫ f),
              (x₁.1 ≫ v) (IsLocalRing.closedPoint R') ∈ Y i →
              (x₁.1 ≫ v) (IsLocalRing.closedPoint R') ∈ U →
              x₁.1 (IsLocalRing.closedPoint R') ∈ W) := by p2m_exact_reverting @_root_.FermatProofs.StratifiedAffineDilatation.solution
end
section
namespace FermatProofs.SmoothnessDefectDecrease

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

universe u

universe v w

open TensorProduct IsLocalRing

noncomputable section

namespace NeronSmootheningDefectDrop

theorem length_torsion_eq_of_equiv {S : Type u} [CommRing S] {M : Type v} {M' : Type w}
    [AddCommGroup M] [Module S M] [AddCommGroup M'] [Module S M'] (e : M ≃ₗ[S] M') :
    Module.length S (Submodule.torsion S M) = Module.length S (Submodule.torsion S M') := by
  have : (Submodule.torsion S M).map (e : M →ₗ[S] M') = Submodule.torsion S M' := by
    ext y
    simp only [Submodule.mem_map, Submodule.mem_torsion_iff]
    constructor
    · rintro ⟨x, ⟨a, ha⟩, rfl⟩
      refine ⟨a, ?_⟩
      change (a : S) • (e : M →ₗ[S] M') x = 0
      change (a : S) • x = 0 at ha
      rw [← map_smul, ha, map_zero]
    · rintro ⟨a, ha⟩
      refine ⟨e.symm y, ⟨a, ?_⟩, by simp⟩
      change (a : S) • e.symm y = 0
      change (a : S) • y = 0 at ha
      rw [← map_smul, ha, map_zero]
  rw [← this]
  exact (e.submoduleMap (Submodule.torsion S M)).length_eq

section Invariance

open TensorProduct

theorem smoothnessDefect_comp_eq {R : Type u} [CommRing R] {U X : Scheme.{u}} (g : U ⟶ X)
    (f : X ⟶ Spec (CommRingCat.of R)) {R' : Type u} [CommRing R'] [IsLocalRing R']
    (a : Spec (CommRingCat.of R') ⟶ U) [IsIso (g.stalkMap (a (IsLocalRing.closedPoint R')))] :
    smoothnessDefect (g ≫ f) a = smoothnessDefect f (a ≫ g) := by
  rw [smoothnessDefect_def, smoothnessDefect_def]
  set p : U := a (IsLocalRing.closedPoint R') with hp
  change _ = (letI : Algebra R (X.presheaf.stalk (g p)) := stalkAlgebra f (g p)
    letI : Algebra (X.presheaf.stalk (g p)) R' := pointAlgebra (a ≫ g)
    Module.length R' (Submodule.torsion R' (R' ⊗[X.presheaf.stalk (g p)] Ω[X.presheaf.stalk (g p)⁄R])))
  letI iRO : Algebra R (X.presheaf.stalk (g p)) := stalkAlgebra f (g p)
  letI iOR' : Algebra (X.presheaf.stalk (g p)) R' := pointAlgebra (a ≫ g)
  letI iRO' : Algebra R (U.presheaf.stalk p) := stalkAlgebra (g ≫ f) p
  letI iO'R' : Algebra (U.presheaf.stalk p) R' := pointAlgebra a
  letI iOO' : Algebra (X.presheaf.stalk (g p)) (U.presheaf.stalk p) := (g.stalkMap p).hom.toAlgebra
  haveI : IsScalarTower R (X.presheaf.stalk (g p)) (U.presheaf.stalk p) :=
    IsScalarTower.of_algebraMap_eq' (by
      apply RingHom.ext
      intro r
      change stalkAlgebraMap (g ≫ f) p r = (g.stalkMap p).hom (stalkAlgebraMap f (g p) r)
      rw [stalkAlgebraMap_apply, stalkAlgebraMap_apply, Scheme.Hom.germ_stalkMap_apply g ⊤ p trivial]
      rfl)
  haveI : IsScalarTower (X.presheaf.stalk (g p)) (U.presheaf.stalk p) R' :=
    IsScalarTower.of_algebraMap_eq' (by
      change (Scheme.stalkClosedPointTo (a ≫ g)).hom = (Scheme.stalkClosedPointTo a).hom.comp (g.stalkMap p).hom
      rw [Scheme.stalkClosedPointTo_comp]
      rfl)
  haveI : IsLocalization.Away (1 : X.presheaf.stalk (g p)) (U.presheaf.stalk p) :=
    IsLocalization.away_of_isUnit_of_bijective _ isUnit_one
      (ConcreteCategory.bijective_of_isIso (g.stalkMap p))
  haveI : Algebra.FormallyEtale (X.presheaf.stalk (g p)) (U.presheaf.stalk p) :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers (1 : X.presheaf.stalk (g p)))
  let e₁ : (U.presheaf.stalk p) ⊗[X.presheaf.stalk (g p)] Ω[X.presheaf.stalk (g p)⁄R] ≃ₗ[U.presheaf.stalk p]
      Ω[U.presheaf.stalk p⁄R] :=
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R (X.presheaf.stalk (g p)) (U.presheaf.stalk p)
  let e₂ : R' ⊗[U.presheaf.stalk p] Ω[U.presheaf.stalk p⁄R] ≃ₗ[R']
      R' ⊗[U.presheaf.stalk p] ((U.presheaf.stalk p) ⊗[X.presheaf.stalk (g p)] Ω[X.presheaf.stalk (g p)⁄R]) :=
    (e₁.symm.baseChange (U.presheaf.stalk p) R' _ _)
  let e₃ : R' ⊗[U.presheaf.stalk p] ((U.presheaf.stalk p) ⊗[X.presheaf.stalk (g p)] Ω[X.presheaf.stalk (g p)⁄R])
      ≃ₗ[R'] R' ⊗[X.presheaf.stalk (g p)] Ω[X.presheaf.stalk (g p)⁄R] :=
    TensorProduct.AlgebraTensorModule.cancelBaseChange (X.presheaf.stalk (g p)) (U.presheaf.stalk p) R' R'
      Ω[X.presheaf.stalk (g p)⁄R]
  exact length_torsion_eq_of_equiv (e₂.trans e₃)

end Invariance

theorem isIso_morphismRestrict_of_le {X Y : Scheme.{u}} (f : X ⟶ Y) {U V : Y.Opens} (hUV : U ≤ V)
    [IsIso (f ∣_ V)] : IsIso (f ∣_ U) := by
  let W : (V : Scheme.{u}).Opens := V.ι ⁻¹ᵁ U
  have hW : V.ι ''ᵁ W = U := by
    apply le_antisymm
    · exact (Scheme.Hom.image_preimage_le _ _)
    · intro y hy
      exact ⟨⟨y, hUV hy⟩, hy, rfl⟩
  have h1 : IsIso (f ∣_ V ∣_ W) := inferInstance
  have h2 : IsIso (f ∣_ (V.ι ''ᵁ W)) :=
    ((MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff (morphismRestrictRestrict f V W)).mp h1
  rwa [hW] at h2

theorem exists_lift_of_apply_closedPoint_mem {U X : Scheme.{u}} (g : U ⟶ X) [IsOpenImmersion g]
    {R' : Type u} [CommRing R'] [IsLocalRing R'] (a : Spec (CommRingCat.of R') ⟶ X)
    (h : a (IsLocalRing.closedPoint R') ∈ Set.range g) :
    ∃ a' : Spec (CommRingCat.of R') ⟶ U, a' ≫ g = a := by
  have hrange : Set.range a ⊆ Set.range g := by
    rintro _ ⟨z, rfl⟩
    have hz : a z ⤳ a (IsLocalRing.closedPoint R') :=
      (IsLocalRing.specializes_closedPoint z).map a.continuous
    exact g.isOpenEmbedding.isOpen_range.stableUnderGeneralization hz h
  exact ⟨IsOpenImmersion.lift g a hrange, IsOpenImmersion.lift_fac _ _ _⟩

section Chart

variable {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
  (U : X.Opens) (hU : IsAffineOpen U)

abbrev chartAlgebra : Algebra R Γ(X, U) :=
  ((X.presheaf.map (homOfLE le_top).op).hom.comp
    (f.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom)).toAlgebra

theorem fromSpec_comp_eq :
    hU.fromSpec ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R Γ(X, U) (self := chartAlgebra f U))) := by
  have h := IsAffineOpen.SpecMap_appLE_fromSpec f (isAffineOpen_top (Spec (CommRingCat.of R))) hU
    (V := U) (U := ⊤) le_top
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp] at h
  rw [← h]
  congr 1

include hU in

theorem finiteType_chartAlgebra [LocallyOfFiniteType f] :
    @Algebra.FiniteType R Γ(X, U) _ _ (chartAlgebra f U) := by
  have h := f.finiteType_appLE (isAffineOpen_top (Spec (CommRingCat.of R))) hU (le_top : U ≤ f ⁻¹ᵁ ⊤)
  have h' := h.comp (RingHom.FiniteType.of_surjective (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of R)).inv).surjective)
  exact h'

end Chart

section GenericPoint

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
  {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType f]

theorem apply_bot_mem_smoothLocus (hK : Smooth (pullback.snd f (specGenericFibreInclusion R K)))
    {R' : Type u} [CommRing R'] [IsDomain R'] [Algebra R R'] (hinj : Function.Injective (algebraMap R R'))
    (a : Spec (CommRingCat.of R') ⟶ X) (ha : a ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R R'))) :
    a (⊥ : PrimeSpectrum R') ∈ f.smoothLocus := by
  haveI := hK
  have h1 : f (a (⊥ : PrimeSpectrum R')) = (⊥ : PrimeSpectrum R) := by
    rw [← Scheme.Hom.comp_apply, ha]
    apply PrimeSpectrum.ext
    change Ideal.comap (algebraMap R R') ⊥ = ⊥
    exact Ideal.comap_bot_of_injective _ hinj
  have h2 : (specGenericFibreInclusion R K) (⊥ : PrimeSpectrum K) = (⊥ : PrimeSpectrum R) := by
    rw [specGenericFibreInclusion_eq]
    apply PrimeSpectrum.ext
    change Ideal.comap (algebraMap R K) ⊥ = ⊥
    exact Ideal.comap_bot_of_injective _ (IsFractionRing.injective R K)
  obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := f)
    (g := specGenericFibreInclusion R K) (a (⊥ : PrimeSpectrum R')) (⊥ : PrimeSpectrum K) (by rw [h1, h2])
  haveI : Flat (specGenericFibreInclusion R K) := by
    rw [specGenericFibreInclusion_eq, HasRingHomProperty.Spec_iff (P := @Flat), CommRingCat.hom_ofHom]
    have : Module.Flat R K := IsLocalization.flat K (nonZeroDivisors R)
    exact RingHom.flat_algebraMap_iff.mpr this
  have hle := AlgebraicGeometry.Scheme.Hom.smoothLocus_le_preimage_of_isPullback
    (IsPullback.of_hasPullback f (specGenericFibreInclusion R K))
  have hz' : z ∈ (pullback.snd f (specGenericFibreInclusion R K)).smoothLocus := by
    rw [Scheme.Hom.smoothLocus_eq_top]; trivial
  have := hle hz'
  rwa [Scheme.Hom.mem_preimage, hz] at this

end GenericPoint

section SmoothLocusChart

variable {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
  [LocallyOfFinitePresentation f] (U : X.Opens) (hU : IsAffineOpen U)

theorem mem_smoothLocus_iff_mem_algebra_smoothLocus (x : X) (hx : x ∈ U) :
    x ∈ f.smoothLocus ↔
      (letI : Algebra R Γ(X, U) := chartAlgebra f U
       hU.primeIdealOf ⟨x, hx⟩ ∈ Algebra.smoothLocus R Γ(X, U)) := by
  letI iR : Algebra R Γ(X, U) := chartAlgebra f U
  letI iΓ : Algebra Γ(Spec (CommRingCat.of R), ⊤) Γ(X, U) := (f.appLE ⊤ U le_top).hom.toAlgebra
  letI iRΓ : Algebra R Γ(Spec (CommRingCat.of R), ⊤) := (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom.toAlgebra
  haveI : IsScalarTower R Γ(Spec (CommRingCat.of R), ⊤) Γ(X, U) :=
    IsScalarTower.of_algebraMap_eq' rfl
  rw [Scheme.Hom.mem_smoothLocus,
    AlgebraicGeometry.formallySmooth_stalkMap_iff ⊤ (isAffineOpen_top _) U hU le_top hx]
  change Algebra.IsSmoothAt Γ(Spec (CommRingCat.of R), ⊤) (hU.primeIdealOf ⟨x, hx⟩).asIdeal ↔
    Algebra.IsSmoothAt R (hU.primeIdealOf ⟨x, hx⟩).asIdeal
  haveI : IsLocalization.Away (1 : R) Γ(Spec (CommRingCat.of R), ⊤) :=
    IsLocalization.away_of_isUnit_of_bijective _ isUnit_one
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of R)).inv)
  haveI : Algebra.FormallyEtale R Γ(Spec (CommRingCat.of R), ⊤) :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers (1 : R))
  exact (Algebra.FormallySmooth.iff_restrictScalars (R := R) (A := Γ(Spec (CommRingCat.of R), ⊤))).symm

end SmoothLocusChart

theorem primeIdealOf_fromSpec_apply {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    (z : PrimeSpectrum Γ(X, U)) (h : hU.fromSpec z ∈ U) :
    hU.primeIdealOf ⟨hU.fromSpec z, h⟩ = z := by
  apply hU.fromSpec.isOpenEmbedding.injective
  rw [IsAffineOpen.fromSpec_primeIdealOf]

end NeronSmootheningDefectDrop

end

open NeronSmootheningDefectDrop in
theorem solution
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType f] [QuasiCompact f]
    (hK : Smooth (pullback.snd f (specGenericFibreInclusion R K))) :
    ∃ (X₁ : Scheme.{u}) (v : X₁ ⟶ X),
      IsSeparated v ∧ LocallyOfFiniteType (v ≫ f) ∧ QuasiCompact (v ≫ f) ∧
      IsIso (pullback.map (v ≫ f) (specGenericFibreInclusion R K) f (specGenericFibreInclusion R K) v
        (𝟙 _) (𝟙 _) (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm)) ∧
      IsIso (v ∣_ f.smoothLocus) ∧
      (∀ (R' : Type u) [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R'] [Algebra R R']
        [IsLocalHom (algebraMap R R')], IsIndexOneExtension R R' →
        ∀ x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R R'))) f,
          ∃ x₁ : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R R'))) (v ≫ f),
            x₁.1 ≫ v = x.1) ∧
      (∀ (R' : Type u) [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R'] [Algebra R R']
        [IsLocalHom (algebraMap R R')], IsIndexOneExtension R R' →
        ∀ x₁ : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R R'))) (v ≫ f),
          smoothnessDefect (v ≫ f) x₁.1 + 1 ≤ max 1 (smoothnessDefect f (x₁.1 ≫ v)))  := by
  classical
  obtain ⟨t, Y, hYc, hanti, hYt, hYs, hYsm, hY0, comp_eq_chart⟩ :=
    NeronModelInfra.exists_antitone_isClosed_forall_indexOne_chart_of_smooth_pullback_snd K f hK
  obtain ⟨X₁, v, hsep, hlft, hqc, hiso, hisoY, hlift, hW⟩ :=
    NeronModelInfra.exists_hom_isIso_morphismRestrict_compl_iso_affineDilatation_of_antitone_isClosed
      K f t Y hYc hanti hYt hYs
  haveI := hsep; haveI := hlft; haveI := hqc
  refine ⟨X₁, v, hsep, inferInstance, inferInstance, hiso, ?_, ?_, ?_⟩
  ·
    haveI := hisoY
    exact isIso_morphismRestrict_of_le v (U := f.smoothLocus) (V := ⟨(Y 0)ᶜ, (hYc 0).isOpen_compl⟩)
      (fun y hy hy0 => hYsm y hy0 hy)
  · intro R' _ _ _ _ _ hR' x
    obtain ⟨x₁, hx₁, -⟩ := hlift R' hR'.map_maximalIdeal x
    exact ⟨x₁, hx₁⟩
  · intro R' _ _ _ _ _ hR' x₁

    let x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R R'))) f :=
      ⟨x₁.1 ≫ v, by rw [Category.assoc]; exact x₁.2⟩
    have hinj : Function.Injective (algebraMap R R') := by
      rw [RingHom.injective_iff_ker_eq_bot]
      by_contra hne
      have hmax : (RingHom.ker (algebraMap R R')).IsMaximal :=
        (RingHom.ker_isPrime (algebraMap R R')).isMaximal hne
      have hker : RingHom.ker (algebraMap R R') = maximalIdeal R := IsLocalRing.eq_maximalIdeal hmax
      have : maximalIdeal R' = ⊥ := by
        rw [← hR'.map_maximalIdeal, ← hker, Ideal.map_eq_bot_iff_le_ker]
      exact IsDiscreteValuationRing.not_a_field R' this
    have hgen : (x₁.1 ≫ v) (⊥ : PrimeSpectrum R') ∈ f.smoothLocus :=
      apply_bot_mem_smoothLocus K f hK hinj (x₁.1 ≫ v) x.2
    obtain ⟨π, hπirr⟩ := IsDiscreteValuationRing.exists_irreducible R
    have hπ : maximalIdeal R = Ideal.span {π} :=
      (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπirr

    set s : X := (x₁.1 ≫ v) (IsLocalRing.closedPoint R') with hs_def
    by_cases hs : s ∈ Y 0
    swap
    ·
      have hsm : s ∈ (f.smoothLocus : Set X) := by
        by_contra h; exact hs (hY0 R' hR' x h)
      have h0 : smoothnessDefect f (x₁.1 ≫ v) = 0 :=
        (NeronModelInfra.smoothnessDefect_eq_zero_iff_apply_closedPoint_mem_smoothLocus f (x₁.1 ≫ v) hgen).mpr
          hsm
      let V : X.Opens := ⟨(Y 0)ᶜ, (hYc 0).isOpen_compl⟩
      haveI : IsIso (v ∣_ V) := hisoY
      have hx₁V : x₁.1 (IsLocalRing.closedPoint R') ∈ Set.range (v ⁻¹ᵁ V).ι := by
        rw [Scheme.Opens.range_ι]; exact hs
      obtain ⟨y, hy⟩ := exists_lift_of_apply_closedPoint_mem (v ⁻¹ᵁ V).ι x₁.1 hx₁V
      have e1 : smoothnessDefect (v ≫ f) x₁.1 = smoothnessDefect f (x₁.1 ≫ v) := by
        rw [← hy, ← smoothnessDefect_comp_eq ((v ⁻¹ᵁ V).ι) (v ≫ f) y]
        have hfac : (v ⁻¹ᵁ V).ι ≫ v ≫ f = (v ∣_ V) ≫ (V.ι ≫ f) := by
          rw [← Category.assoc, ← morphismRestrict_ι, Category.assoc]
        rw [hfac, smoothnessDefect_comp_eq (v ∣_ V) (V.ι ≫ f) y, smoothnessDefect_comp_eq V.ι f (y ≫ v ∣_ V),
          Category.assoc, Category.assoc, morphismRestrict_ι]
      rw [e1, h0]
      simp
    ·
      have hex : ∃ j, s ∉ Y j := ⟨t, by rw [hYt]; exact Set.notMem_empty s⟩
      have hj : s ∉ Y (Nat.find hex) := Nat.find_spec hex
      have hj0 : Nat.find hex ≠ 0 := fun h => by rw [h] at hj; exact hj hs
      obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hj0
      have hsi : s ∈ Y i := by
        by_contra h; exact Nat.find_min hex (show i < Nat.find hex by omega) h
      have hsi1 : s ∉ Y (i + 1) := by have h' := hj; rwa [hi] at h'
      have hit : i < t := by
        have := Nat.find_le (h := hex) (n := t) (by rw [hYt]; exact Set.notMem_empty s)
        omega
      obtain ⟨U, hU, hxU, hUY, hN, hgood⟩ := comp_eq_chart i hit R' hR' x hsi hsi1
      obtain ⟨W, e, hWv, hWpt⟩ := hW i hit U hU hUY π hπ
      have hx₁W : x₁.1 (IsLocalRing.closedPoint R') ∈ W := hWpt R' hR'.map_maximalIdeal x₁ hsi hxU
      letI iRA : Algebra R Γ(X, U) := chartAlgebra f U

      let J : Ideal Γ(X, U) :=
        PrimeSpectrum.vanishingIdeal ((fun y : U => hU.primeIdealOf y) '' {y : U | (y : X) ∈ Y i})
      let A' : Type u := AffineDilatation.Ring J (algebraMap R Γ(X, U) π)

      obtain ⟨a, ha⟩ := exists_lift_of_apply_closedPoint_mem hU.fromSpec (x₁.1 ≫ v)
        (by rw [IsAffineOpen.range_fromSpec]; exact hxU)
      have hfS := fromSpec_comp_eq f U hU

      obtain ⟨y₁, hy₁⟩ := exists_lift_of_apply_closedPoint_mem W.ι x₁.1 (by rw [Scheme.Opens.range_ι]; exact hx₁W)
      set z : Spec (CommRingCat.of R') ⟶ Spec (CommRingCat.of A') := y₁ ≫ e.hom with hz
      have hza : z ≫ Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U) A')) = a := by
        rw [← cancel_mono hU.fromSpec, Category.assoc, ha, ← hy₁, hz]
        simp only [Category.assoc]
        rw [hWv]

      set φr := Spec.preimage a with hφr
      set φ'r := Spec.preimage z with hφ'r
      have haφ : Spec.map φr = a := Spec.map_preimage a
      have hzφ : Spec.map φ'r = z := Spec.map_preimage z
      have hcompat : CommRingCat.ofHom (algebraMap R Γ(X, U)) ≫ φr = CommRingCat.ofHom (algebraMap R R') := by
        apply Spec.map_injective
        rw [Spec.map_comp, haφ, ← hfS, ← Category.assoc, ha, Category.assoc]
        exact x₁.2
      have hcompat' : CommRingCat.ofHom (algebraMap Γ(X, U) A') ≫ φ'r = φr := by
        apply Spec.map_injective
        rw [Spec.map_comp, hzφ, hza, haφ]
      let φ : Γ(X, U) →ₐ[R] R' := AlgHom.mk φr.hom fun r => by
        have := congrArg (fun ψ => ψ.hom r) hcompat
        first | exact this | simpa only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp, Function.comp_apply] using this
      let φ' : A' →ₐ[R] R' := AlgHom.mk φ'r.hom fun r => by
        have h1 := congrArg (fun ψ => ψ.hom (algebraMap R Γ(X, U) r)) hcompat'
        have h2 := congrArg (fun ψ => ψ.hom r) hcompat
        simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp, Function.comp_apply] at h1 h2
        change φ'r.hom (algebraMap R A' r) = algebraMap R R' r
        rw [IsScalarTower.algebraMap_apply R Γ(X, U) A' r]
        exact h1.trans h2
      have hφ' : ∀ b : Γ(X, U), φ' (algebraMap Γ(X, U) A' b) = φ b := fun b => by
        have := congrArg (fun ψ => ψ.hom b) hcompat'
        first | exact this | simpa only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp, Function.comp_apply] using this

      have hsU : hU.fromSpec (a (IsLocalRing.closedPoint R')) = s := by
        rw [← Scheme.Hom.comp_apply, ha]
      have h𝔭 : hU.primeIdealOf ⟨s, hxU⟩ = a (IsLocalRing.closedPoint R') := by
        have := primeIdealOf_fromSpec_apply hU (a (IsLocalRing.closedPoint R')) (hsU.symm ▸ hxU)
        convert this using 3; exact hsU.symm
      have h𝔭' : (hU.primeIdealOf ⟨s, hxU⟩).asIdeal = (maximalIdeal R').comap φ := by
        rw [h𝔭, ← haφ]; rfl
      have hJ𝔭 : J ≤ (hU.primeIdealOf ⟨s, hxU⟩).asIdeal := fun g hg =>
        (PrimeSpectrum.mem_vanishingIdeal _ _).mp hg _ ⟨⟨s, hxU⟩, hsi, rfl⟩
      let 𝔮 : Ideal (Γ(X, U) ⧸ J) := (hU.primeIdealOf ⟨s, hxU⟩).asIdeal.map (Ideal.Quotient.mk J)
      haveI h𝔮p : 𝔮.IsPrime :=
        Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
      have h𝔮c : 𝔮.comap (Ideal.Quotient.mk J) = (hU.primeIdealOf ⟨s, hxU⟩).asIdeal := by
        rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker,
          sup_eq_left.mpr hJ𝔭]

      have hπJ : algebraMap R Γ(X, U) π ∈ J := by
        rw [PrimeSpectrum.mem_vanishingIdeal]
        rintro _ ⟨y, hy, rfl⟩
        have hy0 : (y : X) ∈ Y 0 := (antitone_nat_of_succ_le hanti (Nat.zero_le i)) hy
        have h1 : (hU.fromSpec ≫ f) (hU.primeIdealOf y) = IsLocalRing.closedPoint R := by
          rw [Scheme.Hom.comp_apply, IsAffineOpen.fromSpec_primeIdealOf]; exact hYs _ hy0
        rw [hfS] at h1
        have h2 : π ∈ ((Spec.map (CommRingCat.ofHom (algebraMap R Γ(X, U)))) (hU.primeIdealOf y)).asIdeal := by
          rw [h1]
          change π ∈ maximalIdeal R
          rw [hπ]; exact Ideal.mem_span_singleton_self π
        exact h2
      have hle : maximalIdeal R ≤ J.comap (algebraMap R Γ(X, U)) := by
        rw [hπ, Ideal.span_singleton_le_iff_mem]; exact hπJ
      letI ik : Algebra (ResidueField R) (Γ(X, U) ⧸ J) := (Ideal.quotientMap J (algebraMap R Γ(X, U)) hle).toAlgebra
      haveI : IsScalarTower R (ResidueField R) (Γ(X, U) ⧸ J) :=
        IsScalarTower.of_algebraMap_eq' (RingHom.ext fun r => rfl)
      obtain ⟨hsmooth, hfree⟩ := hgood 𝔮 h𝔮c

      have hbotU : (x₁.1 ≫ v) (⊥ : PrimeSpectrum R') ∈ U := by
        have hb0 : (x₁.1 ≫ v) (⊥ : PrimeSpectrum R') = hU.fromSpec (a (⊥ : PrimeSpectrum R')) := by
          rw [← Scheme.Hom.comp_apply, ha]
        have hr := hU.range_fromSpec
        rw [Set.ext_iff] at hr
        rw [hb0]
        exact (hr _).mp ⟨_, rfl⟩
      have hgen' : PrimeSpectrum.comap φ.toRingHom (⊥ : PrimeSpectrum R') ∈ Algebra.smoothLocus R Γ(X, U) := by
        have key := (mem_smoothLocus_iff_mem_algebra_smoothLocus f U hU _ hbotU).mp hgen
        have hpt : hU.primeIdealOf ⟨(x₁.1 ≫ v) (⊥ : PrimeSpectrum R'), hbotU⟩ = a (⊥ : PrimeSpectrum R') := by
          have hb : hU.fromSpec (a (⊥ : PrimeSpectrum R')) = (x₁.1 ≫ v) (⊥ : PrimeSpectrum R') := by
            rw [← Scheme.Hom.comp_apply, ha]
          have := primeIdealOf_fromSpec_apply hU (a (⊥ : PrimeSpectrum R')) (hb.symm ▸ hbotU)
          convert this using 3; exact hb.symm
        rw [hpt, ← haφ] at key
        exact key

      haveI : Algebra.FiniteType R Γ(X, U) := finiteType_chartAlgebra f U hU
      have key := NeronModelInfra.smoothnessDefect_affineDilatation_add_one_le_of_isSmoothAt_of_mem_freeLocus
        π hπ J hπJ hN R' hR' φ hgen' 𝔮 (by rw [h𝔮c, h𝔭']) hsmooth hfree φ' hφ'

      have e_right : smoothnessDefect f (x₁.1 ≫ v) =
          smoothnessDefect (Spec.map (CommRingCat.ofHom (algebraMap R Γ(X, U))))
            (Spec.map (CommRingCat.ofHom φ.toRingHom)) := by
        rw [← ha, ← smoothnessDefect_comp_eq hU.fromSpec f a, hfS, ← haφ]
        rfl
      have hsc : CommRingCat.ofHom (algebraMap R Γ(X, U)) ≫ CommRingCat.ofHom (algebraMap Γ(X, U) A') =
          CommRingCat.ofHom (algebraMap R A') := by
        rw [← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq R Γ(X, U) A']
      have e_left : smoothnessDefect (v ≫ f) x₁.1 =
          smoothnessDefect (Spec.map (CommRingCat.ofHom (algebraMap R A')))
            (Spec.map (CommRingCat.ofHom φ'.toRingHom)) := by
        rw [← hy₁, ← smoothnessDefect_comp_eq W.ι (v ≫ f) y₁]
        have hWvf : W.ι ≫ v ≫ f =
            e.hom ≫ (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U) A')) ≫ hU.fromSpec ≫ f) := by
          rw [← Category.assoc, hWv]; simp only [Category.assoc]
        rw [hWvf, smoothnessDefect_comp_eq e.hom _ y₁, hfS, ← Spec.map_comp, hsc, ← hz, ← hzφ]
        rfl
      rw [e_left, e_right]
      exact key
end SmoothnessDefectDecrease
end FermatProofs
end
section
attribute [-simp] AffineDilatation.coe_divElem

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

universe u

theorem NeronModelInfra.exists_hom_isIso_smoothnessDefect_add_one_le_of_smooth_pullback_snd
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType f] [QuasiCompact f]
    (hK : Smooth (pullback.snd f (specGenericFibreInclusion R K))) :
    ∃ (X₁ : Scheme.{u}) (v : X₁ ⟶ X),
      IsSeparated v ∧ LocallyOfFiniteType (v ≫ f) ∧ QuasiCompact (v ≫ f) ∧
      IsIso (pullback.map (v ≫ f) (specGenericFibreInclusion R K) f (specGenericFibreInclusion R K) v
        (𝟙 _) (𝟙 _) (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm)) ∧
      IsIso (v ∣_ f.smoothLocus) ∧
      (∀ (R' : Type u) [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R'] [Algebra R R']
        [IsLocalHom (algebraMap R R')], IsIndexOneExtension R R' →
        ∀ x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R R'))) f,
          ∃ x₁ : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R R'))) (v ≫ f),
            x₁.1 ≫ v = x.1) ∧
      (∀ (R' : Type u) [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R'] [Algebra R R']
        [IsLocalHom (algebraMap R R')], IsIndexOneExtension R R' →
        ∀ x₁ : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R R'))) (v ≫ f),
          smoothnessDefect (v ≫ f) x₁.1 + 1 ≤ max 1 (smoothnessDefect f (x₁.1 ≫ v))) := by p2m_exact_reverting @_root_.FermatProofs.SmoothnessDefectDecrease.solution
end
