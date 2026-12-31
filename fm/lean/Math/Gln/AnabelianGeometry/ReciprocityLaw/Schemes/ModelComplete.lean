import Gln.AnabelianGeometry.ReciprocityLaw.Schemes.ModelRings
import Gln.AnabelianGeometry.ReciprocityLaw.Schemes.ModelGluing
import Gln.AnabelianGeometry.ReciprocityLaw.Schemes.ModelSmooth
import Gln.AnabelianGeometry.ReciprocityLaw.Schemes.ModelIntegral

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Schemes.Model
open CategoryTheory AlgebraicGeometry IsLocalRing

variable {k F : Type} [Field k] [Field F] [Algebra k F] {X : Scheme.{0}} {f : X ⟶ Spec (.of k)}
  {η : Spec (.of F) ⟶ X}

variable (f η) in
def IsNormalModel : Prop :=
  ∀ x : X, ∃ (A : Subalgebra k F) (i : Spec (.of A) ⟶ X), IsCurveRing A ∧ IsOpenImmersion i ∧
    i ≫ f = specMap (algebraMap k A) ∧ specMap (algebraMap A F) ≫ i = η ∧ x ∈ Set.range i

def IsCentre (η : Spec (.of F) ⟶ X) (v : ValuationSubring F) (x : X) : Prop :=
  ∃ g, specMap v.subtype ≫ g = η ∧ centre g = x

theorem isDominant_specMap {R S : Type} [CommRing R] [CommRing S] {φ : R →+* S}
    (h : Function.Injective φ) : IsDominant (specMap φ) :=
  ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical φ).2
    (((RingHom.injective_iff_ker_eq_bot φ).1 h).trans_le bot_le)⟩

namespace IsCentre
variable {v : ValuationSubring F}

theorem unique (f : X ⟶ Spec (.of k)) [IsSeparated f] {x y : X} (hx : IsCentre η v x)
    (hy : IsCentre η v y) : x = y := by
  obtain ⟨g, hg, rfl⟩ := hx
  obtain ⟨g', hg', rfl⟩ := hy
  have := isDominant_specMap v.subtype_injective
  have : X.IsSeparated := ⟨by rw [← Limits.terminal.comp_from f]; infer_instance⟩
  rw [ext_of_isDominant (specMap v.subtype) (hg.trans hg'.symm)]

variable {A : Subalgebra k F} (hA : IsCurveRing A) {i : Spec (.of A) ⟶ X} [IsOpenImmersion i]
  (hi : specMap (algebraMap A F) ≫ i = η) {p : Spec (.of A)} (h : IsCentre η v (i p))
include hA hi h

theorem mem_iff (x : F) : x ∈ v ↔
    ∃ a b : A, b ∉ PrimeSpectrum.asIdeal (R := A) p ∧ x * algebraMap A F b = algebraMap A F a := by
  have := hA.isDedekindDomain
  have := hA.isFractionRing
  obtain ⟨g, hg, hp⟩ := h
  obtain ⟨φ, rfl⟩ := exists_specMap_of_centre_mem i ⟨p, hp.symm⟩
  rw [← hi, specMap_comp_assoc, cancel_mono, specMap_inj] at hg
  obtain rfl : centre (specMap φ) = p := i.isOpenEmbedding.injective hp
  exact mem_valuationSubring_iff φ hg x

theorem ne_bot (hv : v ≠ ⊤) : PrimeSpectrum.asIdeal (R := A) p ≠ ⊥ := by
  have := hA.isFractionRing
  refine fun h0 ↦ hv (top_unique fun x _ ↦ (h.mem_iff hA hi x).2 ?_)
  obtain ⟨⟨a, b⟩, e⟩ := IsLocalization.surj (nonZeroDivisors A) x
  exact ⟨a, b, by simp [h0], e⟩

end IsCentre

namespace IsNormalModel
variable (H : IsNormalModel f η)
include H

set_option backward.isDefEq.respectTransparency.types false in
theorem smooth [CharZero k] : SmoothOfRelativeDimension 1 f := by
  refine of_forall_exists_isOpenImmersion (@SmoothOfRelativeDimension 1) fun x ↦ ?_
  obtain ⟨A, i, ⟨_, _, _, hA⟩, hi, hf, -, hx⟩ := H x
  exact ⟨_, i, hi, hx, hf ▸ smooth_of_isDedekindDomain k A hA⟩

theorem isReduced : IsReduced X := by
  choose A i _ hi _ _ hx using H
  let 𝒰 : X.OpenCover := Scheme.Cover.mkOfCovers X _ i (fun x ↦ ⟨x, hx x⟩) hi
  have (x : 𝒰.I₀) : AlgebraicGeometry.IsReduced (𝒰.X x) :=
    inferInstanceAs (AlgebraicGeometry.IsReduced (Spec (.of (A x))))
  exact .of_openCover X 𝒰

theorem comp_eq : η ≫ f = specMap (algebraMap k F) := by
  obtain ⟨A, i, -, -, hf, hη, -⟩ := H (centre η)
  rw [← hη, Category.assoc, hf, specMap_comp, ← IsScalarTower.algebraMap_eq]

theorem isPreimmersion : IsPreimmersion η := by
  obtain ⟨A, i, hA, _, -, hη, -⟩ := H (centre η)
  have := hA.isFractionRing
  have := IsPreimmersion.of_isLocalization (S := F) (nonZeroDivisors A)
  rw [← hη]
  infer_instance

theorem isDominant : IsDominant η := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨A, i, -, -, -, rfl, p, rfl⟩ := H x
  refine map_mem_closure i.continuous
    ((isDominant_specMap (FaithfulSMul.algebraMap_injective A F)).denseRange p) ?_
  rintro _ ⟨y, rfl⟩
  exact ⟨y, rfl⟩

theorem geometricallyIntegral [CharZero k] (h : algebraicClosure k F = ⊥) :
    GeometricallyIntegral f :=
  have := H.isReduced
  have := H.isDominant
  geometricallyIntegral_of_isDominant h f η H.comp_eq

variable {v w : ValuationSubring F} {x : X}

theorem exists_isCentre [IsProper f] (hv : ∀ c, algebraMap k F c ∈ v) : ∃ x, IsCentre η v x := by
  have h : UniversallyClosed f := inferInstance
  rw [UniversallyClosed.eq_valuativeCriterion] at h
  obtain ⟨g, hg, -⟩ := h.1
    { R := v, K := F, i₁ := η, i₂ := specMap ((algebraMap k F).codRestrict v hv)
      commSq := ⟨by rw [H.comp_eq, specMap_comp]; rfl⟩ }
  exact ⟨_, g, hg, rfl⟩

theorem eq_of_isCentre (hv : IsCentre η v x) (hw : IsCentre η w x) : v = w := by
  obtain ⟨A, i, hA, _, -, hη, p, rfl⟩ := H x
  ext y
  rw [hv.mem_iff hA hη, hw.mem_iff hA hη]

theorem not_isCentre (hv : v ≠ ⊤) : ¬ IsCentre η v (centre η) := by
  intro h
  obtain ⟨A, i, hA, _, -, hη, -⟩ := H (centre η)
  rw [show centre η = i (centre (specMap (algebraMap A F))) from congrArg centre hη.symm] at h
  refine h.ne_bot hA hη hv (?_ : (maximalIdeal F).comap (algebraMap A F) = ⊥)
  rw [maximalIdeal_eq_bot, Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective A F)]

theorem isClosed_singleton (hv : v ≠ ⊤) (h : IsCentre η v x) : IsClosed {x} := by
  refine isClosed_of_closure_subset fun y hy ↦ ?_
  rw [← specializes_iff_mem_closure] at hy
  obtain ⟨A, i, hA, _, -, hη, q, rfl⟩ := H y
  obtain ⟨p, rfl⟩ := hy.mem_open i.isOpenEmbedding.isOpen_range ⟨q, rfl⟩
  have := hA.isDedekindDomain
  have hp := (PrimeSpectrum.isClosed_singleton_iff_isMaximal (R := A) p).2
    ((PrimeSpectrum.isPrime (R := A) p).isMaximal (h.ne_bot hA hη hv))
  exact congrArg i ((i.isOpenEmbedding.isInducing.specializes_iff.1 hy).mem_closed hp rfl)

end IsNormalModel

variable (k F) [CharZero k] [Algebra.EssFiniteType k F]

theorem exists_isNormalModel (hF : Algebra.trdeg k F = 1) :
    ∃ (X : Scheme) (f : X ⟶ Spec (.of k)) (η : Spec (.of F) ⟶ X),
      IsNormalModel f η ∧ IsProper f := by
  obtain ⟨t, ht⟩ := (trdeg_ne_zero_iff (R := k) (A := F)).1 (by simp [hF])
  obtain ⟨s, hs, h⟩ : ∃ s, Transcendental k s ∧ t * s = 1 :=
    ⟨t⁻¹, fun h ↦ ht (IsAlgebraic.inv_iff.1 h), mul_inv_cancel₀ fun h ↦ ht (h ▸ isAlgebraic_zero)⟩
  obtain ⟨B, hB⟩ : ∃ B, chartRing k t ⊔ chartRing k s = B := ⟨_, rfl⟩
  let _ := (Subalgebra.inclusion (le_sup_left.trans hB.le)).toAlgebra
  let _ := (Subalgebra.inclusion (le_sup_right.trans hB.le)).toAlgebra
  have := isLocalization_chartRing h hB
  have := isLocalization_chartRing ((mul_comm _ _).trans h) ((sup_comm _ _).trans hB)
  obtain ⟨X, f, i, j, H⟩ := exists_isGlued (k := k) (C := B) (coordinate k t) (coordinate k s) rfl
  have hη := specMap (algebraMap B F) ≫= H.condition
  rw [specMap_comp_assoc, specMap_comp_assoc] at hη
  have hX : IsNormalModel f (specMap (algebraMap (chartRing k t) F) ≫ i) := fun x ↦
    (H.cover x).elim
      (⟨_, i, isCurveRing_chartRing hF ht, H.isOpenImmersion_left, H.left_comp, rfl, ·⟩)
      (⟨_, j, isCurveRing_chartRing hF hs, H.isOpenImmersion_right, H.right_comp, hη.symm, ·⟩)
  have := hX.smooth
  have := SmoothOfRelativeDimension.smooth 1 f
  exact ⟨X, f, _, hX, H.isProper (a := coordinate k t) (b := coordinate k s) (Subtype.ext h)
    (isIntegral_aeval_coordinate t) (isIntegral_aeval_coordinate s)⟩

theorem exists_completeModel (hF : Algebra.trdeg k F = 1) (hk : algebraicClosure k F = ⊥) :
    ∃ (X : Scheme) (f : X ⟶ Spec (.of k)) (η : Spec (.of F) ⟶ X),
      SmoothOfRelativeDimension 1 f ∧ IsProper f ∧ GeometricallyIntegral f ∧
      η ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k F)) ∧ IsPreimmersion η ∧ IsDominant η := by
  obtain ⟨X, f, η, H, hf⟩ := exists_isNormalModel k F hF
  exact ⟨X, f, η, H.smooth, hf, H.geometricallyIntegral hk, H.comp_eq, H.isPreimmersion,
    H.isDominant⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Schemes.Model
