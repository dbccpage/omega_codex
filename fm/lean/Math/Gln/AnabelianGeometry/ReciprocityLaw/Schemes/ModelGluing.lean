import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Schemes.Model
open CategoryTheory Limits AlgebraicGeometry IsLocalRing

section specMap
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T] {X : Scheme.{0}}

abbrev specMap (φ : R →+* S) : Spec (.of S) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom φ)

@[reassoc]
theorem specMap_comp (φ : R →+* S) (ψ : S →+* T) : specMap ψ ≫ specMap φ = specMap (ψ.comp φ) :=
  (Spec.map_comp _ _).symm

theorem specMap_inj {φ ψ : R →+* S} : specMap φ = specMap ψ ↔ φ = ψ :=
  ⟨fun h ↦ congr(($(Spec.map_injective h)).hom), congrArg _⟩

theorem exists_specMap (g : Spec (.of S) ⟶ Spec (.of R)) : ∃ φ, specMap φ = g :=
  ⟨(Spec.preimage g).hom, Spec.map_preimage g⟩

def centre [IsLocalRing T] (g : Spec (.of T) ⟶ X) : X := g (closedPoint T)

theorem exists_lift_of_centre_mem [IsLocalRing T] {U : Scheme} (i : U ⟶ X) [IsOpenImmersion i]
    {g : Spec (.of T) ⟶ X} (h : centre g ∈ Set.range i) : ∃ l, l ≫ i = g := by
  refine ⟨IsOpenImmersion.lift i g ?_, IsOpenImmersion.lift_fac _ _ _⟩
  rintro _ ⟨x, rfl⟩
  exact ((specializes_closedPoint (R := T) x).map g.continuous).mem_open
    i.isOpenEmbedding.isOpen_range h

theorem exists_specMap_of_centre_mem [IsLocalRing T] (i : Spec (.of R) ⟶ X) [IsOpenImmersion i]
    {g : Spec (.of T) ⟶ X} (h : centre g ∈ Set.range i) : ∃ φ, specMap φ ≫ i = g := by
  obtain ⟨l, hl⟩ := exists_lift_of_centre_mem i h
  obtain ⟨φ, rfl⟩ := exists_specMap l
  exact ⟨φ, hl⟩

end specMap

theorem of_forall_exists_isOpenImmersion (P : MorphismProperty Scheme.{0})
    [IsZariskiLocalAtSource P] {X Y : Scheme} {f : X ⟶ Y}
    (h : ∀ x : X, ∃ (U : Scheme) (i : U ⟶ X), IsOpenImmersion i ∧ x ∈ Set.range i ∧ P (i ≫ f)) :
    P f := by
  choose U i hi hx hP using h
  exact IsZariskiLocalAtSource.of_openCover
    (Scheme.Cover.mkOfCovers X U i (fun x ↦ ⟨x, hx x⟩) hi) hP

variable {k A B C : Type} [Field k] [CommRing A] [CommRing B] [CommRing C] [Algebra k A]
  [Algebra k B] [Algebra A C] [Algebra B C] {X : Scheme.{0}} {f : X ⟶ Spec (.of k)}
  {i : Spec (.of A) ⟶ X} {j : Spec (.of B) ⟶ X}

variable (C f i j) in
structure IsGlued : Prop where
  isOpenImmersion_left : IsOpenImmersion i
  isOpenImmersion_right : IsOpenImmersion j
  left_comp : i ≫ f = specMap (algebraMap k A)
  right_comp : j ≫ f = specMap (algebraMap k B)
  condition : specMap (algebraMap A C) ≫ i = specMap (algebraMap B C) ≫ j
  cover : ∀ x, x ∈ Set.range i ∨ x ∈ Set.range j
  inter : ∀ p q, i p = j q → ∃ r, specMap (algebraMap A C) r = p ∧ specMap (algebraMap B C) r = q

theorem exists_glue {U V W S : Scheme.{0}} (u : W ⟶ U) (v : W ⟶ V) [IsOpenImmersion u]
    [IsOpenImmersion v] (g : U ⟶ S) (h : V ⟶ S) (e : u ≫ g = v ≫ h) :
    ∃ (X : Scheme) (f : X ⟶ S) (i : U ⟶ X) (j : V ⟶ X), IsOpenImmersion i ∧ IsOpenImmersion j ∧
      i ≫ f = g ∧ j ≫ f = h ∧ u ≫ i = v ≫ j ∧ (∀ x, x ∈ Set.range i ∨ x ∈ Set.range j) ∧
      ∀ p q, i p = j q → ∃ r, u r = p ∧ v r = q := by
  have ho (n : WalkingSpan) : IsOpenImmersion (colimit.ι (span u v) n) := inferInstance
  refine ⟨pushout u v, pushout.desc g h e, pushout.inl u v, pushout.inr u v, ho .left, ho .right,
    pushout.inl_desc _ _ _, pushout.inr_desc _ _ _, pushout.condition, fun x ↦ ?_, fun p q H ↦ ?_⟩
  · obtain ⟨_ | _ | _, y, rfl⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective (span u v) x
    · exact .inl ⟨u y, congr($(colimit.w (span u v) WalkingSpan.Hom.fst) y)⟩
    · exact .inl ⟨y, rfl⟩
    · exact .inr ⟨y, rfl⟩
  · obtain ⟨n, α, β, r, hr⟩ :=
      (Scheme.IsLocallyDirected.ι_eq_ι_iff (span u v) (i := .left) (j := .right)).1 H
    rcases α with _ | _ <;> rcases β with _ | _
    exact ⟨r, hr⟩

theorem exists_isGlued (a : A) (b : B) [IsLocalization.Away a C] [IsLocalization.Away b C]
    (h : (algebraMap A C).comp (algebraMap k A) = (algebraMap B C).comp (algebraMap k B)) :
    ∃ (X : Scheme) (f : X ⟶ Spec (.of k)) (i : Spec (.of A) ⟶ X) (j : Spec (.of B) ⟶ X),
      IsGlued C f i j := by
  have := IsOpenImmersion.of_isLocalization (S := C) a
  have := IsOpenImmersion.of_isLocalization (S := C) b
  obtain ⟨X, f, i, j, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ :=
    exists_glue (specMap (algebraMap A C)) (specMap (algebraMap B C)) (specMap (algebraMap k A))
      (specMap (algebraMap k B)) (by rw [specMap_comp, specMap_comp, h])
  exact ⟨X, f, i, j, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩

theorem hasLift_of_isInteger (hi : i ≫ f = specMap (algebraMap k A)) {a : A}
    (ha : (Polynomial.aeval (R := k) a).toRingHom.IsIntegral) (S : ValuativeCommSq f)
    {φ : A →+* S.K} (hφ : specMap φ ≫ i = S.i₁) (h : IsLocalization.IsInteger S.R (φ a)) :
    S.commSq.HasLift := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨c, hc⟩ := exists_specMap S.i₂
  have inj := IsFractionRing.injective S.R S.K
  have w : φ.comp (algebraMap k A) = (algebraMap S.R S.K).comp c := by
    rw [← specMap_inj, ← specMap_comp, ← specMap_comp, ← hi, reassoc_of% hφ, hc, S.commSq.w]
  have e : (algebraMap S.R S.K).comp (Polynomial.eval₂RingHom c r) =
      φ.comp (Polynomial.aeval a).toRingHom := by
    ext x
    · simpa using congr($w x).symm
    · simpa using hr
  have (x : A) : ∃ y, algebraMap S.R S.K y = φ x := by
    obtain ⟨p, hp, hx⟩ := ha x
    refine IsIntegrallyClosed.isIntegral_iff.1 ⟨p.map (Polynomial.eval₂RingHom c r), hp.map _, ?_⟩
    rw [Polynomial.eval₂_map, e, ← Polynomial.hom_eval₂, hx, map_zero]
  choose g hg using this
  let ψ : A →+* S.R :=
    { toFun := g
      map_one' := inj (by simp [hg])
      map_mul' _ _ := inj (by simp [hg])
      map_zero' := inj (by simp [hg])
      map_add' _ _ := inj (by simp [hg]) }
  have hψ : (algebraMap S.R S.K).comp ψ = φ := RingHom.ext hg
  refine ⟨⟨specMap ψ ≫ i, by rw [specMap_comp_assoc, hψ, hφ], ?_⟩⟩
  rw [Category.assoc, hi, specMap_comp, ← hc, specMap_inj]
  exact RingHom.ext fun x ↦ inj ((hg _).trans congr($w x))

namespace IsGlued
variable (H : IsGlued C f i j) {a : A} {b : B}
include H

theorem symm : IsGlued C f j i :=
  ⟨H.2, H.1, H.right_comp, H.left_comp, H.condition.symm, fun x ↦ (H.cover x).symm,
    fun p q h ↦ (H.inter q p h.symm).imp fun _ ↦ And.symm⟩

theorem exists_specMap_comp {T : Type} [CommRing T] [IsLocalRing T] (g : Spec (.of T) ⟶ X) :
    (∃ φ, specMap φ ≫ i = g) ∨ ∃ ψ, specMap ψ ≫ j = g :=
  have := H.isOpenImmersion_left
  have := H.isOpenImmersion_right
  (H.cover _).imp (exists_specMap_of_centre_mem i) (exists_specMap_of_centre_mem j)

variable [IsLocalization.Away a C] (hab : algebraMap A C a * algebraMap B C b = 1)
include hab

theorem exists_of_isUnit {T : Type} [CommRing T] {φ : A →+* T} (h : IsUnit (φ a)) :
    ∃ ψ : B →+* T, φ a * ψ b = 1 ∧ specMap ψ ≫ j = specMap φ ≫ i := by
  refine ⟨(IsLocalization.Away.lift a h).comp (algebraMap B C), ?_, ?_⟩
  · simpa using congr(IsLocalization.Away.lift a h $hab)
  · rw [← specMap_comp_assoc, ← H.condition, specMap_comp_assoc, IsLocalization.Away.lift_comp]

theorem mul_eq_one {K : Type} [Field K] {φ : A →+* K} {ψ : B →+* K}
    (h : specMap φ ≫ i = specMap ψ ≫ j) : φ a * ψ b = 1 := by
  have := H.isOpenImmersion_right
  have := IsOpenImmersion.of_isLocalization (S := C) a
  obtain ⟨r, hr, -⟩ := H.inter (centre (specMap φ)) (centre (specMap ψ)) (congrArg centre h)
  obtain ⟨χ, hχ⟩ := exists_specMap_of_centre_mem (specMap (algebraMap A C)) ⟨r, hr⟩
  rw [← hχ, Category.assoc, H.condition, specMap_comp_assoc, cancel_mono, specMap_inj] at h
  rw [specMap_comp, specMap_inj] at hχ
  simpa [← h, ← hχ] using congr(χ $hab)

theorem hasLift (ha : (Polynomial.aeval (R := k) a).toRingHom.IsIntegral)
    (hb : (Polynomial.aeval (R := k) b).toRingHom.IsIntegral) (S : ValuativeCommSq f)
    {φ : A →+* S.K} (hφ : specMap φ ≫ i = S.i₁) : S.commSq.HasLift := by
  by_cases h : IsLocalization.IsInteger S.R (φ a)
  · exact hasLift_of_isInteger H.left_comp ha S hφ h
  have h0 : φ a ≠ 0 := fun e ↦ h (e ▸ IsLocalization.isInteger_zero)
  obtain ⟨ψ, e, hψ⟩ := H.exists_of_isUnit hab h0.isUnit
  refine hasLift_of_isInteger H.right_comp hb S (hψ.trans hφ) ?_
  rw [eq_inv_of_mul_eq_one_right e]
  exact (ValuationRing.isInteger_or_isInteger S.R (φ a)).resolve_left h

theorem uniqueness : ValuativeCriterion.Uniqueness f := by
  intro S
  have := H.isOpenImmersion_left
  have := H.isOpenImmersion_right
  have inj := IsFractionRing.injective S.R S.K
  have same {A : Type} [CommRing A] (i : Spec (.of A) ⟶ X) [IsOpenImmersion i] {φ ψ : A →+* S.R}
      (h : specMap (algebraMap S.R S.K) ≫ specMap φ ≫ i =
        specMap (algebraMap S.R S.K) ≫ specMap ψ ≫ i) : specMap φ ≫ i = specMap ψ ≫ i := by
    rw [specMap_comp_assoc, specMap_comp_assoc, cancel_mono, specMap_inj] at h
    rw [(RingHom.cancel_left inj).1 h]
  have other {φ : A →+* S.R} {ψ : B →+* S.R} (h : specMap (algebraMap S.R S.K) ≫ specMap φ ≫ i =
      specMap (algebraMap S.R S.K) ≫ specMap ψ ≫ j) : specMap φ ≫ i = specMap ψ ≫ j := by
    have e := h
    rw [specMap_comp_assoc, specMap_comp_assoc] at e
    have e : φ a * ψ b = 1 := inj (by simpa using H.mul_eq_one hab e)
    obtain ⟨χ, -, hχ⟩ := H.exists_of_isUnit hab (.of_mul_eq_one _ e)
    rw [← hχ] at h ⊢
    exact same j h
  refine ⟨fun ⟨g, hg, _⟩ ⟨g', hg', _⟩ ↦ CommSq.LiftStruct.ext ?_⟩
  have e := hg.trans hg'.symm
  obtain ⟨φ, rfl⟩ | ⟨φ, rfl⟩ := H.exists_specMap_comp g <;>
    obtain ⟨ψ, rfl⟩ | ⟨ψ, rfl⟩ := H.exists_specMap_comp g'
  exacts [same i e, other e, (other e.symm).symm, same j e]

theorem isProper [IsLocalization.Away b C] [LocallyOfFiniteType f]
    (ha : (Polynomial.aeval (R := k) a).toRingHom.IsIntegral)
    (hb : (Polynomial.aeval (R := k) b).toRingHom.IsIntegral) : IsProper f := by
  have : CompactSpace X := ⟨Set.eq_univ_of_forall (s := Set.range i ∪ Set.range j) H.cover ▸
    (isCompact_range i.continuous).union (isCompact_range j.continuous)⟩
  have := LocallyOfFiniteType.isLocallyNoetherian f
  have : AlgebraicGeometry.IsNoetherian X := {}
  refine .of_valuativeCriterion f (ValuativeCriterion.iff.2 ⟨fun S ↦ ?_, H.uniqueness hab⟩)
  obtain ⟨φ, hφ⟩ | ⟨φ, hφ⟩ := H.exists_specMap_comp S.i₁
  · exact H.hasLift hab ha hb S hφ
  · exact H.symm.hasLift ((mul_comm _ _).trans hab) hb ha S hφ

end IsGlued
end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Schemes.Model
