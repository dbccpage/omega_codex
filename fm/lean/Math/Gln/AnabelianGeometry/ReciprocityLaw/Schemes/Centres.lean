import Mathlib

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Schemes.Cusps
open CategoryTheory AlgebraicGeometry IsLocalRing

section algebra
variable {k A K : Type} [Field k] [CommRing A] [Field K]

theorem mem_of_isIntegral [Algebra A K] {v : ValuationSubring K} (hv : ∀ a, algebraMap A K a ∈ v)
    {x : K} (hx : IsIntegral A x) : x ∈ v := by
  have h : IsIntegral v x :=
    hx.map_of_comp_eq ((algebraMap A K).codRestrict v hv) (RingHom.id K) rfl
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 h
  exact y.2

theorem mem_of_mem_adjoin [Algebra k K] {v : ValuationSubring K} (hv : ∀ c, algebraMap k K c ∈ v)
    {s : Set K} (hs : ∀ x ∈ s, x ∈ v) {x : K} (hx : x ∈ Algebra.adjoin k s) : x ∈ v :=
  Algebra.adjoin_le (S := { v.toSubring with algebraMap_mem' := hv }) hs hx

theorem isAlgebraic_adjoin [IsDomain A] [Algebra k A] (h : Algebra.trdeg k A ≤ 1) {a : A}
    (ha : Transcendental k a) : Algebra.IsAlgebraic (Algebra.adjoin k {a}) A := by
  have hi : AlgebraicIndependent k fun _ : Unit => a := algebraicIndependent_unique_type_iff.2 ha
  have := (hi.isTranscendenceBasis_of_trdeg_le_of_finite (by simpa using h)).isAlgebraic
  rwa [Set.range_const] at this

theorem injective_of_transcendental [IsDomain A] [Algebra k A] [Algebra k K]
    (h : Algebra.trdeg k A ≤ 1) (g : A →ₐ[k] K) {a : A} (ha : Transcendental k (g a)) :
    Function.Injective g := by
  refine (injective_iff_map_eq_zero g).2 fun b hb => by_contra fun hb0 => ?_
  obtain ⟨r, hr, d, hd⟩ := ((isAlgebraic_adjoin h fun h => ha (h.algHom g)).isAlgebraic
    b).exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero hb0)
  obtain ⟨p, hp⟩ := Algebra.adjoin_mem_exists_aeval _ _ r.2
  obtain rfl : p = 0 := transcendental_iff.1 ha p <| by
    rw [Polynomial.aeval_algHom_apply, hp.trans hd, map_mul, hb, zero_mul]
  exact hr (Subtype.ext (by simpa using hp.symm))

theorem isLocalHom_of_ne_top [IsLocalRing A] [Algebra k K] (h : Algebra.trdeg k K ≤ 1)
    (c : k →+* A) (f : A →+* K) (hf : ∀ a, f (c a) = algebraMap k K a)
    {v : ValuationSubring (ResidueField A)} (hv : v ≠ ⊤) (hc : ∀ a, residue A (c a) ∈ v) :
    IsLocalHom f := by
  let _ := c.toAlgebra
  let f' : A →ₐ[k] K := ⟨f, hf⟩
  have hp := RingHom.ker_isPrime f'
  let g : A ⧸ RingHom.ker f' →ₐ[k] ResidueField A :=
    Ideal.Quotient.liftₐ _ (IsScalarTower.toAlgHom k A _) fun a ha =>
      (residue_eq_zero_iff a).2 (le_maximalIdeal hp.ne_top ha)
  obtain ⟨a, ha⟩ : ∃ a, a ∉ v := not_forall.1 fun h => hv (top_unique fun a _ => h a)
  obtain ⟨a, rfl⟩ := residue_surjective a
  have hg := injective_of_transcendental
    ((trdeg_le_of_injective _ (Ideal.kerLiftAlg_injective f')).trans h) g
    (a := Ideal.Quotient.mk _ a) fun h => ha (mem_of_isIntegral (A := k) hc h.isIntegral)
  refine ⟨fun b hb => by_contra fun hn => hb.ne_zero ?_⟩
  exact Ideal.Quotient.eq_zero_iff_mem.1
    ((injective_iff_map_eq_zero g).1 hg (Ideal.Quotient.mk _ b) ((residue_eq_zero_iff b).2 hn))

end algebra

variable {K L : Type} [Field K] [Field L] {X Y : Scheme.{0}}

def HasCentre (η : Spec (.of K) ⟶ X) (v : ValuationSubring K) : Prop :=
  ∃ g, Spec.map (CommRingCat.ofHom v.subtype) ≫ g = η

theorem HasCentre.comp {η : Spec (.of K) ⟶ X} {v : ValuationSubring K} (h : HasCentre η v)
    (f : X ⟶ Y) : HasCentre (η ≫ f) v := by
  obtain ⟨g, rfl⟩ := h
  exact ⟨g ≫ f, (Category.assoc _ _ _).symm⟩

theorem hasCentre_specMap {A : CommRingCat.{0}} (f : A ⟶ .of K) (v : ValuationSubring K) :
    HasCentre (Spec.map f) v ↔ ∀ a, f.hom a ∈ v := by
  refine ⟨fun ⟨g, hg⟩ a => ?_, fun h =>
    ⟨Spec.map (CommRingCat.ofHom (f.hom.codRestrict v h)), (Spec.map_comp _ _).symm⟩⟩
  obtain ⟨g, rfl⟩ := Spec.map_surjective g
  rw [← Spec.map_comp, Spec.map_inj] at hg
  subst hg
  exact (g.hom a).2

theorem exists_factor_stalk (η : Spec (.of K) ⟶ X) {x : X} (h : η (closedPoint K) ⤳ x) :
    ∃ f, Spec.map f ≫ X.fromSpecStalk x = η :=
  ⟨X.presheaf.stalkSpecializes h ≫ Scheme.stalkClosedPointTo η, by
    rw [Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
    exact Scheme.Spec_stalkClosedPointTo_fromSpecStalk η⟩

theorem hasCentre_top (η : Spec (.of K) ⟶ X) : HasCentre η ⊤ := by
  obtain ⟨f, hf⟩ := exists_factor_stalk η specializes_rfl
  rw [← hf]
  exact ((hasCentre_specMap f ⊤).2 fun _ => trivial).comp _

theorem hasCentre_specMap_comp (i : K →+* L) (η : Spec (.of K) ⟶ X) (V : ValuationSubring L) :
    HasCentre (Spec.map (CommRingCat.ofHom i) ≫ η) V ↔ HasCentre η (V.comap i) := by
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨x, g, rfl⟩ : ∃ x g', Spec.map g' ≫ X.fromSpecStalk x = g :=
      ⟨_, _, Scheme.Spec_stalkClosedPointTo_fromSpecStalk g⟩
    have hx : η (closedPoint K) ∈ Set.range (X.fromSpecStalk x) :=
      ⟨Spec.map g (Spec.map (CommRingCat.ofHom V.subtype) (closedPoint L)),
        congr($hg (closedPoint L)).trans (congrArg η (Subsingleton.elim _ _))⟩
    rw [Scheme.range_fromSpecStalk] at hx
    obtain ⟨f, rfl⟩ := exists_factor_stalk η hx
    rw [← Category.assoc, ← Category.assoc, cancel_mono, ← Spec.map_comp f] at hg
    exact ((hasCentre_specMap f _).2 ((hasCentre_specMap _ V).1 ⟨_, hg⟩)).comp _
  · rintro ⟨g, rfl⟩
    rw [← Spec.map_comp_assoc]
    exact ((hasCentre_specMap _ V).2 fun a => by exact a.2).comp g

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Schemes.Cusps
