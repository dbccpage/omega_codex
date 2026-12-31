import Gln.AnabelianGeometry.CoveringTowers.Defs
import Gln.AnabelianGeometry.CoveringTowers.Profinite.Derived

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Layer

open Function

variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (U : Subgroup E)

theorem isOpenQuotientMap_mk : IsOpenQuotientMap (mk U) := QuotientGroup.isOpenQuotientMap_mk

theorem mk_surjective : Surjective (mk U) := (isOpenQuotientMap_mk U).surjective

instance instT3Space : T3Space (Layer U) :=
  have := (commutator U).isClosed_topologicalClosure
  inferInstanceAs (T3Space (U ⧸ (commutator U).topologicalClosure))

instance instCompactSpaceOfSubtypeMemSubgroup [CompactSpace U] : CompactSpace (Layer U) := (mk_surjective U).compactSpace (mk U).continuous

instance instTotallyDisconnectedSpaceOfCompactSpaceOfSubtypeMemSubgroup [CompactSpace U] [TotallyDisconnectedSpace U] : TotallyDisconnectedSpace (Layer U) :=
  Profinite.totallyDisconnectedSpace_of_surjective (mk U) (mk_surjective U)

instance instIsProPOfSubtypeMemSubgroup (p : ℕ) [IsProP p U] : IsProP p (Layer U) := .of_surjective p (mk U) (mk_surjective U)

instance instIsTopologicallyFGOfSubtypeMemSubgroup [IsTopologicallyFG U] : IsTopologicallyFG (Layer U) := .of_surjective (mk U) (mk_surjective U)

variable {U} {U₀ U₁ : Subgroup E}

theorem mk_eq_one_iff {x : U} : mk U x = 1 ↔ (x : E) ∈ derived U 1 := by
  refine (QuotientGroup.eq_one_iff (N := (commutator U).topologicalClosure) x).trans ?_
  rw [derived, derived, ← U.map_subtype_commutator]
  exact closure_subtype

theorem mk_eq_mk_iff {x y : U} : mk U x = mk U y ↔ (x * (y : E)⁻¹ : E) ∈ derived U 1 := by
  rw [← mul_inv_eq_one, ← map_inv, ← map_mul, mk_eq_one_iff]
  rfl

theorem hom_ext {A : Type*} [Monoid A] [TopologicalSpace A] {f f' : Layer U →ₜ* A}
    (h : ∀ x, f (mk U x) = f' (mk U x)) : f = f' :=
  DFunLike.ext _ _ ((mk_surjective U).forall.2 h)

section Lift

variable {A : Type*} [CommMonoid A]

def liftCharacter (χ : U →* A) (hχ : IsClosed (χ.ker : Set U)) : Layer U →* A :=
  QuotientGroup.lift (commutator U).topologicalClosure χ <| Subgroup.topologicalClosure_minimal _
    (χ.ker_toHomUnits ▸ Abelianization.commutator_subset_ker χ.toHomUnits) hχ

@[simp]
theorem liftCharacter_mk (χ : U →* A) (hχ : IsClosed (χ.ker : Set U)) (x : U) :
    liftCharacter χ hχ (mk U x) = χ x := rfl

theorem isOpen_ker_comp_mk_iff {χ : Layer U →* A} :
    IsOpen ((χ.comp (mk U).toMonoidHom).ker : Set U) ↔ IsOpen (χ.ker : Set (Layer U)) :=
  (isOpenQuotientMap_mk U).isQuotientMap.isOpen_preimage (s := χ.ker)

theorem comp_mk_eq_one_iff {χ : Layer U →* A} : χ.comp (mk U).toMonoidHom = 1 ↔ χ = 1 :=
  MonoidHom.cancel_right (g₂ := 1) (f := (mk U).toMonoidHom) (mk_surjective U)

theorem exists_character (χ : U →* A) (hχ : IsOpen (χ.ker : Set U)) :
    ∃ χ' : Layer U →* A, IsOpen (χ'.ker : Set (Layer U)) ∧ χ'.comp (mk U).toMonoidHom = χ :=
  ⟨liftCharacter χ (χ.ker.isClosed_of_isOpen hχ), isOpen_ker_comp_mk_iff.1 hχ, rfl⟩

variable [TopologicalSpace A] [T1Space A]

def lift (f : U →ₜ* A) : Layer U →ₜ* A :=
  ⟨liftCharacter f.toMonoidHom (isClosed_singleton.preimage f.continuous),
    (isOpenQuotientMap_mk U).continuous_comp_iff.1 f.continuous⟩

@[simp]
theorem lift_mk (f : U →ₜ* A) (x : U) : lift f (mk U x) = f x := rfl

theorem lift_surjective {f : U →ₜ* A} (hf : Surjective f) : Surjective (lift f) :=
  Surjective.of_comp (g := mk U) hf

theorem lift_injective {f : U →ₜ* A} (hf : ∀ x, f x = 1 → (x : E) ∈ derived U 1) :
    Injective (lift f) :=
  (injective_iff_map_eq_one _).2 <| (mk_surjective U).forall.2 fun x hx => mk_eq_one_iff.2 (hf x hx)

theorem apply_eq_one (f : U →ₜ* A) {x : U} (hx : (x : E) ∈ derived U 1) : f x = 1 := by
  rw [← lift_mk, mk_eq_one_iff.2 hx, map_one]

end Lift

@[simp]
theorem inclusion_mk (h : U ≤ U₀) (x : U) : inclusion h (mk U x) = mk U₀ ⟨x, h x.2⟩ := rfl

@[simp]
theorem inclusion_self (h : U ≤ U) : inclusion h = .id _ := hom_ext fun _ => rfl

@[simp]
theorem conjugate_mk (e : E) (h : ∀ x ∈ U, e * x * e⁻¹ ∈ U₀) (x : U) :
    conjugate e h (mk U x) = mk U₀ ⟨e * x * e⁻¹, h x x.2⟩ := rfl

theorem conjugate_comp (e e' : E) (h : ∀ x ∈ U₀, e * x * e⁻¹ ∈ U₁) (h' : ∀ x ∈ U, e' * x * e'⁻¹ ∈ U₀) :
    (conjugate e h).comp (conjugate e' h') =
      conjugate (e * e') fun x hx => by simpa [mul_assoc] using h _ (h' x hx) :=
  hom_ext fun x => congrArg (mk U₁) <| Subtype.ext <|
    show e * (e' * x * e'⁻¹) * e⁻¹ = e * e' * x * (e * e')⁻¹ by group

def conjugateEquiv (e : E) (h : ∀ x, x ∈ U ↔ e * x * e⁻¹ ∈ U₀) : Layer U ≃ₜ* Layer U₀ where
  toFun := conjugate e fun x => (h x).1
  invFun := conjugate e⁻¹ fun x hx => (h _).2 (by simpa [mul_assoc] using hx)
  left_inv := (mk_surjective U).forall.2 fun x => by simp [mul_assoc]
  right_inv := (mk_surjective U₀).forall.2 fun x => by simp [mul_assoc]
  map_mul' := map_mul _
  continuous_toFun := map_continuous _
  continuous_invFun := map_continuous _

@[simp]
theorem conjugateEquiv_apply (e : E) (h : ∀ x, x ∈ U ↔ e * x * e⁻¹ ∈ U₀) (x : Layer U) :
    conjugateEquiv e h x = conjugate e (fun x => (h x).1) x := rfl

@[simp]
theorem act_mk (e : Subgroup.normalizer (U : Set E)) (x : U) :
    act U e (mk U x) = mk U ⟨e * x * (e : E)⁻¹, (e.2 x).1 x.2⟩ := rfl

theorem act_of_mem {e : Subgroup.normalizer (U : Set E)} (he : (e : E) ∈ U) : act U e = .id _ :=
  hom_ext fun x => show mk U (⟨e, he⟩ * x * ⟨e, he⟩⁻¹) = mk U x by
    rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm]

@[simp]
theorem act_one : act U 1 = .id _ := act_of_mem U.one_mem

theorem act_mul (e e' : Subgroup.normalizer (U : Set E)) :
    act U (e * e') = (act U e).comp (act U e') := (conjugate_comp ..).symm

theorem act_act (e e' : Subgroup.normalizer (U : Set E)) (x : Layer U) :
    act U e (act U e' x) = act U (e * e') x := congr($(act_mul e e') x).symm

theorem act_bijective (e : Subgroup.normalizer (U : Set E)) : Bijective (act U e) :=
  (conjugateEquiv (U := U) (U₀ := U) e.1 e.2).bijective

theorem act_eq_id_iff {e : Subgroup.normalizer (U : Set E)} :
    act U e = .id _ ↔ ∀ x ∈ U, e * x * (e : E)⁻¹ * x⁻¹ ∈ derived U 1 := by
  rw [DFunLike.ext_iff, (mk_surjective U).forall, Subtype.forall]
  exact forall₂_congr fun x hx => mk_eq_mk_iff (x := ⟨_, (e.2 x).1 hx⟩) (y := ⟨x, hx⟩)

theorem inclusion_comp_act (h : U ≤ U₀) {e : E} (he : e ∈ Subgroup.normalizer (U : Set E))
    (he₀ : e ∈ Subgroup.normalizer (U₀ : Set E)) :
    (inclusion h).comp (act U ⟨e, he⟩) = (act U₀ ⟨e, he₀⟩).comp (inclusion h) := hom_ext fun _ => rfl

theorem inclusion_act (h : U ≤ U₀) {e : E} (he : e ∈ Subgroup.normalizer (U : Set E))
    (he₀ : e ∈ Subgroup.normalizer (U₀ : Set E)) (x : Layer U) :
    inclusion h (act U ⟨e, he⟩ x) = act U₀ ⟨e, he₀⟩ (inclusion h x) :=
  congr($(inclusion_comp_act h he he₀) x)

variable (U) in
theorem continuous_act :
    Continuous fun z : Subgroup.normalizer (U : Set E) × Layer U => act U z.1 z.2 := by
  rw [← (IsOpenQuotientMap.id.prodMap (isOpenQuotientMap_mk U)).continuous_comp_iff]
  exact (mk U).continuous.comp <| Continuous.subtype_mk
    (by fun_prop : Continuous fun z : Subgroup.normalizer (U : Set E) × U =>
      (z.1 : E) * z.2 * (z.1 : E)⁻¹) _

theorem continuous_act_apply (x : Layer U) : Continuous fun e => act U e x :=
  (continuous_act U).comp (.prodMk_left x)

end MainClauses.AnabelianReciprocity.Tower.Layer
