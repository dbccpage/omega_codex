import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Universal
import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Descent

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP
open Filter Topology Forms.Rigidity Descent
open scoped Pointwise

attribute [local instance] Levels.compactSpace_openSubgroup

variable {p : ℕ} {k k' P P' : Type} [Field k] [Field k'] [Group P] [TopologicalSpace P] [Group P']
  [TopologicalSpace P']

namespace Descent.Curves
variable {F : Type} [Field F] [Algebra k F]

open MvPolynomial in
variable (k) in
theorem eventually_exists_semilinear [Algebra.EssFiniteType k F] (s : Finset F) :
    ∀ᶠ σ in globalGalois k, ∃ e : F ≃+* F,
      (∀ c, e (algebraMap k F c) = algebraMap k F (σ c)) ∧ ∀ y ∈ s, e y = y := by
  classical
  obtain ⟨s₀, hs₀⟩ := IntermediateField.fg_top k F
  obtain ⟨S, h₀, hs⟩ := exists_ge_ge s₀ s
  let π : MvPolynomial S k →+* F := eval₂Hom (algebraMap k F) Subtype.val
  obtain ⟨G, hG⟩ := (RingHom.ker π).fg_of_isNoetherianRing
  refine Levels.eventually_globalGalois.2 ⟨G.biUnion coeffs, fun σ hσ => ?_⟩
  have hρ : Set.EqOn (mapEquiv S σ) id G := fun f hf => MvPolynomial.ext _ _ fun n => by
    rw [mapEquiv_apply, coeff_map]
    by_cases h : f.coeff n = 0
    · simp [h]
    · exact hσ _ (Finset.mem_biUnion.2 ⟨f, hf, coeff_mem_coeffs n h⟩)
  obtain ⟨e, he⟩ := exists_ringEquiv_of_map_ker π
    (fun y => (IntermediateField.mem_adjoin_iff k y).1 <|
      IntermediateField.adjoin.mono k (s₀ : Set F) S h₀ (hs₀.ge IntermediateField.mem_top))
    (mapEquiv S σ) (by rw [← hG, Ideal.map_span, hρ.image_eq_self])
  exact ⟨e, fun c => by simpa [π] using he (C c), fun y hy => by simpa [π] using he (X ⟨y, hs hy⟩)⟩

theorem exists_unique_pole [IsAlgClosed k] [CharZero k] [IsFunctionField k F] (v : Place k F) :
    ∃ f ∉ v.ring, ∀ w : Place k F, f ∉ w.ring → w = v := by
  obtain ⟨f, hf, e⟩ := exists_mem_sections_valuation_eq (D := .single v (2 * genus k F + 1))
    (by rw [Finsupp.degree_single]; omega) v
  refine ⟨f, ?_, fun w => not_imp_comm.1 fun h => w.valuation_le_one_iff.1 (by simpa [h] using hf w)⟩
  rw [← v.valuation_le_one_iff, e, ← WithZero.exp_zero, WithZero.exp_le_exp, Finsupp.single_eq_same]
  omega

structure IsLift (w : Place k F) (s : Set F) (σ : k ≃+* k) (ε : F ≃+* F) : Prop where
  map_algebraMap : ∀ c, ε (algebraMap k F c) = algebraMap k F (σ c)
  mem_iff : ∀ y, ε y ∈ w.ring ↔ y ∈ w.ring
  apply_eq : ∀ y ∈ s, ε y = y

namespace IsLift
variable {w : Place k F} {s t : Set F} {σ τ : k ≃+* k} {ε ε' : F ≃+* F}

theorem mono (h : IsLift w t σ ε) (le : s ⊆ t) : IsLift w s σ ε := ⟨h.1, h.2, fun y hy => h.3 y (le hy)⟩

theorem mul (h : IsLift w s σ ε) (h' : IsLift w s τ ε') : IsLift w s (σ * τ) (ε * ε') :=
  ⟨by simp [h.1, h'.1], by simp [h.2, h'.2], fun y hy => by simp [h.3 y hy, h'.3 y hy]⟩

theorem symm (h : IsLift w s σ ε) : IsLift w s σ.symm ε.symm :=
  ⟨by simp [ε.symm_apply_eq, h.1], ε.surjective.forall.2 (by simp [h.2]),
    fun y hy => ε.symm_apply_eq.2 (h.3 y hy).symm⟩

open IntermediateField in
theorem mem_adjoin (h : IsLift w s σ ε) {y : F} (hy : y ∈ adjoin k s) : ε y ∈ adjoin k s := by
  refine Subfield.closure_le (t := (adjoin k s).toSubfield.comap ε.toRingHom) |>.2 ?_ hy
  rintro y (⟨c, rfl⟩ | hy) <;> change ε _ ∈ adjoin k s
  · simp [h.1]
  · exact (h.3 y hy).symm ▸ subset_adjoin k s hy

theorem unique [IsTopologicalGroup P] [CompactSpace P] {X : UniversalCover p k P} {w : Place k X.E}
    {s : Set X.E} (hs : IntermediateField.adjoin k s = X.F) {ε ε' : X.E ≃+* X.E} (h : IsLift w s σ ε)
    (h' : IsLift w s σ ε') : ε = ε' := by
  obtain ⟨γ, hγ⟩ := X.exists_smul_eq (ε.trans ε'.symm) fun y hy => ε'.symm_apply_eq.2 <| by
    refine RingHom.eqOn_field_closure (f := ε.toRingHom) (g := ε'.toRingHom) ?_ (hs.ge hy)
    rintro y (⟨c, rfl⟩ | hy)
    exacts [(h.1 c).trans (h'.1 c).symm, (h.3 y hy).trans (h'.3 y hy).symm]
  obtain rfl := X.unramified w.ring w.ne_top w.algebraMap_mem γ <| by
    simp [smul_valuationSubring_eq_iff, hγ, h'.symm.2, h.2]
  exact RingEquiv.ext fun y => ε'.symm_apply_eq.1 ((hγ y).symm.trans (one_smul P y))

end IsLift

def conj (σ₀ : k ≃+* k') : (k' ≃+* k') →* k ≃+* k :=
  .mk' (fun σ => σ₀.trans (σ.trans σ₀.symm)) fun _ _ => by ext; simp

@[simp] theorem conj_apply (σ₀ : k ≃+* k') (σ : k' ≃+* k') (c : k) : conj σ₀ σ c = σ₀.symm (σ (σ₀ c)) := rfl

theorem tendsto_conj (σ₀ : k ≃+* k') : Tendsto (conj σ₀) (globalGalois k') (globalGalois k) :=
  tendsto_iInf.2 fun c => tendsto_iInf' (σ₀ c) <| tendsto_principal_principal.2 fun _ => σ₀.symm_apply_eq.2

theorem mem_fixingSubgroup_map (σ₀ : k ≃+* k') (s : Finset k) {σ : k' ≃+* k'} :
    σ ∈ fixingSubgroup (k' ≃+* k') (s.map σ₀.toEquiv.toEmbedding : Set k') ↔
      conj σ₀ σ ∈ fixingSubgroup (k ≃+* k) (s : Set k) := by
  simp [mem_fixingSubgroup_iff, σ₀.symm_apply_eq]

end Descent.Curves

open Curves

namespace UniversalCover
variable [Fact p.Prime] [IsAlgClosed k] [CharZero k] [IsTopologicalGroup P] [CompactSpace P]
  (X : UniversalCover p k P) (hP : IsProPGroup p P) (w : Place k X.E)
include hP

theorem eventually_exists_isLift_of_subset (s : Finset X.E) (hs : ∀ y ∈ s, y ∈ X.F) :
    ∀ᶠ σ in globalGalois k, ∃ ε, IsLift w s σ ε := by
  classical
  have := ((isFunctionField_iff k X.F).1 inferInstance).1
  obtain ⟨f, pole, unique⟩ := exists_unique_pole (w.under X.F)
  filter_upwards [eventually_exists_semilinear k (insert f (s.subtype (· ∈ X.F)))] with σ ⟨e, hc, he⟩
  rw [Finset.forall_mem_insert] at he
  obtain ⟨ε, -, hε, hc, -⟩ := X.exists_lift X hP hP e σ hc
  replace pole : ε f ∉ w.ring := by rwa [hε, he.1]
  let w' : Place k X.E := ⟨w.ring.comap ε.toRingHom, fun h => pole (h.ge (ValuationSubring.mem_top f.1)),
    fun c => by simp [hc, w.algebraMap_mem]⟩
  obtain ⟨γ, -, hγ⟩ := X.exists_smul_place_eq ⊤ (w := w) (w' := w') fun y hy =>
    SetLike.ext_iff.1 (congrArg Place.ring (unique (w'.under X.F) pole).symm) ⟨y, hy⟩
  refine ⟨(MulSemiringAction.toRingEquiv P X.E γ).trans ε, by simp [hc],
    fun y => (smul_valuationSubring_eq_iff.1 hγ y).symm, fun y hy => ?_⟩
  change ε (γ • y) = y
  rw [X.mem_level_top.1 (hs y hy), hε ⟨y, hs y hy⟩, he.2 _ (Finset.mem_subtype.2 hy)]

variable [TotallyDisconnectedSpace P]

theorem eventually_exists_isLift (s : Finset X.E) : ∀ᶠ σ in globalGalois k, ∃ ε, IsLift w s σ ε :=
  have ⟨N, hN⟩ := X.exists_subset_level s
  (X.restrict N.toOpenSubgroup).eventually_exists_isLift_of_subset (Levels.isProPGroup_subgroup hP _) w s
    fun y hy γ => hN y hy γ.1

theorem exists_curve : ∃ Y : Curve p k P, Y.toUniversalCover = X ∧ HEq Y.point w.ring := by
  classical
  obtain ⟨s, hs⟩ := X.fg_level_top
  obtain ⟨t, ht⟩ := Levels.eventually_globalGalois.1 (X.eventually_exists_isLift hP w s)
  have (σ : k ≃+* k) : ∃ (ε : X.E ≃+* X.E) (α : P ≃ₜ* P), (∀ γ y, ε (γ • y) = α γ • ε y) ∧
      (∀ y, ε y ∈ w.ring ↔ y ∈ w.ring) ∧ (σ ∈ fixingSubgroup (k ≃+* k) (t : Set k) → IsLift w s σ ε) := by
    by_cases hσ : σ ∈ fixingSubgroup (k ≃+* k) (t : Set k)
    · obtain ⟨ε, h⟩ := ht σ fun c hc => hσ ⟨c, hc⟩
      obtain ⟨α, hα⟩ := X.exists_equivariant X ε fun y => by
        rw [F, ← hs]
        exact ⟨fun hy => by simpa using h.symm.mem_adjoin hy, h.mem_adjoin⟩
      exact ⟨ε, α, hα, h.2, fun _ => h⟩
    · exact ⟨1, .refl P, fun _ _ => rfl, fun _ => .rfl, hσ.elim⟩
  choose ε α hα point h using this
  refine ⟨⟨X, t, w.ring, w.ne_top, w.algebraMap_mem, ε, fun σ => (α σ).toMulEquiv, fun σ => (α σ).continuous,
    hα, point, fun σ hσ => (h σ hσ).1,
    fun σ hσ τ hτ => (h _ (mul_mem hσ hτ)).unique hs ((h σ hσ).mul (h τ hτ)), fun y => ?_⟩, rfl, .rfl⟩
  filter_upwards [X.eventually_exists_isLift hP w (insert y s),
    Levels.eventually_globalGalois.2 ⟨t, fun σ hσ => h σ fun c => hσ c c.2⟩] with σ ⟨ε', h'⟩ hσ
  rw [hσ.unique hs (h'.mono (by simp)), h'.3 y (by simp)]

end UniversalCover

variable (p) in
theorem Descent.spreadsOut [Fact p.Prime] : SpreadsOut p := fun _ _ _ _ _ _ _ _ _ _ X hP =>
  (X.exists_curve hP X.nonempty_place.some).imp fun _ => And.left

def UniversalCover.transport (X : UniversalCover p k P) (σ₀ : k ≃+* k') (a : P ≃ₜ* P') :
    UniversalCover p k' P' :=
  letI : Algebra k' X.E := .compHom X.E σ₀.symm.toRingHom
  letI : MulSemiringAction P' X.E := .compHom X.E a.symm.toMonoidHom
  haveI : SMulCommClass P' k' X.E := ⟨fun γ c => smul_comm (a.symm γ) (σ₀.symm c)⟩
  { E := X.E
    isOpen y := (X.isOpen y).preimage a.symm.continuous
    trdeg := by
      let _ := σ₀.symm.toRingHom.toAlgebra
      have : IsScalarTower k' k X.E := .of_algebraMap_eq' rfl
      have := Algebra.isIntegral_of_surjective (R := k') (B := k) σ₀.symm.surjective
      rw [← trdeg_add_eq k' k, trdeg_eq_zero, zero_add, X.trdeg]
    fg := X.fg.imp fun s hs => SetLike.ext fun y => by
      change y ∈ Subfield.closure (Set.range (algebraMap k X.E ∘ σ₀.symm) ∪ s) ↔ _
      rw [σ₀.symm.surjective.range_comp]
      exact (SetLike.ext_iff.1 hs y).trans a.symm.surjective.forall
    unramified V hV hc γ h := (map_eq_one_iff _ a.symm.injective).1 <|
      X.unramified V hV (σ₀.symm.surjective.forall.2 hc) (a.symm γ) h
    exists_root f h := X.exists_root f fun V hV hc => h V hV fun _ => hc _ }

namespace UniversalCover
variable (X : UniversalCover p k P) (σ₀ : k ≃+* k') (a : P ≃ₜ* P')

def transportEquiv : X.E ≃+* (X.transport σ₀ a).E := .refl X.E

@[simp] theorem transportEquiv_algebraMap (c : k) :
    X.transportEquiv σ₀ a (algebraMap k _ c) = algebraMap k' _ (σ₀ c) :=
  congrArg (algebraMap k X.E) (σ₀.symm_apply_apply c).symm

@[simp] theorem transportEquiv_smul (γ : P) (y : X.E) :
    X.transportEquiv σ₀ a (γ • y) = a γ • X.transportEquiv σ₀ a y :=
  congrArg (fun δ : P => δ • y) (a.symm_apply_apply γ).symm

end UniversalCover

namespace Curve
variable (X : Curve p k P)

def transport (σ₀ : k ≃+* k') (a : P ≃ₜ* P') : Curve p k' P' where
  toUniversalCover := X.toUniversalCover.transport σ₀ a
  constants := X.constants.map σ₀.toEquiv.toEmbedding
  point := X.point
  point_ne_top := X.point_ne_top
  algebraMap_mem_point c := X.algebraMap_mem_point (σ₀.symm c)
  lift σ := X.lift (conj σ₀ σ)
  aut σ := a.symm.toMulEquiv.trans ((X.aut (conj σ₀ σ)).trans a.toMulEquiv)
  continuous_aut _ := a.continuous.comp ((X.continuous_aut _).comp a.symm.continuous)
  lift_smul := fun σ γ (y : X.E) => (X.lift_smul (conj σ₀ σ) (a.symm γ) y).trans
    (X.transportEquiv_smul σ₀ a _ _)
  lift_mem_point _ := X.lift_mem_point _
  lift_algebraMap σ hσ c := (X.lift_algebraMap _ ((mem_fixingSubgroup_map σ₀ _).1 hσ) (σ₀.symm c)).trans <|
    congrArg (fun c => algebraMap k X.E (σ₀.symm (σ c))) (σ₀.apply_symm_apply c)
  lift_mul σ hσ τ hτ := (congrArg X.lift (map_mul (conj σ₀) σ τ)).trans <|
    X.lift_mul _ ((mem_fixingSubgroup_map σ₀ _).1 hσ) _ ((mem_fixingSubgroup_map σ₀ _).1 hτ)
  eventually_lift_eq y := (tendsto_conj σ₀).eventually (X.eventually_lift_eq y)

@[simp] theorem transport_aut (σ₀ : k ≃+* k') (a : P ≃ₜ* P') (σ : k' ≃+* k') (γ : P') :
    (X.transport σ₀ a).aut σ γ = a (X.aut (conj σ₀ σ) (a.symm γ)) := rfl

variable [CompactSpace P] [T2Space P] (σ₀ : k ≃+* k) (a : MulAut P) (ha : Continuous a)

def twist : Curve p k P :=
  X.transport σ₀ ⟨a, ha, Continuous.continuous_symm_of_equiv_compact_to_t2 (f := a.toEquiv) ha⟩

@[simp] theorem twist_aut (σ : k ≃+* k) : (X.twist σ₀ a ha).aut σ = a * X.aut (σ₀⁻¹ * σ * σ₀) * a⁻¹ := rfl

theorem mem_twist_galois {σ : k ≃+* k} : σ ∈ (X.twist σ₀ a ha).galois ↔ σ₀⁻¹ * σ * σ₀ ∈ X.galois :=
  mem_fixingSubgroup_map σ₀ _

def twistEquiv : X.E ≃+* (X.twist σ₀ a ha).E := X.transportEquiv _ _

@[simp] theorem twistEquiv_algebraMap (c : k) :
    X.twistEquiv σ₀ a ha (algebraMap k _ c) = algebraMap k _ (σ₀ c) := X.transportEquiv_algebraMap _ _ c

@[simp] theorem twistEquiv_smul (γ : P) (y : X.E) :
    X.twistEquiv σ₀ a ha (γ • y) = a γ • X.twistEquiv σ₀ a ha y := X.transportEquiv_smul _ _ γ y

end Curve
end MainClauses.AnabelianReciprocity.ProP
