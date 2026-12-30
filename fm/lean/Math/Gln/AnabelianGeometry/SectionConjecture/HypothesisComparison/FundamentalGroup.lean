import Gln.AnabelianGeometry.SectionConjecture.HypothesisComparison.Extensions
import Gln.AnabelianGeometry.SectionConjecture.UnramifiedOutsideS.InertiaAndRamification

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.FunctionField₂
open MainClauses.AnabelianReciprocity MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw

variable {k F : Type} [Field k] [Field F] [Algebra k F] {S : Set (ValuationSubring F)}

theorem mem_nonunits_comap {E E' : Type} [Field E] [Field E'] (f : E →+* E') (w : ValuationSubring E') (x : E) :
    x ∈ (w.comap f).nonunits ↔ f x ∈ w.nonunits := by
  simp [ValuationSubring.mem_nonunits_iff_or]

theorem isAlgebraic_coe_unr (x : unr k F S) : IsAlgebraic k x.1 ↔ IsAlgebraic k x :=
  isAlgebraic_algHom_iff ((unr k F S).val.restrictScalars k) Subtype.val_injective

theorem pr_eq_one_iff_mem_geometric (ι : AlgebraicClosure k →ₐ[k] unr k F S) (γ : FundamentalGroupOutside k F S) : pr F ι γ = 1 ↔ γ ∈ geo k F (unr k F S) := by
  rw [constantProjection_eq_iff, mem_geo]
  refine ⟨fun h x hx => ?_, fun h a => h _ ((Algebra.IsAlgebraic.isAlgebraic a).algHom ι)⟩
  obtain ⟨a, ha⟩ := (constEquiv ι).surjective ⟨x.1, mem_algebraicClosure_iff.2 ((isAlgebraic_coe_unr x).2 hx)⟩
  obtain rfl : ι a = x := Subtype.ext ((coe_constEquiv ι a).symm.trans (congrArg Subtype.val ha))
  exact h a

theorem inertial_of_mem_stab (hF : IsCurve k F) {c : ValuationSubring (unr k F S)} (hc : IsPlace k c) {σ : FundamentalGroupOutside k F S}
    (h : σ ∈ stab F c ⊓ geo k F (unr k F S)) : Inertial c σ := by
  obtain ⟨ι⟩ := nonempty_ι (k := k) S
  refine ⟨h.1, fun x hx => ?_⟩
  have h1 := (red_eq_iff hF ι hc ⟨x, hx⟩ _).1 rfl
  have h2 := (red_eq_iff hF ι hc _ _).1 (red_carries hF ι hc hc (g := σ) h.1 ⟨x, hx⟩)
  rw [(pr_eq_one_iff_mem_geometric ι σ).2 h.2] at h2
  have := sub_mem h2 h1
  rwa [AlgEquiv.one_apply, sub_sub_sub_cancel_right] at this

variable (C : FieldCurve k) (e : C.Ω ≃ₐ[k] AlgebraicClosure F)

def across (V : ValuationSubring C.Ω) : ValuationSubring (AlgebraicClosure F) := V.comap e.symm.toRingHom

theorem across_surjective (w : ValuationSubring (AlgebraicClosure F)) : ∃ V, across C e V = w :=
  ⟨w.comap e.toRingHom, by ext x; simp [across]⟩

theorem isPlace_across (V : ValuationSubring C.Ω) : IsPlace k (across C e V) ↔ V ∈ C.places := by
  have h (x) : e x ∈ across C e V ↔ x ∈ V := by simp [across]
  refine ⟨fun H => ⟨fun h' => H.ne (by subst h'; rfl), fun x hx => (h x).1 (H.mem_of_isAlgebraic (hx.algHom e.toAlgHom))⟩,
    fun H => ⟨fun h' => H.1 (top_le_iff.1 fun x _ => (h x).1 (h' ▸ ValuationSubring.mem_top _)), fun a => ?_⟩⟩
  rw [← e.commutes, h]
  exact H.2 _ (isAlgebraic_algebraMap a)

variable (he : ∀ x, x ∈ C.F ↔ e x ∈ (algebraMap F (AlgebraicClosure F)).range)

def galAcross : (C.Ω ≃ₐ[C.F] C.Ω) →* (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :=
  conjHom e.toRingEquiv (.id _) fun g b => g.commutes ⟨_, (he _).2 ⟨b, (e.apply_symm_apply _).symm⟩⟩

theorem galAcross_apply (s : C.Ω ≃ₐ[C.F] C.Ω) (x : C.Ω) : galAcross C e he s (e x) = e (s x) :=
  congrArg (fun y => e (s y)) (e.symm_apply_apply x)

theorem galAcross_surjective : Function.Surjective (galAcross C e he) := fun σ =>
  ⟨conj e.symm.toRingEquiv σ fun b => by
    obtain ⟨y, hy⟩ := (he _).1 b.2
    exact show σ (e b.1) = e b.1 from hy ▸ σ.commutes y, AlgEquiv.ext fun x =>
    (e.apply_symm_apply _).trans (congrArg σ (e.apply_symm_apply x))⟩

theorem inertial_across (V : ValuationSubring C.Ω) (s : C.Ω ≃ₐ[C.F] C.Ω) :
    Inertial (across C e V) (galAcross C e he s) ↔ s ∈ C.inertia V := by
  have h (x) : galAcross C e he s (e x) - e x ∈ (across C e V).nonunits ↔ V.valuation (s x - x) < 1 := by
    rw [galAcross_apply, across, mem_nonunits_comap, ValuationSubring.mem_nonunits_iff]; simp
  refine ⟨fun H x hx => (h x).1 (H.2 _ (by simpa [across] using hx)), fun H => inertial_of_sub_mem fun y hy => ?_⟩
  obtain ⟨x, rfl⟩ := e.surjective y
  exact (h x).2 (H x (by simpa [across] using hy))

variable (S) in
def toPi : (C.Ω ≃ₐ[C.F] C.Ω) →* FundamentalGroupOutside k F S := (AlgEquiv.restrictNormalHom (unr k F S)).comp (galAcross C e he)

theorem coe_toPi (s : C.Ω ≃ₐ[C.F] C.Ω) (x : unr k F S) : (toPi S C e he s x).1 = galAcross C e he s x.1 :=
  AlgEquiv.restrictNormal_commutes _ _ x

theorem continuous_toPi : Continuous (toPi S C e he) :=
  (InfiniteGalois.restrictNormalHom_continuous (unr k F S)).comp
    (continuous_conjHom (B := F) e.toRingEquiv (φ := .id _) _ continuous_id)

theorem toPi_surjective : Function.Surjective (toPi S C e he) :=
  (AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure F)).comp (galAcross_surjective C e he)

theorem toPi_fix (s : C.Ω ≃ₐ[C.F] C.Ω) (x : C.Ω) (hx : e x ∈ unr k F S) : toPi S C e he s ⟨_, hx⟩ = ⟨_, hx⟩ ↔ s x = x := by
  rw [Subtype.ext_iff, coe_toPi, galAcross_apply, e.injective.eq_iff]

theorem toPi_mem_geo (s : C.Ω ≃ₐ[C.F] C.Ω) : toPi S C e he s ∈ geo k F (unr k F S) ↔ s ∈ C.geometric := by
  rw [mem_geo]
  refine Iff.trans ⟨fun h x hx => ?_, fun h ⟨y, hy⟩ hx => ?_⟩ (mem_geo (k := k)).symm
  · have := hx.algHom e.toAlgHom
    exact (toPi_fix C e he s x (mem_unr_of_isAlgebraic S this)).1 (h _ ((isAlgebraic_coe_unr _).1 this))
  · obtain ⟨x, rfl⟩ := e.surjective y
    exact (toPi_fix C e he s x hy).2 (h x ((isAlgebraic_algHom_iff e.toAlgHom e.injective).1 ((isAlgebraic_coe_unr _).2 hx)))

variable [CharZero k] (hS : ∀ V ∈ C.places, V.comap (algebraMap C.F C.Ω) ∈ C.cusps ↔ (across C e V).comap (algebraMap F _) ∈ S)
include hS

instance instIsGaloisSubtypeΩMemIntermediateFieldF : IsGalois C.F C.Ω :=
  have : IsAlgClosure C.F C.Ω := ⟨inferInstance, inferInstance⟩
  {}

theorem ker_toPi : (toPi S C e he).ker = C.kernel := by
  have : T1Space (FundamentalGroupOutside k F S) := @T2Space.t1Space _ _ krullTopology_t2
  refine le_antisymm ?_ (Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 ?_)
    (isClosed_singleton.preimage (continuous_toPi C e he)))
  · refine le_of_le_of_eq (fun s hs => (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_)
      (InfiniteGalois.fixingSubgroup_fixedField ⟨C.kernel, Subgroup.isClosed_topologicalClosure _⟩)
    have : e x ∈ unr k F S := (mem_unr_iff k F S _).2 fun w σ hw hw' hσ => by
      obtain ⟨V, rfl⟩ := across_surjective C e w
      obtain ⟨t, rfl⟩ := galAcross_surjective C e he σ
      have hV := (isPlace_across C e V).1 hw
      rw [galAcross_apply, (IntermediateField.mem_fixedField_iff _ _).1 hx t (Subgroup.le_topologicalClosure _
        (Subgroup.subset_closure ⟨V, hV, fun h => hw' ((hS V hV).1 h), (inertial_across C e he V t).1 hσ⟩))]
    exact (toPi_fix C e he s x this).1 (by rw [MonoidHom.mem_ker.1 hs]; rfl)
  · rintro s ⟨V, hV, h, hs⟩
    exact AlgEquiv.ext fun x => Subtype.ext ((coe_toPi C e he s x).trans ((mem_unr_iff k F S _).1 x.2 _ _
      ((isPlace_across C e V).2 hV) (fun h' => h ((hS V hV).2 h')) ((inertial_across C e he V s).2 hs)))

omit hS in
theorem image_inertia (hF : IsCurve k F) {V : ValuationSubring C.Ω} (hV : V ∈ C.places) :
    ((stab F ((across C e V).comap (algebraMap (unr k F S) _)) ⊓ geo k F (unr k F S) : Subgroup (FundamentalGroupOutside k F S)) : Set (FundamentalGroupOutside k F S)) =
      toPi S C e he '' C.inertia V := by
  have hW := (isPlace_across C e V).2 hV
  have : CharZero F := Algebra.charZero_of_charZero k F
  have : IsScalarTower k (unr k F S) (AlgebraicClosure F) := .of_algebraMap_eq fun _ => rfl
  refine Set.Subset.antisymm (fun σ hσ => ?_) ?_
  · obtain ⟨τ, hτ, h⟩ := exists_inertial_lift _ _ σ (inertial_of_mem_stab hF ((isPlace_comap_iff _).2 hW) hσ)
    obtain ⟨s, rfl⟩ := galAcross_surjective C e he τ
    exact ⟨s, (inertial_across C e he V s).1 hτ, AlgEquiv.ext fun x => Subtype.ext ((coe_toPi C e he s x).trans (h x))⟩
  · rintro _ ⟨s, hs, rfl⟩
    have h := (inertial_across C e he V s).2 hs
    refine ⟨fun x => ?_, mem_geo.2 fun x hx => Subtype.ext ((coe_toPi C e he s x).trans ((mem_unr_iff k F ∅ _).1
      (mem_unr_of_isAlgebraic ∅ ((isAlgebraic_coe_unr x).2 hx)) _ _ hW (Set.notMem_empty _) h))⟩
    change (toPi S C e he s x).1 ∈ across C e V ↔ x.1 ∈ across C e V
    rw [coe_toPi, h.1]

theorem map_cuspInertiaGroups (hF : IsCurve k F) (hp : ∀ v ∈ S, IsPlace k v) {E : Type} [Group E] (α : FundamentalGroupOutside k F S →* E) :
    Subgroup.map α '' cuspInertiaGroups k F S (unr k F S) = {I : Subgroup E | ∃ V ∈ C.places, V.comap (algebraMap C.F C.Ω) ∈ C.cusps ∧
      (I : Set E) = α.comp (toPi S C e he) '' C.inertia V} := by
  ext I
  constructor
  · rintro ⟨_, ⟨_, ⟨c, hc, rfl⟩, rfl⟩, rfl⟩
    obtain ⟨w, rfl⟩ := exists_comap_eq (E := AlgebraicClosure F) c
    obtain ⟨V, rfl⟩ := across_surjective C e w
    have hV := (isPlace_across C e V).1 ((isPlace_comap_iff (F := F) _).1 (hp _ hc))
    exact ⟨V, hV, (hS V hV).2 hc, by rw [Subgroup.coe_map, image_inertia C e he hF hV, Set.image_image]; rfl⟩
  · rintro ⟨V, hV, hc, hI⟩
    refine ⟨_, ⟨_, ⟨(across C e V).comap (algebraMap (unr k F S) _), (hS V hV).1 hc, rfl⟩, rfl⟩, SetLike.coe_injective ?_⟩
    rw [hI, Subgroup.coe_map, image_inertia C e he hF hV, Set.image_image]; rfl

end SectionsAndComplements.FunctionField₂
