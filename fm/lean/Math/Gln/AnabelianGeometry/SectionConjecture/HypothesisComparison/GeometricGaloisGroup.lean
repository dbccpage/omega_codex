import Gln.AnabelianGeometry.SectionConjecture.UnramifiedOutsideS.Places
import Gln.AnabelianGeometry.SectionConjecture.HypothesisComparison.KrullTopology
import Gln.AnabelianGeometry.SectionConjecture.Statement.FundamentalGroups

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.FunctionField₂
open scoped IntermediateField

theorem inertial_of_sub_mem {F E : Type} [Field F] [Field E] [Algebra F E] {w : ValuationSubring E} {σ : E ≃ₐ[F] E}
    (h : ∀ x ∈ w, σ x - x ∈ w.nonunits) : Inertial w σ := by
  refine ⟨fun x => ⟨fun hx => ?_, fun hx => by simpa using w.add_mem _ _ (w.nonunits_subset (h x hx)) hx⟩, h⟩
  by_contra hn
  have h1 : x⁻¹ ∈ w.nonunits := w.inv_mem_nonunits_iff.2 (.inr hn)
  have h2 : (σ x)⁻¹ ∈ w.nonunits := by simpa using add_mem (h _ (w.nonunits_subset h1)) h1
  rcases w.inv_mem_nonunits_iff.1 h2 with h3 | h3
  · exact hn (by rw [(map_eq_zero σ).1 h3]; exact w.zero_mem)
  · exact h3 hx

section geo
variable (k B Ω : Type) [Field k] [Field B] [Field Ω] [Algebra k Ω] [Algebra B Ω]

variable {k B Ω} in
def HoldsInertia (U : Subgroup (geo k B Ω)) : Prop := ∀ V : ValuationSubring Ω, V ≠ ⊤ → (∀ x, IsAlgebraic k x → x ∈ V) →
  ∀ s : geo k B Ω, (∀ x ∈ V, V.valuation (s.1 x - x) < 1) → s ∈ U

def inertiaHull : Subgroup (geo k B Ω) := sInf {U | U.Normal ∧ IsOpen (U : Set (geo k B Ω)) ∧ HoldsInertia U}

variable {k B Ω} in
theorem mem_geo {g : Ω ≃ₐ[B] Ω} : g ∈ geo k B Ω ↔ ∀ x, IsAlgebraic k x → g x = x := mem_fixingSubgroup_iff _

theorem isClosed_inertiaHull [Algebra.IsAlgebraic B Ω] : IsClosed ((inertiaHull k B Ω).map (geo k B Ω).subtype : Set (Ω ≃ₐ[B] Ω)) := by
  have h : IsClosed (geo k B Ω : Set (Ω ≃ₐ[B] Ω)) := by
    have : (geo k B Ω : Set (Ω ≃ₐ[B] Ω)) = ⋂ x ∈ {x : Ω | IsAlgebraic k x}, MulAction.stabilizer (Ω ≃ₐ[B] Ω) x := by
      ext g; simp [mem_geo]
    rw [this]
    exact isClosed_biInter fun x _ => Subgroup.isClosed_of_isOpen _ (stabilizer_isOpen_of_isIntegral x)
  refine h.isClosedEmbedding_subtypeVal.isClosedMap _ ?_
  rw [inertiaHull, Subgroup.coe_sInf]
  exact isClosed_biInter fun U hU => U.isClosed_of_isOpen hU.2.1
end geo

variable (k F : Type) [Field k] [Field F] [Algebra k F]

def img : IntermediateField k (AlgebraicClosure F) := (IsScalarTower.toAlgHom k F _).fieldRange

theorem fix_img (g : AlgebraicClosure F ≃ₐ[img k F] AlgebraicClosure F) (b : F) : g (algebraMap F _ b) = algebraMap F _ b :=
  g.commutes ⟨_, b, rfl⟩

instance instIsAlgebraicSubtypeAlgebraicClosureMemIntermediateFieldImg : Algebra.IsAlgebraic (img k F) (AlgebraicClosure F) := by
  let : Algebra F (img k F) := (IsScalarTower.toAlgHom k F (AlgebraicClosure F)).equivFieldRange.toRingHom.toAlgebra
  have : IsScalarTower F (img k F) (AlgebraicClosure F) := .of_algebraMap_eq fun _ => rfl
  exact .tower_top (K := F) _

variable {k F}

theorem IsCurve.trdeg_eq_one (hF : IsCurve k F) : Algebra.trdeg k F = 1 := by
  obtain ⟨t, ht, _⟩ := hF.finite
  have h : IsTranscendenceBasis k ![t] := by
    rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic]
    refine ⟨algebraicIndependent_iff_transcendental.2 ht, ?_⟩
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
    have : Set.range ![t] = {t} := by simp
    rw [this]; infer_instance
  simpa using h.cardinalMk_eq_trdeg.symm

theorem IsCurve.trdeg_img (hF : IsCurve k F) : Algebra.trdeg k (img k F) = 1 :=
  (IsScalarTower.toAlgHom k F (AlgebraicClosure F)).equivFieldRange.trdeg_eq.symm.trans hF.trdeg_eq_one

theorem IsCurve.fg_img (hF : IsCurve k F) : (img k F).FG := by
  classical
  obtain ⟨t, -, _⟩ := hF.finite
  obtain ⟨s, hs⟩ : (⊤ : IntermediateField k⟮t⟯ F).FG := IntermediateField.fg_of_noetherian _
  refine ⟨(insert t s).image (IsScalarTower.toAlgHom k F _), ?_⟩
  rw [Finset.coe_image, ← IntermediateField.adjoin_map, Finset.coe_insert, Set.insert_eq, ← IntermediateField.adjoin_adjoin_left, hs,
    IntermediateField.restrictScalars_top, img, AlgHom.fieldRange_eq_map]

section res
variable (k F) (S : Set (ValuationSubring F))

def resPi : (AlgebraicClosure F ≃ₐ[img k F] AlgebraicClosure F) →* FundamentalGroupOutside k F S :=
  (AlgEquiv.restrictNormalHom (unr k F S)).comp (conjHom (.refl _) (.id _) (fix_img k F))

theorem continuous_resPi : Continuous (resPi k F S) :=
  (InfiniteGalois.restrictNormalHom_continuous (unr k F S)).comp
    (continuous_conjHom (B := F) (.refl _) (φ := .id _) (fix_img k F) continuous_id)

variable {k F S}
theorem coe_resPi (g : AlgebraicClosure F ≃ₐ[img k F] AlgebraicClosure F) (x : unr k F S) : (resPi k F S g x : AlgebraicClosure F) = g x :=
  AlgEquiv.restrictNormal_commutes _ _ x

variable (k) in
def toImg (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) : AlgebraicClosure F ≃ₐ[img k F] AlgebraicClosure F := conj (.refl _) σ (by rintro ⟨_, b, rfl⟩; exact σ.commutes b)

theorem resPi_surjective : Function.Surjective (resPi k F S) := fun τ => by
  obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure F) τ
  exact ⟨toImg k σ, AlgEquiv.ext fun x => Subtype.ext ((coe_resPi _ x).trans (AlgEquiv.restrictNormal_commutes σ _ x).symm)⟩

theorem resPi_eq_one {V : ValuationSubring (AlgebraicClosure F)} (hV : IsPlace k V) (hS : V.comap (algebraMap F _) ∉ S) {s : AlgebraicClosure F ≃ₐ[img k F] AlgebraicClosure F}
    (hs : ∀ x ∈ V, V.valuation (s x - x) < 1) : resPi k F S s = 1 :=
  AlgEquiv.ext fun x => Subtype.ext ((coe_resPi s x).trans ((mem_unr_iff k F S x.1).1 x.2 V (conj (.refl _) s (fix_img k F s)) hV hS
    (inertial_of_sub_mem fun y hy => V.mem_nonunits_iff.2 (hs y hy))))

theorem resPi_mem_geo {g : AlgebraicClosure F ≃ₐ[img k F] AlgebraicClosure F} : resPi k F S g ∈ geo k F (unr k F S) ↔ g ∈ geo k (img k F) (AlgebraicClosure F) := by
  have h (x : unr k F S) : IsAlgebraic k x.1 ↔ IsAlgebraic k x :=
    isAlgebraic_algHom_iff ((unr k F S).val.restrictScalars k) Subtype.val_injective
  rw [mem_geo, mem_geo]
  exact ⟨fun H x hx => (coe_resPi g ⟨x, mem_unr_of_isAlgebraic S hx⟩).symm.trans (congrArg Subtype.val (H _ ((h _).1 hx))),
    fun H x hx => Subtype.ext ((coe_resPi g x).trans (H _ ((h _).2 hx)))⟩

theorem holdsInertia_of_ker_le {U : Subgroup (geo k (img k F) (AlgebraicClosure F))} (h : ∀ s : geo k (img k F) (AlgebraicClosure F), resPi k F ∅ s.1 = 1 → s ∈ U) :
    HoldsInertia U := fun _ hV hk s hs =>
  h s (resPi_eq_one ⟨hV, fun a => hk _ (isAlgebraic_algebraMap a)⟩ (Set.notMem_empty _) hs)

theorem mem_fixedField_inertiaHull [CharZero k] (x : AlgebraicClosure F) :
    x ∈ IntermediateField.fixedField ((inertiaHull k (img k F) (AlgebraicClosure F)).map (geo ..).subtype) ↔ x ∈ unr k F ∅ := by
  rw [IntermediateField.mem_fixedField_iff]
  refine ⟨fun hx => (mem_unr_iff k F ∅ x).2 fun w σ hw hS hσ => ?_, ?_⟩
  · let g : geo k (img k F) (AlgebraicClosure F) :=
      ⟨toImg k σ, mem_geo.2 fun y hy => (mem_unr_iff k F ∅ y).1 (mem_unr_of_isAlgebraic ∅ hy) w σ hw hS hσ⟩
    exact hx g.1 ⟨g, Subgroup.mem_sInf.2 fun U hU => hU.2.2 w hw.ne (fun y hy => hw.mem_of_isAlgebraic hy) g
      fun y hy => w.mem_nonunits_iff.1 (hσ.2 y hy), rfl⟩
  · rintro hx _ ⟨g, hg, rfl⟩
    obtain ⟨W, hW⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
      (stabilizer_isOpen_of_isIntegral (K := F) (⟨x, hx⟩ : unr k F ∅)) (one_mem _)
    have := hW (Subgroup.mem_sInf.1 hg (W.toSubgroup.comap ((resPi k F ∅).comp (geo ..).subtype)) ⟨inferInstance,
      W.isOpen.preimage ((continuous_resPi k F ∅).comp continuous_subtype_val),
      holdsInertia_of_ker_le fun s hs => show resPi k F ∅ s.1 ∈ W.toSubgroup from hs ▸ one_mem _⟩)
    exact (coe_resPi g.1 ⟨x, hx⟩).symm.trans (congrArg Subtype.val this)

theorem ker_resPi [CharZero k] : (resPi k F ∅).ker = (inertiaHull k (img k F) (AlgebraicClosure F)).map (geo ..).subtype := by
  have : IsAlgClosure (img k F) (AlgebraicClosure F) := ⟨inferInstance, inferInstance⟩
  have : IsGalois (img k F) (AlgebraicClosure F) := {}
  refine Eq.trans ?_ (InfiniteGalois.fixingSubgroup_fixedField ⟨_, isClosed_inertiaHull k (img k F) (AlgebraicClosure F)⟩)
  ext g
  rw [IntermediateField.mem_fixingSubgroup_iff]
  exact ⟨fun h x hx => (coe_resPi g ⟨x, (mem_fixedField_inertiaHull x).1 hx⟩).symm.trans (by rw [MonoidHom.mem_ker.1 h]; rfl),
    fun h => AlgEquiv.ext fun x => Subtype.ext ((coe_resPi g x).trans (h _ ((mem_fixedField_inertiaHull _).2 x.2)))⟩

theorem NonAb.exists_subgroup (h : NonAb k F ∅) {ℓ : ℕ} (hℓ : ℓ.Prime) : ∃ (x y : geo k (img k F) (AlgebraicClosure F)) (U : Subgroup (geo k (img k F) (AlgebraicClosure F))),
    U.Normal ∧ IsOpen (U : Set (geo k (img k F) (AlgebraicClosure F))) ∧ (∀ q : ℕ, q.Prime → q ∣ U.index → q = ℓ) ∧ HoldsInertia U ∧ x * y * x⁻¹ * y⁻¹ ∉ U := by
  obtain ⟨P, _, _, t, hP, ht, ⟨x, hx⟩, ⟨y, hy⟩, hxy⟩ := h ℓ hℓ
  obtain ⟨x, rfl⟩ := resPi_surjective x
  obtain ⟨y, rfl⟩ := resPi_surjective y
  let ρ : geo k (img k F) (AlgebraicClosure F) →* geo k F (unr k F ∅) :=
    ((resPi k F ∅).comp (geo ..).subtype).codRestrict _ fun g => resPi_mem_geo.2 g.2
  have hρ : Continuous ρ := ((continuous_resPi k F ∅).comp continuous_subtype_val).subtype_mk _
  have := Fact.mk hℓ
  obtain ⟨n, hn⟩ := hP.exists_card_eq
  refine ⟨⟨x, resPi_mem_geo.1 hx⟩, ⟨y, resPi_mem_geo.1 hy⟩, (t.comp ρ).ker, inferInstance, (ht.isOpen_fiber 1).preimage hρ,
    fun q hq hd => (Nat.prime_dvd_prime_iff_eq hq hℓ).1 (hq.dvd_of_dvd_pow (n := n) (hd.trans ?_)),
    holdsInertia_of_ker_le fun s hs => ?_, fun h => hxy ?_⟩
  · rw [Subgroup.index_ker, ← hn]; exact Subgroup.card_subgroup_dvd_card _
  · exact show t (ρ s) = 1 by rw [show ρ s = 1 from Subtype.ext hs, map_one]
  · rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, map_inv, mul_inv_eq_one, mul_inv_eq_iff_eq_mul, ← map_mul] at h
    simpa [ρ, map_mul] using h
end res

def constEquiv {S : Set (ValuationSubring F)} (ι : AlgebraicClosure k →ₐ[k] unr k F S) :
    AlgebraicClosure k ≃ₐ[k] algebraicClosure k (AlgebraicClosure F) :=
  let j : AlgebraicClosure k →ₐ[k] AlgebraicClosure F := ((unr k F S).val.restrictScalars k).comp ι
  let c : AlgebraicClosure k →ₐ[k] algebraicClosure k (AlgebraicClosure F) :=
    j.codRestrict (algebraicClosure k _).toSubalgebra fun a => mem_algebraicClosure_iff.2 ((Algebra.IsAlgebraic.isAlgebraic a).algHom j)
  .ofBijective c (Algebra.IsAlgebraic.algHom_bijective₂ c IsAlgClosed.lift).1

theorem coe_constEquiv {S : Set (ValuationSubring F)} (ι : AlgebraicClosure k →ₐ[k] unr k F S) (a : AlgebraicClosure k) :
    (constEquiv ι a : AlgebraicClosure F) = ι a := rfl

theorem fixes_of_img (T : IntermediateField (img k F) (AlgebraicClosure F)) (hT : ∀ x, x ∈ T ↔ x ∈ unr k F ∅)
    (h : ∀ s : (algebraicClosure k (AlgebraicClosure F) ≃ₐ[k] algebraicClosure k (AlgebraicClosure F)) →* (T ≃ₐ[img k F] T),
      Continuous s → (∀ γ (z : T) (a : algebraicClosure k (AlgebraicClosure F)), z.1 = a.1 → (s γ z).1 = (γ a).1) →
      ∃! V : ValuationSubring T, (V ≠ ⊤ ∧ ∀ z : T, IsAlgebraic k z.1 → z ∈ V) ∧ ∀ γ z, s γ z ∈ V ↔ z ∈ V) : Fixes k F := by
  intro ι s hs
  let e : unr k F ∅ ≃+* T :=
    { toFun x := ⟨x.1, (hT _).2 x.2⟩, invFun x := ⟨x.1, (hT _).1 x.2⟩, map_mul' _ _ := rfl, map_add' _ _ := rfl }
  let c := constEquiv ι
  let r : (_ ≃ₐ[k] _) →* (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) :=
    conjHom c.symm.toRingEquiv (.id (algebraicClosure k (AlgebraicClosure F) ≃ₐ[k] _)) fun g b => by simp
  have hr : Function.Surjective r := fun σ => ⟨conj c.toRingEquiv σ fun b => by simp, by ext; simp [r]⟩
  let s' : _ →* (T ≃ₐ[img k F] T) := conjHom e (s.toMonoidHom.comp r) (by rintro g ⟨_, b, rfl⟩; exact (s _).commutes b)
  have key (V : ValuationSubring T) : ((V ≠ ⊤ ∧ ∀ z : T, IsAlgebraic k z.1 → z ∈ V) ∧ ∀ γ z, s' γ z ∈ V ↔ z ∈ V) ↔
      IsPlace k (V.comap e.toRingHom) ∧ ∀ σ x, s σ x ∈ V.comap e.toRingHom ↔ x ∈ V.comap e.toRingHom := by
    refine and_congr ⟨fun h => ⟨fun h' => h.1 (top_le_iff.1 fun y _ => ?_), fun a => h.2 _ (isAlgebraic_algebraMap a)⟩,
      fun h => ⟨fun h' => h.ne (by subst h'; rfl), fun z hz => h.mem_of_isAlgebraic (a := e.symm z) ?_⟩⟩
      ⟨fun h σ x => ?_, fun h γ z => h (r γ) (e.symm z)⟩
    · exact show e.symm y ∈ V.comap e.toRingHom from h' ▸ ValuationSubring.mem_top _
    · exact (isAlgebraic_algHom_iff ((unr k F ∅).val.restrictScalars k) Subtype.val_injective).1 hz
    · obtain ⟨γ, rfl⟩ := hr σ
      exact h γ (e x)
  obtain ⟨V, hV, hu⟩ := h s' (continuous_conjHom _ _ (s.continuous.comp (continuous_conjHom _ _ continuous_id))) fun γ z a hz => by
    obtain ⟨a, rfl⟩ := c.surjective a
    have h1 : e.symm z = ι a := Subtype.ext hz
    have h2 : c (r γ a) = γ (c a) := by simp [r]
    rw [← h2]
    exact congrArg Subtype.val ((congrArg (s (r γ)) h1).trans (hs _ a))
  refine ⟨_, (key V).1 hV, fun w hw => ?_⟩
  rw [← hu (w.comap e.symm.toRingHom) ((key _).2 hw)]
  rfl

end SectionsAndComplements.FunctionField₂
