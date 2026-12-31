import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.FiniteOrbits.CocycleRank
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Splittings.SaturatedIdeal
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Jets.ChainRule

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Module Submodule Function
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {V J : Type} [Group V] [TopologicalSpace V] {N N' : Set (V → V)} {ψ : Pt p V} {X Y S S' T T' : Submodule ℂ_[p] (V → ℂ_[p])}
def combinationAction : ((V → V) →₀ ℂ_[p]) →ₗ[ℂ_[p]] End ℂ_[p] (V → ℂ_[p]) := Finsupp.linearCombination _ (LinearMap.funLeft _ _)
omit [Group V] [TopologicalSpace V] in
theorem c0_ac (b) (c : V → ℂ_[p]) : combinationAction b c = b.sum fun k a => a • c ∘ k := by rw [combinationAction, Finsupp.linearCombination_apply, LinearMap.finsupp_sum_apply]; rfl
theorem c0_as (h : IsStableCocycleSubmodule N ψ X) {b : (V → V) →₀ ℂ_[p]} (m : ↑b.support ⊆ N) {c} (o : c ∈ X) : combinationAction b c ∈ X := c0_ac b c ▸ sum_mem fun k a => smul_mem _ _ (h.2.2 k (m a) c o)
theorem stable_sup₂ (a : IsStableCocycleSubmodule N ψ X) (b : IsStableCocycleSubmodule N ψ Y) : IsStableCocycleSubmodule N ψ (X ⊔ Y) := ⟨le_sup_of_le_left a.1, sup_le a.2.1 b.2.1, fun k m =>
  (sup_le (fun c o => mem_sup_left (a.2.2 k m c o)) fun c o => mem_sup_right (b.2.2 k m c o) : _ ≤ comap (LinearMap.funLeft ℂ_[p] ℂ_[p] k) (X ⊔ Y))⟩
theorem movingPart_le_of_stable (a : IsStableCocycleSubmodule N ψ X) : yk N ψ X ≤ X := sup_le a.1 (span_le.2 (by rintro _ ⟨k, m, c, o, rfl⟩; exact sub_mem (a.2.2 k m c o) o))
omit [TopologicalSpace V] in
theorem movingPart_mono (a : X ≤ Y) : yk N ψ X ≤ yk N ψ Y := sup_le_sup_left (span_mono (by exact fun _ ⟨k, m, c, o, e⟩ => ⟨k, m, c, a o, e⟩)) _
theorem c0_co [FiniteDimensional ℂ_[p] (ContinuousTwistedCocycles ψ)] (a : IsStableCocycleSubmodule N ψ X) (b : IsStableCocycleSubmodule N ψ Y) (l : X < Y) : ∃ T, X ≤ T ∧ IsSimpleStep₃ N ψ T Y := by
  have := finiteDimensional_of_le b.2.1
  obtain ⟨T, t, m⟩ := (measure fun T : Submodule ℂ_[p] (V → ℂ_[p]) => finrank ℂ_[p] Y - finrank ℂ_[p] T).wf.has_min {T | IsStableCocycleSubmodule N ψ T ∧ X ≤ T ∧ T < Y} ⟨X, a, le_rfl, l⟩
  refine ⟨T, t.2.1, t.1, b, t.2.2, fun T' s u v => by_contra fun n => m T' ⟨s, t.2.1.trans u.le, v.lt_of_ne n⟩ ?_⟩
  have := finiteDimensional_of_le v
  exact Nat.sub_lt_sub_left (finrank_lt_finrank_of_lt t.2.2) (finrank_lt_finrank_of_lt u)
variable (p N) in
def isPointPreservingMonoid : Prop := id ∈ N ∧ (∀ k ∈ N, ∀ k' ∈ N, k ∘ k' ∈ N) ∧ ∀ k ∈ N, ∃ σ : V →* V, ⇑σ = k ∧ Continuous σ ∧ ∀ ψ : Pt p V, Continuous ψ → ∀ y, ψ (σ y) = ψ y
theorem stable_coboundaries_and_cocycles (h : isPointPreservingMonoid p N) (c : Continuous ψ) : IsStableCocycleSubmodule N ψ (TwistedCoboundaries ψ) ∧ IsStableCocycleSubmodule N ψ (ContinuousTwistedCocycles ψ) := by
  have l : TwistedCoboundaries ψ ≤ ContinuousTwistedCocycles ψ := span_le.2 (by rintro _ rfl; exact character_sub_one_mem_Zc c)
  refine ⟨⟨le_rfl, l, fun k m => ?_⟩, l, le_rfl, fun k m d o => ?_⟩ <;> obtain ⟨σ, rfl, a, b⟩ := h.2.2 k m
  · exact (span_le (p := comap (LinearMap.funLeft ℂ_[p] ℂ_[p] σ) (TwistedCoboundaries ψ))).2 (by rintro _ rfl; exact subset_span (funext fun y => congrArg (· - 1) (b ψ c y)))
  · exact mem_Zc_iff_continuous_cocycle.2 ⟨(mem_Zc_iff_continuous_cocycle.1 o).1.comp a, fun u v => by simp [(mem_Zc_iff_continuous_cocycle.1 o).2, b ψ c]⟩
variable (N ψ) in
def imageSpanOrderHom (β : J → (V → V) →₀ ℂ_[p]) : Submodule ℂ_[p] (V → ℂ_[p]) →o Submodule ℂ_[p] (V → ℂ_[p]) :=
  ⟨fun X => TwistedCoboundaries ψ ⊔ span _ {d | ∃ j, ∃ k ∈ N, ∃ c ∈ X, d = combinationAction (β j) c ∘ k}, fun _ _ l => sup_le_sup_left (span_mono (by exact fun _ ⟨j, k, m, c, o, e⟩ => ⟨j, k, m, c, l o, e⟩)) _⟩
section
variable {β : J → (V → V) →₀ ℂ_[p]} (h : isPointPreservingMonoid p N) (c : Continuous ψ) (hβ : ∀ j, ↑(β j).support ⊆ N)
omit [TopologicalSpace V] in
theorem combinationAction_comp_mem_imageSpan (j) {k} (m : k ∈ N) {d} (o : d ∈ X) : combinationAction (β j) d ∘ k ∈ imageSpanOrderHom N ψ β X := mem_sup_right (subset_span ⟨j, k, m, d, o, rfl⟩)
include h hβ
theorem imageSpanOrderHom_le_iff_mem_annihilator (a : IsStableCocycleSubmodule N ψ Y) : imageSpanOrderHom N ψ β X ≤ Y ↔ ∀ j, β j ∈ an N Y X := ⟨fun l j => ⟨hβ j, fun d o => c0_ac (β j) d ▸ l (combinationAction_comp_mem_imageSpan j h.1 o)⟩, fun l => sup_le a.1 (span_le.2 (by
  rintro _ ⟨j, k, m, d, o, rfl⟩; exact a.2.2 k m _ (c0_ac (β j) d ▸ (l j).2 d o)))⟩
include c
theorem c0_fs (a : IsStableCocycleSubmodule N ψ X) : IsStableCocycleSubmodule N ψ (imageSpanOrderHom N ψ β X) ∧ imageSpanOrderHom N ψ β X ≤ X := by
  have l := (imageSpanOrderHom_le_iff_mem_annihilator h hβ a).2 fun j => ⟨hβ j, fun d o => c0_ac (β j) d ▸ c0_as a (hβ j) o⟩
  exact ⟨⟨le_sup_left, l.trans a.2.1, fun k m => (sup_le (fun d o => mem_sup_left ((stable_coboundaries_and_cocycles h c).1.2.2 k m d o)) (span_le.2 (by
    rintro _ ⟨j, k', m', d, o, rfl⟩; exact combinationAction_comp_mem_imageSpan j (h.2.1 _ m' _ m) o)) : _ ≤ comap (LinearMap.funLeft ℂ_[p] ℂ_[p] k) (imageSpanOrderHom N ψ β X))⟩, l⟩
theorem stable_iterate_imageSpanOrderHom (a : IsStableCocycleSubmodule N ψ X) (n : ℕ) : IsStableCocycleSubmodule N ψ ((imageSpanOrderHom N ψ β)^[n] X) ∧ (imageSpanOrderHom N ψ β)^[n] X ≤ X := by
  induction n with
  | zero => exact ⟨a, le_rfl⟩
  | succ n i => exact iterate_succ_apply' (imageSpanOrderHom N ψ β) n X ▸ (c0_fs h c hβ i.1).imp_right (·.trans i.2)
theorem exists_stable_image_minimal [FiniteDimensional ℂ_[p] (ContinuousTwistedCocycles ψ)] (a : IsStableCocycleSubmodule N ψ X) {n : ℕ} (r : finrank ℂ_[p] X ≤ n) (e : Y = (imageSpanOrderHom N ψ β)^[n] X) : (∀ S', IsSimpleStep₃ N ψ S' Y → ¬ ∀ j, β j ∈ an N S' Y) ∧
    (∀ S', ∀ S ≤ X, Y ≤ S' → IsSimpleStep₃ N ψ S' S → ∀ j, β j ∈ an N S' S) ∧ ∀ T ≤ X, IsStableCocycleSubmodule N ψ T → (∀ S', ∀ S ≤ X, T ≤ S' → IsSimpleStep₃ N ψ S' S → ∀ j, β j ∈ an N S' S) → Y ≤ T := by
  have f n : imageSpanOrderHom N ψ β ((imageSpanOrderHom N ψ β)^[n] X) = (imageSpanOrderHom N ψ β)^[n] X ∨ finrank ℂ_[p] ((imageSpanOrderHom N ψ β)^[n + 1] X) + n < finrank ℂ_[p] X := by
    have k n := (c0_fs h c hβ (stable_iterate_imageSpanOrderHom h c hβ a n).1).2.eq_or_lt.imp_right fun l => have := finiteDimensional_of_le (stable_iterate_imageSpanOrderHom h c hβ a n).1.2.1; finrank_lt_finrank_of_lt l
    induction n with
    | zero => exact k 0
    | succ n i =>
      refine i.elim (fun i => .inl (by rw [iterate_succ_apply', i, i])) fun i => (k (n + 1)).imp_right fun l => ?_
      rw [iterate_succ_apply']
      omega
  replace f : imageSpanOrderHom N ψ β Y = Y := e ▸ (f n).resolve_right (by omega)
  refine ⟨fun S' s k => s.2.2.1.not_ge (f.ge.trans ((imageSpanOrderHom_le_iff_mem_annihilator h hβ s.1).2 k)), fun S' S l m s => (imageSpanOrderHom_le_iff_mem_annihilator h hβ s.1).1 (by_contra fun o => s.2.2.1.not_ge ?_), fun T l t k => ?_⟩
  · have q := s.2.2.2 _ (stable_sup₂ s.1 (c0_fs h c hβ s.2.1).1) (left_lt_sup.2 o) (sup_le s.2.2.1.le (c0_fs h c hβ s.2.1).2)
    suffices ∀ n, S ≤ S' ⊔ (imageSpanOrderHom N ψ β)^[n] X from (this n).trans (sup_le le_rfl (e ▸ m))
    intro n
    induction n with
    | zero => exact le_sup_of_le_right l
    | succ n i =>
      refine q.ge.trans (sup_le le_sup_left ((imageSpanOrderHom_le_iff_mem_annihilator h hβ (stable_sup₂ s.1 (stable_iterate_imageSpanOrderHom h c hβ a _).1)).2 fun j => ⟨hβ j, fun d o => ?_⟩))
      obtain ⟨u, u1, w, w1, rfl⟩ := mem_sup.1 (i o)
      rw [← c0_ac, map_add, iterate_succ_apply']
      exact add_mem_sup (c0_as s.1 (hβ j) u1) (combinationAction_comp_mem_imageSpan j h.1 w1)
  · have y := e ▸ stable_iterate_imageSpanOrderHom h c hβ a n
    by_contra o
    obtain ⟨S', u, s⟩ := c0_co t (stable_sup₂ t y.1) (left_lt_sup.2 o)
    exact s.2.2.1.not_ge (sup_le u (f.ge.trans (((imageSpanOrderHom N ψ β).monotone le_sup_right).trans ((imageSpanOrderHom_le_iff_mem_annihilator h hβ s.1).2 (k _ _ (sup_le l y.2) u s)))))
end
section
variable (l : N' ⊆ N) (e : LiesInSpanOnPointSum N N' fun _ : Unit => ψ)
include l e
theorem c0_st : IsStableCocycleSubmodule N' ψ X ↔ IsStableCocycleSubmodule N ψ X := ⟨fun a => ⟨a.1, a.2.1, fun k m c o => let ⟨b, u, v⟩ := e k m; by simpa [c0_ac] using add_mem (a.1 (v () c (a.2.1 o))) (c0_as a u o)⟩, fun a => ⟨a.1, a.2.1, fun k m => a.2.2 k (l m)⟩⟩
theorem isSimpleStep_iff_change_monoid : IsSimpleStep₃ N' ψ S' S ↔ IsSimpleStep₃ N ψ S' S := by simp only [IsSimpleStep₃, c0_st l e]
omit l in
theorem annihilator_eq_of_annihilator_eq_change_monoid (s : IsSimpleStep₃ N ψ S' S) (t : IsSimpleStep₃ N ψ T' T) (h : an N' T' T = an N' S' S) : an N T' T = an N S' S := Set.ext fun b => and_congr_right fun m => by
  obtain ⟨u, u1, w, w1, rfl⟩ := mem_sup.1 (((Finsupp.supported_eq_span_single ..).trans_le (span_le.2 (by
    rintro _ ⟨k, m, rfl⟩
    obtain ⟨b, u, v⟩ := e k m
    exact mem_sup.2 ⟨b, u, .single k 1 - b, fun c o => by simpa [c0_ac] using v () c o, by simp⟩)) : Finsupp.supported ℂ_[p] ℂ_[p] N ≤ Finsupp.supported ℂ_[p] ℂ_[p] N' ⊔ comap combinationAction ((ContinuousTwistedCocycles ψ).compatibleMaps (TwistedCoboundaries ψ))) m)
  have k {S' S} (s : IsSimpleStep₃ N ψ S' S) : (∀ c ∈ S, ((u + w).sum fun k a => a • c ∘ k) ∈ S') ↔ u ∈ an N' S' S := .trans (forall₂_congr fun c o => by
    rw [← c0_ac, ← c0_ac, map_add, LinearMap.add_apply, add_mem_cancel_right (s.1.1 (w1 (s.2.1.2.1 o)))]) (and_iff_right u1).symm
  rw [k s, k t, h]
theorem killsDirection_change_monoid_of_invariant (h : isPointPreservingMonoid p N) (c : Continuous ψ) (s : IsSimpleStep₃ N ψ S' S) {f : V → ℂ_[p]} (i : ∀ k ∈ N, ∀ y, f (k y) = f y) (w : Kw N ψ S' S f) : Kw N' ψ S' S f := fun θ A b b' t o u v => by
  have : ∀ k ∈ N, ∃ B, IsActionOnCohomology θ k B := fun k m => by
    obtain ⟨σ, rfl, a, b⟩ := h.2.2 k m
    exact kl_ex σ a fun y => by rw [t, t, b ψ c, i _ m]
  choose! B hB using this
  refine .trans (Finsupp.sum_congr fun k m => Finsupp.sum_congr fun k' m' => ?_) (w θ B b b' t hB (u.trans l) fun T' T a n =>
    (v T' T ((isSimpleStep_iff_change_monoid l e).2 a) (mt (annihilator_eq_of_annihilator_eq_change_monoid e s a) n)).imp (.imp_left (·.trans l)) (.imp_left (·.trans l)))
  rw [induced_cohomology_map_unique (o k (u (.inl m))) (hB k (l (u (.inl m)))), induced_cohomology_map_unique (o k' (u (.inr m'))) (hB k' (l (u (.inr m'))))]
end
variable [IsDomain (Br p V)] {M M' : Fa p V}
theorem c0_sl (h : HoldsOffThinSet fun ψ => M ψ ≤ M' ψ) : sat M ≤ sat M' := fun _ => sup_le_sup_left (span_mono (by exact fun _ ⟨s, a, b, c, e⟩ => ⟨s, a, b, holdsOffThinSubset_mono (Th_and_of_isDomain h c) fun _ _ _ o => o.1 o.2, e⟩)) _
theorem stable_sat_of_holdsOffThinSet (h : isPointPreservingMonoid p N) (t : HoldsOffThinSet fun ψ => IsStableCocycleSubmodule N ψ (M ψ)) (ψ : Pt p V) (c : Continuous ψ) : IsStableCocycleSubmodule N ψ (sat M ψ) := ⟨le_sup_left, sup_le (stable_coboundaries_and_cocycles h c).2.1 (span_le.2 (by rintro _ ⟨s, -, b, -, rfl⟩; exact b ψ c)),
  fun k m => (sup_le (fun d o => mem_sup_left ((stable_coboundaries_and_cocycles h c).1.2.2 k m d o)) (span_le.2 (by
    rintro _ ⟨s, a, b, d, rfl⟩
    exact mem_sup_right (subset_span ⟨fun χ => s χ ∘ k, fun y => a (k y), fun χ o => (stable_coboundaries_and_cocycles h o).2.2.2 k m _ (b χ o), holdsOffThinSubset_mono (Th_and_of_isDomain t d) fun χ _ _ o => o.1.2.2 k m _ o.2, rfl⟩))) : _ ≤ comap (LinearMap.funLeft ℂ_[p] ℂ_[p] k) (sat M ψ))⟩
omit [IsDomain (Br p V)] in
theorem iterate_imageSpan_eq_coboundaries_sup_sections (h : isPointPreservingMonoid p N) {β : J → Pt p V → (V → V) →₀ ℂ_[p]} (b : ∀ j, (∀ k, (β j · k) ∈ BoundedCharacterFunctions p V) ∧ ∃ T : Finset (V → V), ↑T ⊆ N ∧ ∀ ψ, (β j ψ).support ⊆ T) (t : ∀ ψ : Pt p V, Continuous ψ → IsStableCocycleSubmodule N ψ (M ψ))
    (w : ∃ W ≤ CocycleSectionsAlongFamily (uc p V), ∀ Ψ : ContinuousCharacterPoint p V, M Ψ.1 = TwistedCoboundaries Ψ.1 ⊔ vs (vl Ψ) W) (n : ℕ) : ∃ W ≤ CocycleSectionsAlongFamily (uc p V), ∀ Ψ : ContinuousCharacterPoint p V, (imageSpanOrderHom N Ψ.1 (β · Ψ.1))^[n] (M Ψ.1) = TwistedCoboundaries Ψ.1 ⊔ vs (vl Ψ) W := by
  choose b T t1 t2 using b
  have hβ ψ j : ↑(β j ψ).support ⊆ N := (Finset.coe_subset.2 (t2 j ψ)).trans (t1 j)
  induction n with
  | zero => exact w
  | succ n i =>
    obtain ⟨W, -, i⟩ := i
    have v (Ψ : ContinuousCharacterPoint p V) j (k : V → V) (s : V → Br p V) : vl Ψ ∘ (∑ g ∈ T j, bq (b j g) • s ∘ g) ∘ k = combinationAction (β j Ψ.1) (vl Ψ ∘ s) ∘ k := funext fun y => by
      rw [c0_ac, Finsupp.sum_of_support_subset _ (t2 j Ψ.1) _ (by simp)]
      simp only [comp_apply, Finset.sum_apply, map_sum, Pi.smul_apply, smul_eq_mul, map_mul]
      rfl
    have m (Ψ : ContinuousCharacterPoint p V) j k (m : k ∈ N) s (o : s ∈ W) : vl Ψ ∘ (∑ g ∈ T j, bq (b j g) • s ∘ g) ∘ k ∈ (imageSpanOrderHom N Ψ.1 (β · Ψ.1))^[n + 1] (M Ψ.1) := by
      rw [v, iterate_succ_apply', i]
      exact combinationAction_comp_mem_imageSpan (β := (β · Ψ.1)) j m (mem_sup_right (comp_mem_valueSpan _ o))
    refine ⟨span _ {d | ∃ j, ∃ k ∈ N, ∃ s ∈ W, d = (∑ g ∈ T j, bq (b j g) • s ∘ g) ∘ k}, span_mono ?_, fun Ψ => le_antisymm ?_ (sup_le (stable_iterate_imageSpanOrderHom h Ψ.2 (hβ _) (t _ Ψ.2) _).1.1 ?_)⟩
    · rintro _ ⟨j, k, a, s, o, rfl⟩ Ψ
      exact (stable_iterate_imageSpanOrderHom h Ψ.2 (hβ _) (t _ Ψ.2) _).1.2.1 (m Ψ j k a s o)
    · rw [iterate_succ_apply', i]
      refine sup_le le_sup_left (span_le.2 ?_)
      rintro _ ⟨j, k, a, d, o, rfl⟩
      refine (sup_le (fun d o => mem_sup_left ((stable_coboundaries_and_cocycles h Ψ.2).1.2.2 k a _ (c0_as (stable_coboundaries_and_cocycles h Ψ.2).1 (hβ _ j) o))) (span_le.2 ?_) : _ ≤ comap (LinearMap.funLeft ℂ_[p] ℂ_[p] k ∘ₗ combinationAction (β j Ψ.1)) (TwistedCoboundaries Ψ.1 ⊔ _)) o
      rintro _ ⟨s, o, rfl⟩
      exact mem_sup_right (Set.mem_of_eq_of_mem (v Ψ j k s).symm (comp_mem_valueSpan _ (subset_span ⟨j, k, a, s, o, rfl⟩)))
    · rw [valueSpan_span, span_le]
      rintro _ ⟨_, ⟨j, k, a, s, o, rfl⟩, rfl⟩
      exact m Ψ j k a s o
end ProPGrothendieck.VirtuallySolubleAction
