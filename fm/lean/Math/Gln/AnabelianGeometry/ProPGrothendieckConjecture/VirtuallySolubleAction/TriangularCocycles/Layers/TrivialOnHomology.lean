import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.Slices
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.Pairs.AbelianStep
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.TriangularCocycles.Lemmas.Part07

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Module Submodule
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open scoped Classical
section
variable {p : ℕ} [Fact p.Prime] {V : Type} [Group V]
theorem lb_u (ψ : Pt p V) (g : V) : ψ g ≠ 0 := ((Group.isUnit g).map ψ).ne_zero
theorem lb_c1 (ψ : Pt p V) (x y : V) : ψ (x * y * x⁻¹ * y⁻¹) = 1 := by
  refine mul_right_cancel₀ (lb_u ψ (y * x)) ?_
  rw [← map_mul, one_mul, show x * y * x⁻¹ * y⁻¹ * (y * x) = x * y by group, map_mul, map_mul, mul_comm]
theorem lb_bd [TopologicalSpace V] {ψ : Pt p V} {d : V → ℂ_[p]} (m : d ∈ ContinuousTwistedCocycles ψ) (z : ∀ y, ψ y = 1 → d y = 0) : d ∈ TwistedCoboundaries ψ := by
  obtain ⟨-, h⟩ := mem_continuousTwistedCocycles_iff₂.1 m
  by_cases q : ∀ y, ψ y = 1
  · exact mem_coboundaries_iff_exists_mul_sub_one.2 ⟨0, fun x => by rw [z x (q x), zero_mul]⟩
  obtain ⟨y, q⟩ := not_forall.1 q
  have cm : ∀ x, d (x * y) = d (y * x) := fun x => by
    rw [show x * y = x * y * x⁻¹ * y⁻¹ * (y * x) by group, h, z _ (lb_c1 ψ x y), lb_c1, zero_add, one_mul]
  refine mem_coboundaries_iff_exists_mul_sub_one.2 ⟨d y / (ψ y - 1), fun x => ?_⟩
  have := cm x
  rw [h, h] at this
  have n : ψ y - 1 ≠ 0 := sub_ne_zero.2 q
  field_simp
  linear_combination -this
end
theorem derived_le_derived_of_le₃ {Q : Type} [Group Q] {K K' : Subgroup (MulAut Q)} (h : K ≤ K') {d d' : ℕ} (l : d ≤ d') : dr K d' ≤ dr K' d := by
  have a : ∀ n, dr K n ≤ dr K' n := fun n => by
    induction n with
    | zero => rwa [dr_zero, dr_zero]
    | succ n i => rw [dr_succ, dr_succ]; exact Subgroup.commutator_mono i i
  have b : ∀ n, dr K (d + n) ≤ dr K d := fun n => by
    induction n with
    | zero => exact le_rfl
    | succ n i =>
      rw [← add_assoc, dr_succ]
      exact (Subgroup.commutator_le.2 fun x hx y hy => mul_mem (mul_mem (mul_mem hx hy) (inv_mem hx)) (inv_mem hy)).trans i
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le l
  exact (b n).trans (a d)
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] {W V : Subgroup Q} {d d' r s : ℕ}
theorem lb_rk (L : layerDualityProperties p V d) (h : IsOpenAbelianQuotient W V) {M : Fa p V} {M' : Fa p W} (sm : sat M = M) (t : HoldsOffThinSet fun ψ => finrank ℂ_[p] (M ψ) = r + 1)
    (e : HoldsOffThinSet fun ψ => TwistedCoboundaries (ψ.comp (Subgroup.inclusion h.2.1)) ⊔ up h.2.1 M ψ = M' (ψ.comp (Subgroup.inclusion h.2.1))) :
    HoldsOffThinSet fun ψ => finrank ℂ_[p] (M' (ψ.comp (Subgroup.inclusion h.2.1))) = r * W.relIndex V + 1 := by
  have := L.dom
  refine holdsOffThinSubset_mono (Th_and_of_isDomain e (th_twist_restrict_ne_one L h t)) fun ψ _ c a => ?_
  rw [← a.1]
  exact finrank_sup_up_eq_mul_relIndex_add_one h a.2.1 fun ζ => have c := coboundaries_le_and_le_cocycles_of_sat_eq sm (c.mul (trivialOn_mem_finiteOrderCharacters h ζ).continuous : Continuous (ψ * ζ.1)); ⟨c.1, c.2, a.2.2 ζ⟩
theorem Th_Ok_restriction (L : layerDualityProperties p V d) (L' : layerDualityProperties p W d') (h : IsOpenAbelianQuotient W V) {M : Fa p V} {M' : Fa p W} {N : Set (V → V)} {N' : Set (W → W)}
    (rn : ∀ k ∈ N, ∃ k' ∈ N', Subgroup.inclusion h.2.1 ∘ k' = k ∘ Subgroup.inclusion h.2.1) (sm : sat M = M)
    (t : HoldsOffThinSet fun ψ => finrank ℂ_[p] (M ψ) = r + 1) (t' : HoldsOffThinSet fun ψ => finrank ℂ_[p] (M' ψ) = r * W.relIndex V + 1)
    (e : HoldsOffThinSet fun ψ => TwistedCoboundaries (ψ.comp (Subgroup.inclusion h.2.1)) ⊔ up h.2.1 M ψ = M' (ψ.comp (Subgroup.inclusion h.2.1)))
    (u : HoldsOffThinSet fun ψ => finrank ℂ_[p] (pp M ψ) = s + 1) (u' : HoldsOffThinSet fun ψ => finrank ℂ_[p] (pp M' ψ) = s * W.relIndex V + 1)
    (f : HoldsOffThinSet fun ψ => TwistedCoboundaries (ψ.comp (Subgroup.inclusion h.2.1)) ⊔ up h.2.1 (pp M) ψ = pp M' (ψ.comp (Subgroup.inclusion h.2.1)))
    (tm : HoldsOffThinSet fun ψ => yk N ψ (M ψ) = M ψ) (st : ∀ ψ : Pt p W, Continuous ψ → IsStableCocycleSubmodule N' ψ (M' ψ)) :
    HoldsOffThinSet fun χ => IsGoodPointOfFamily N' M' (χ.comp (Subgroup.inclusion h.2.1)) := by
  have := L.dom
  have := L'.dom
  have o : Continuous (Subgroup.inclusion h.2.1) := continuous_inclusion h.2.1
  refine holdsOffThinSubset_mono (Th_and_of_isDomain (Th_and_of_isDomain (lb_rk L h sm t e) (lb_rk L h (L.st M sm).2.1 u f)) (Th_and_of_isDomain e (th_twist_restrict_ne_one L h tm))) fun χ _ c a => ?_
  obtain ⟨⟨a1, a2⟩, a3, a4, a5⟩ := a
  refine ⟨a4, le_antisymm ?_ (a3.ge.trans (sup_le le_sup_left (iSup₂_le fun ζ z => ?_))), holdsOffThinSubset_mono (Th_and_of_isDomain t' u') fun _ _ _ b => ⟨a1.trans b.1.symm, a2.trans b.2.symm⟩⟩
  · obtain ⟨s1, -, s3⟩ := st (χ.comp (Subgroup.inclusion h.2.1)) (c.comp o)
    refine sup_le s1 (span_le.2 ?_)
    rintro _ ⟨k, i, v, w, rfl⟩
    exact sub_mem (s3 k i v w) w
  rintro _ ⟨v, m, rfl⟩
  refine (sup_le ?_ (span_le.2 ?_) : yk N (χ * ζ) (M (χ * ζ)) ≤ (yk N' (χ.comp (Subgroup.inclusion h.2.1)) (M' (χ.comp (Subgroup.inclusion h.2.1)))).comap (LinearMap.funLeft _ _ (Subgroup.inclusion h.2.1))) ((a5 ⟨ζ, z⟩).ge m)
  · intro v m
    obtain ⟨b, m⟩ := mem_coboundaries_iff_exists_mul_sub_one.1 m
    exact mem_sup_left (mem_coboundaries_iff_exists_mul_sub_one.2 ⟨b, fun y => (m _).trans (by rw [← mul_trivialOn_comp_inclusion h χ ⟨ζ, z⟩]; rfl)⟩)
  · rintro _ ⟨k, i, v, w, rfl⟩
    obtain ⟨k', i', q⟩ := rn k i
    refine mem_sup_right (subset_span ⟨k', i', v ∘ Subgroup.inclusion h.2.1, a3.le (mem_sup_right (comp_inclusion_mem_up h ⟨ζ, z⟩ w)), ?_⟩)
    change (v ∘ k - v) ∘ Subgroup.inclusion h.2.1 = _
    rw [Function.comp_assoc, q]
    rfl
omit [IsTopologicalGroup Q] [CompactSpace Q] in
theorem lb_k {K : Subgroup (MulAut Q)} {Y X : Fa p V} {ρ : K →* MulAut V} (e : rs K V = Set.range fun k => ⇑(ρ k)) (hr : ∀ k, Continuous (ρ k) ∧ (∀ y, (ρ k y).1 = k.1 y) ∧ ∀ ψ : Pt p V, Continuous ψ → ∀ y, ψ (ρ k y) = ψ y)
    (l : X ≤ pp Y) (zf : ∀ ψ : Pt p V, Continuous ψ → yk (rs K V) ψ (ContinuousTwistedCocycles ψ) ≤ Y ψ ∧ ∀ g ∈ pp Y ψ, ∀ k ∈ rs K V, g ∘ k = g) :
    ∀ k ∈ rs K V, Continuous k ∧ (∃ κ : V ≃* V, ⇑κ = k ∧ ⇑κ.symm ∈ rs K V) ∧ ∀ ψ : Pt p V, Continuous ψ → ψ ∘ k = ψ ∧ (∀ c ∈ ContinuousTwistedCocycles ψ, c ∘ k - c ∈ Y ψ) ∧ ∀ g ∈ X ψ, g ∘ k = g := by
  intro k' i
  obtain ⟨k, rfl⟩ := e.le i
  refine ⟨(hr k).1, ⟨ρ k, rfl, e.ge ⟨k⁻¹, by change ⇑(ρ k⁻¹) = _; rw [map_inv]; rfl⟩⟩, fun ψ c => ⟨funext ((hr k).2.2 ψ c), fun v m => (zf ψ c).1 (mem_sup_right (subset_span ⟨_, i, v, m, rfl⟩)), fun g m => (zf ψ c).2 g (l ψ m) _ i⟩⟩
end
end ProPGrothendieck.VirtuallySolubleAction
