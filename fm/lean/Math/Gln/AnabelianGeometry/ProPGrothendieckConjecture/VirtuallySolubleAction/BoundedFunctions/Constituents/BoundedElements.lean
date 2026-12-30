import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.Constituents.ImagesSpannedBySections

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Module Submodule Function
open scoped Classical
def c0S : Prop := ForAllGroupsAndSublayers fun p _ _ _ _ _ G U₀ U => ∀ K ≤ HomologyTrivialStabilizer p G U, ∀ t : Prop, ∃ (J : Type) (β : J → Pt p U → (U → U) →₀ ℂ_[p]), (∀ j, (∀ k, (β j · k) ∈ BoundedCharacterFunctions p U) ∧ ∃ T : Finset (U → U), ↑T ⊆ rs K U ∧ ∀ ψ, (β j ψ).support ⊆ T) ∧
  HoldsOffThinSet fun ψ => ∀ S' S, IsSimpleStep₃ (rs K U) ψ S' S → ((∀ j, β j ψ ∈ an (rs K U) S' S) ↔ (R2' U₀ (rs K U) ψ S' S ↔ ¬ t))
theorem derived_le_derived_of_le {Q : Type} [Group Q] {K K' : Subgroup (MulAut Q)} (l : K' ≤ K) {d d' : ℕ} (m : d ≤ d') : dr K' d' ≤ dr K d := by
  refine (Subgroup.map_mono (antitone_nat_of_succ_le (f := derivedSeries K') (fun n => Subgroup.commutator_le_left _ _) m)).trans (show dr K' d ≤ _ from ?_)
  clear m
  induction d with
  | zero => rwa [dr_zero, dr_zero]
  | succ d i => rw [dr_succ, dr_succ]; exact Subgroup.commutator_mono i i
theorem c0_core (un : SpansStabiliseUniformly) (ks : SaturatedFamilies₂) (cs : c0S) : C0 := by
  intro p _ Q _ _ _ _ _ _ g a b G₀ h1 h2 h3 h4 h5 E _ _ _ _ κ h6 h7 U₀ h8 h9 U le op M t ra
  obtain ⟨O₁, d₁, c₁, un⟩ := un p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₀ h8 h9 U le op
  replace cs := cs p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₀ h8 h9 U le op
  have ke := fun U l o => (deepGroupProperties_holds p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₀ h8 h9 U l o).2
  have fv := (kf_holds p Q g a b G₀ h1 h2 h3 h4 h5 U U op op).1
  obtain ⟨-, ⟨_, -⟩, pt, -⟩ := boundedRingNoetherianFactorial_holds p U fv
  obtain ⟨ω, gp⟩ := pt ⊥ inferInstance
  replace gp := Gp_univ_iff_value_injective.2 ((RingHom.injective_iff_ker_eq_bot _).2 gp)
  obtain ⟨-, -, -, _, x, -, -, -, f6⟩ := fv
  have := i1_fd (p := p) x f6
  replace ks := fun M => ks p Q g a b G₀ h1 h2 h3 h4 h5 U (uc p U) M op fun _ _ => rfl
  obtain ⟨O₀, l₀, c₀⟩ := exists_characteristic_le_of_proPSurfaceGroup h2 h3 ⟨U, op⟩
  generalize κ.range = G at *
  have nl O (l : O ≤ U) (c : MarkedSurfaceGroups.IsOpenCharacteristicSubgroup O) d := (dr_le_self d).trans (ke U le op O l c).1
  have hN O (l : O ≤ U) (c : MarkedSurfaceGroups.IsOpenCharacteristicSubgroup O) d : isPointPreservingMonoid p (rs (dr (HomologyTrivialStabilizer p G O) d) U) := by
    obtain ⟨r, e, h⟩ := (ke U le op O l c).2.2 _ (nl O l c d)
    rw [e]
    exact ⟨⟨1, by simp⟩, by rintro _ ⟨k, rfl⟩ _ ⟨k', rfl⟩; exact ⟨k * k', by simp⟩, by rintro _ ⟨k, rfl⟩; exact ⟨r k, rfl, (h k).1, (h k).2.2⟩⟩
  have eN : HoldsForDeepGroups p G U (isPointPreservingMonoid p) := ⟨O₀, 0, c₀, fun O l d _ c => hN O (l.trans l₀) c d⟩
  have bl {M : Fa p U} (r : sat M = M) (χ : Pt p U) (_ : Continuous χ) : TwistedCoboundaries χ ≤ M χ := r ▸ le_sup_left
  have ge {M M' : Fa p U} (r : sat M = M) (r' : sat M' = M') := (ks M (bl r)).2.2.2 M' r r'
  have rz {M : Fa p U} (r : sat M = M) : M ω.1 ≤ ContinuousTwistedCocycles ω.1 := r ▸ sup_le (stable_coboundaries_and_cocycles (hN O₀ l₀ c₀ 0) ω.2).2.1 (span_le.2 (by rintro _ ⟨s, -, b, -, rfl⟩; exact b _ ω.2))
  have eq {M M' : Fa p U} (r : sat M = M) (r' : sat M' = M') (l : M ω.1 ≤ M' ω.1) (n : ¬ finrank ℂ_[p] (M ω.1) < finrank ℂ_[p] (M' ω.1)) : M = M' :=
    have := finiteDimensional_of_le (rz r'); ((ge r r').1 _ gp l).antisymm ((ge r' r).1 _ gp (eq_of_le_of_finrank_le l (not_lt.1 n)).ge)
  refine ⟨?_, ?_⟩
  · obtain ⟨Y, ⟨y1, y2, y3⟩, mx⟩ := (measure fun Y : Fa p U => finrank ℂ_[p] (ContinuousTwistedCocycles ω.1) - finrank ℂ_[p] (Y ω.1)).wf.has_min {Y | IsRationalStableFamily G Y ∧ Tm G Y ∧ Y ≤ M} ⟨sat TwistedCoboundaries, ⟨(ks _ fun _ _ => le_rfl).1,
      ev_mono₃ eN fun N h => stable_sat_of_holdsOffThinSet h (Th_of_forall_continuous fun ψ c => (stable_coboundaries_and_cocycles h c).1)⟩, ev_mono₃ eN fun N h => holdsOffThinSubset_mono ((ks TwistedCoboundaries fun _ _ => le_rfl).2.2.1 ⊥ bot_le fun Ψ => by simp) fun ψ _ c e => e ▸ (movingPart_le_of_stable (stable_coboundaries_and_cocycles h c).1).antisymm le_sup_left,
      (c0_sl (Th_of_forall_continuous (bl ra.1))).trans ra.1.le⟩
    refine ⟨Y, y1, y2, y3, fun Y' z1 z2 z3 => ?_⟩
    have s := (ks (Y ⊔ Y') fun ψ c => le_sup_of_le_left (bl y1.1 ψ c)).1
    have l {Z} (z : sat Z = Z) (l : Z ≤ Y ⊔ Y') : Z ≤ sat (Y ⊔ Y') := z.ge.trans (c0_sl (Th_of_forall_continuous fun ψ _ => l ψ))
    refine (l z1.1 le_sup_right).trans (eq y1.1 s (l y1.1 le_sup_left _) fun n => mx _ ⟨⟨s, ev_mono₃ (ev_and₂ eN (ev_and₂ y1.2 z1.2)) fun N h => stable_sat_of_holdsOffThinSet h.1 (Th_of_forall_continuous fun ψ c => stable_sup₂ (h.2.1 ψ c) (h.2.2 ψ c))⟩,
      ev_mono₃ (ev_and₂ (ev_and₂ y1.2 z1.2) (ev_and₂ y2 z2)) fun N h => holdsOffThinSubset_mono (Th_and_of_isDomain (ge y1.1 z1.1).2.1 (Th_and_of_isDomain h.2.1 h.2.2)) fun ψ _ c e => ?_, (c0_sl (Th_of_forall_continuous fun ψ _ => sup_le y3 z3 ψ)).trans ra.1.le⟩
      (Nat.sub_lt_sub_left (n.trans_le (finrank_mono (rz s))) n)).ge
    rw [e.1.2.1]
    exact (movingPart_le_of_stable (stable_sup₂ (h.1.1 ψ c) (h.1.2 ψ c))).antisymm (sup_le (e.2.1.ge.trans (movingPart_mono le_sup_left)) (e.2.2.ge.trans (movingPart_mono le_sup_right)))
  obtain ⟨O₂, d₂, c₂, un⟩ := ev_and₂ (un _ inf_le_left _ le_rfl (cr_inf₂ c₁ c₀)) ra.2
  let I := {z : Subgroup Q × ℕ // MarkedSurfaceGroups.IsOpenCharacteristicSubgroup z.1 ∧ z.1 ≤ O₁ ⊓ O₀ ⊓ O₂ ∧ max d₁ d₂ ≤ z.2}
  let N (z : I) := rs (dr (HomologyTrivialStabilizer p G z.1.1) z.1.2) U
  have lU (z : I) : z.1.1 ≤ U := z.2.2.1.trans (inf_le_left.trans (inf_le_right.trans l₀))
  have sb O (l : O ≤ U) (c : MarkedSurfaceGroups.IsOpenCharacteristicSubgroup O) d (z : I) (u : z.1.1 ≤ O) (v : d ≤ z.1.2) : N z ⊆ rs (dr (HomologyTrivialStabilizer p G O) d) U := fun k ⟨s, m, e⟩ => ⟨s, derived_le_derived_of_le (ke O (l.trans le) c.1 _ u z.2.1).1 v m, e⟩
  replace un (z : I) := un _ (z.2.2.1.trans inf_le_right) _ (le_of_max_le_right z.2.2.2) z.2.1
  have : ∀ z : I, ∃ C : Fa p U, sat C = C ∧ (∀ ψ : Pt p U, Continuous ψ → IsStableCocycleSubmodule (N z) ψ (C ψ)) ∧ C ≤ M ∧ HoldsOffThinSet fun ψ => ((∀ S', IsSimpleStep₃ (N z) ψ S' (C ψ) → (R2' U₀ (N z) ψ S' (C ψ) ↔ t)) ∧ ∀ S', ∀ S ≤ M ψ, C ψ ≤ S' → IsSimpleStep₃ (N z) ψ S' S →
      (R2' U₀ (N z) ψ S' S ↔ ¬ t)) ∧ ∀ T ≤ M ψ, IsStableCocycleSubmodule (N z) ψ T → (∀ S', ∀ S ≤ M ψ, T ≤ S' → IsSimpleStep₃ (N z) ψ S' S → (R2' U₀ (N z) ψ S' S ↔ ¬ t)) → C ψ ≤ T := fun z => by
    obtain ⟨J, β, b1, b2⟩ := cs _ (nl _ (lU z) z.2.1 z.1.2) t
    have h := hN _ (lU z) z.2.1 z.1.2
    have hβ ψ j : ↑(β j ψ).support ⊆ N z := let ⟨T, u, v⟩ := (b1 j).2; (Finset.coe_subset.2 (v ψ)).trans u
    obtain ⟨W, w1, -, -, w2, w3⟩ := (ks M (bl ra.1)).2.1
    rw [ra.1] at w2 w3
    have fi ψ c := stable_iterate_imageSpanOrderHom h c (hβ ψ) ((un z).2 ψ c) (finrank (Br p U) W)
    obtain ⟨W', w4, w5⟩ := iterate_imageSpan_eq_coboundaries_sup_sections h b1 (un z).2 ⟨W, w1, fun Ψ => (w2 Ψ).trans (sup_eq_right.2 ((bl ra.1 _ Ψ.2).trans_eq (w2 Ψ))).symm⟩ (finrank (Br p U) W)
    have k := ks _ fun ψ c => (fi ψ c).1.1
    refine ⟨_, k.1, stable_sat_of_holdsOffThinSet h (Th_of_forall_continuous fun ψ c => (fi ψ c).1), (c0_sl (Th_of_forall_continuous fun ψ c => (fi ψ c).2)).trans ra.1.le, holdsOffThinSubset_mono (Th_and_of_isDomain (k.2.2.1 W' w4 w5) (Th_and_of_isDomain b2 (w3 _ fun _ => .rfl).1)) fun ψ _ c ⟨e1, e2, e3⟩ => ?_⟩
    obtain ⟨i1, i2, i3⟩ := exists_stable_image_minimal h c (hβ ψ) ((un z).2 ψ c) e3.le e1
    exact ⟨⟨fun S' s => by have := mt (e2 _ _ s).2 (i1 S' s); tauto, fun S' S u v s => (e2 _ _ s).1 (i2 S' S u v s)⟩, fun T u v w => i3 T u v fun S' S u' v' s => (e2 _ _ s).2 (w S' S u' v' s)⟩
  choose C k1 k2 k3 k4 using this
  obtain ⟨z, -, mn⟩ := (measure fun z : I => if t then finrank ℂ_[p] (C z ω.1) else finrank ℂ_[p] (ContinuousTwistedCocycles ω.1) - finrank ℂ_[p] (C z ω.1)).wf.has_min Set.univ ⟨⟨(_, _), cr_inf₂ (cr_inf₂ c₁ c₀) c₂, le_rfl, le_rfl⟩, trivial⟩
  suffices ∀ O ≤ z.1.1, ∀ d ≥ z.1.2, MarkedSurfaceGroups.IsOpenCharacteristicSubgroup O → ∃ y : I, rs (dr (HomologyTrivialStabilizer p G O) d) U = N y ∧ C z = C y from ⟨C z, ⟨k1 z, _, _, z.2.1, fun O u d v c => let ⟨y, e, f⟩ := this O u d v c; e ▸ f ▸ k2 y⟩, k3 z, _, _, z.2.1,
    fun O u d v c => let ⟨y, e, f⟩ := this O u d v c; e ▸ f ▸ holdsOffThinSubset_mono (k4 y) fun _ _ _ => And.left⟩
  intro O u d v c
  let y : I := ⟨(O, d), c, u.trans z.2.2.1, z.2.2.2.trans v⟩
  have l : N y ⊆ N z := sb _ (lU z) z.2.1 _ y u v
  have e : LiesInSpanOnPointSum (N z) (N y) fun _ : Unit => ω.1 := fun k m => by
    simpa using gp.2.2 _ ((un y).1 Unit 1 fun _ => .const 1) k (sb _ (inf_le_right.trans l₀) (cr_inf₂ c₁ c₀) _ z (z.2.2.1.trans inf_le_left) (le_of_max_le_left z.2.2.2) m)
  have r {S' S} (s : IsSimpleStep₃ (N z) ω.1 S' S) : R2' U₀ (N y) ω.1 S' S → R2' U₀ (N z) ω.1 S' S := fun ⟨f, f', a1, a2, a3⟩ => ⟨f, f', a1, a2, fun α β w => a3 α β (killsDirection_change_monoid_of_invariant l e (hN _ (lU z) z.2.1 _) ω.2 s (fun k ⟨σ, m, q⟩ x => by
    have := (mem_nn_iff.1 ((ke U₀ le_rfl h9.1 _ ((lU z).trans le) z.2.1).1 (dr_le_self _ m))).2.2
    simp [q, show f (σ x) = f x from congrFun (this f a1) x, show f' (σ x) = f' x from congrFun (this f' a2) x]) w)⟩
  have gz := gp.2.2 _ (k4 z)
  have gy := gp.2.2 _ (k4 y)
  refine ⟨y, rfl, ?_⟩
  replace mn : ¬ (ite t _ _ : ℕ) < ite t _ _ := mn y trivial
  by_cases t
  · refine (eq (k1 y) (k1 z) (gy.2 _ (k3 z _) ((c0_st l e).2 (k2 z _ ω.2)) fun S' S u v s => ?_) (by simpa only [if_pos ‹t›] using mn)).symm
    have := gz.1.2 S' S u v ((isSimpleStep_iff_change_monoid l e).1 s)
    have := r ((isSimpleStep_iff_change_monoid l e).1 s)
    tauto
  · refine eq (k1 z) (k1 y) (gz.2 _ (k3 y _) ((c0_st l e).1 (k2 y _ ω.2)) fun S' S u v s => ?_) fun n => mn ?_
    · have := gy.1.2 S' S u v ((isSimpleStep_iff_change_monoid l e).2 s)
      have := r s
      tauto
    · simpa only [if_neg ‹¬ t›] using Nat.sub_lt_sub_left (n.trans_le (finrank_mono (rz (k1 y)))) n
end ProPGrothendieck.VirtuallySolubleAction
