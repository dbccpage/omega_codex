import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.DescentSteps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CrossRatioCovering

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
theorem of_two_of_three_of_two_of_three {A B C A' B' C' Q : Prop} : (A ∨ B) ∧ (A ∨ C) ∧ (B ∨ C) → (A' ∨ B') ∧ (A' ∨ C') ∧ (B' ∨ C') → (A → A' → Q) → (B → B' → Q) → (C → C' → Q) → Q := by
  tauto
section
variable {p : ℕ} [Fact p.Prime]
theorem one_le_norm_of_three_pairings (x : PadicAlgCl p) (h : x - 1 ≠ 0) : (1 ≤ ‖x - 1‖ ∨ 1 ≤ ‖(x - 1)⁻¹‖) ∧ (1 ≤ ‖x - 1‖ ∨ 1 ≤ ‖-x‖) ∧ (1 ≤ ‖(x - 1)⁻¹‖ ∨ 1 ≤ ‖-x‖) := by
  rw [norm_inv, one_le_inv₀ (norm_pos_iff.2 h)]
  have i := IsUltrametricDist.norm_add_le_max (x - 1) (-x)
  have j := IsUltrametricDist.norm_add_le_max (-1) x
  rw [show x - 1 + -x = -1 by ring, norm_neg, norm_one] at i
  rw [show -1 + x = x - 1 by ring, norm_neg, norm_one] at j
  refine ⟨le_total _ _, le_max_iff.1 i, ?_⟩
  rw [norm_neg]
  rcases le_total 1 ‖x‖ with l | l
  · exact .inr l
  · exact .inl (j.trans (max_le le_rfl l))
theorem eq_map_of_agree_on_three_pairings (g : RingAut (PadicAlgCl p)) {x y z x' y' z' : PadicAlgCl p} (h : x - 1 ≠ 0 ∧ y - 1 = (x - 1)⁻¹ ∧ z - 1 = -x) (h' : x' - 1 ≠ 0 ∧ y' - 1 = (x' - 1)⁻¹ ∧ z' - 1 = -x')
    (g0 : 1 ≤ ‖x - 1‖ → 1 ≤ ‖x' - 1‖ → x' = g x) (g1 : 1 ≤ ‖y - 1‖ → 1 ≤ ‖y' - 1‖ → y' = g y) (g2 : 1 ≤ ‖z - 1‖ → 1 ≤ ‖z' - 1‖ → z' = g z) : x' = g x := by
  have o := one_le_norm_of_three_pairings _ h.1
  have o' := one_le_norm_of_three_pairings _ h'.1
  have m : ∀ v v', v' = g v → v' - 1 = g (v - 1) := fun v v' e => by rw [e, map_sub, map_one]
  have i := fun a b => m _ _ (g1 a b)
  have j := fun a b => m _ _ (g2 a b)
  rw [h.2.1, h'.2.1, map_inv₀, inv_inj, map_sub, map_one, sub_left_inj] at i
  rw [h.2.2, h'.2.2, map_neg, neg_inj] at j
  exact of_two_of_three_of_two_of_three o o' g0 i j
variable {r : ℕ} {P : Type} [Group P] [TopologicalSpace P] {S : CuspidalExtension.ProPSurfaceGroup p 0 r P} {O : Subgroup P} {a b c d : Cusp₂ S} {k : Type} [Field k] {u : Subgroup P → Cusp₂ S → k} {ζ : ℕ → k}
theorem cuspidalAut_one_map_subgroup : CuspidalAut.mp (1 : CuspidalAut S) O = O := O.map_id
def classPreservingSubgroup (S : CuspidalExtension.ProPSurfaceGroup p 0 r P) (O : Subgroup P) : Subgroup (CuspidalAut S) where
  carrier := {κ | CuspidalAut.PreservesLayerAndCuspClasses κ O}
  one_mem' := ⟨cuspidalAut_one_map_subgroup, fun _ => .rfl⟩
  mul_mem' {x y} h l := ⟨by rw [CuspidalAut.mp_mul, l.1, h.1], fun a => (h.2 _).trans (l.2 a)⟩
  inv_mem' {x} h := ⟨by conv_lhs => rw [← h.1, ← CuspidalAut.mp_mul, inv_mul_cancel, cuspidalAut_one_map_subgroup], fun a => by
    have := h.2 (x.1.2.2.symm a)
    rw [Equiv.apply_symm_apply] at this
    exact this.symm⟩
theorem coveringSubgroup_level_zero : sb O a b 0 = O := le_antisymm (coveringSubgroup_le 0) fun _ m => Subgroup.subset_closure ⟨m, by simp⟩
theorem cuspCoordinate_sub_ne_zero (A : At u ζ) (l : IsLayer₂ S O) (h : ¬ SameCuspClass O a b) : u O a - u O b ≠ 0 := sub_ne_zero.2 (mt (A.sep O a b l).1 h)
theorem crossRatio_ne_zero (A : At u ζ) (l : IsLayer₂ S O) (s : ThreeDistinctCuspClasses O a b c) (t : ThreeDistinctCuspClasses O a b d) : cr u O a b c d ≠ 0 :=
  div_ne_zero (mul_ne_zero (cuspCoordinate_sub_ne_zero A l t.2.1) (cuspCoordinate_sub_ne_zero A l s.2.2)) (mul_ne_zero (cuspCoordinate_sub_ne_zero A l t.2.2) (cuspCoordinate_sub_ne_zero A l s.2.1))
theorem crossRatio_eq_one_of_sameCuspClass (A : At u ζ) (l : IsLayer₂ S O) (s : ThreeDistinctCuspClasses O a b c) (h : SameCuspClass O d c) : cr u O a b c d = 1 := by
  rw [cr, (A.sep O d c l).2 h]
  exact (div_eq_one_iff_eq (mul_ne_zero (cuspCoordinate_sub_ne_zero A l s.2.2) (cuspCoordinate_sub_ne_zero A l s.2.1))).2 (mul_comm _ _)
theorem crossRatio_other_pairings (A : At u ζ) (l : IsLayer₂ S O) (s : ThreeDistinctCuspClasses O a b c) (t : ThreeDistinctCuspClasses O a b d) (h : ¬ SameCuspClass O d c) :
    cr u O a b c d - 1 ≠ 0 ∧ cr u O a c b d - 1 = (cr u O a b c d - 1)⁻¹ ∧ cr u O c b a d - 1 = -cr u O a b c d := by
  have n1 := cuspCoordinate_sub_ne_zero A l (mt SameCuspClass.symm s.1)
  have n2 := cuspCoordinate_sub_ne_zero A l s.2.1
  have n3 := cuspCoordinate_sub_ne_zero A l t.2.2
  have n4 := cuspCoordinate_sub_ne_zero A l h
  have n5 := cuspCoordinate_sub_ne_zero A l (mt SameCuspClass.symm s.2.1)
  have e : (cr u O a c b d - 1) * (cr u O a b c d - 1) = 1 := by
    simp only [cr, xr]
    field_simp
    ring
  refine ⟨right_ne_zero_of_mul_eq_one e, eq_inv_of_mul_eq_one_left e, ?_⟩
  simp only [cr, xr]
  field_simp
  ring
theorem cusp_triple_map_cuspidalAut (H : AllLayersGenusZero S) (l : IsLayer₂ S O) (κ : CuspidalAut S) (s : ThreeDistinctCuspClasses O a b c) : ThreeDistinctCuspClasses (CuspidalAut.mp κ O) (κ.1.2.2 a) (κ.1.2.2 b) (κ.1.2.2 c) :=
  have x := ((H O l).2.2.2 κ).2
  ⟨mt (x _ _).1.1 s.1, mt (x _ _).1.1 s.2.1, mt (x _ _).1.1 s.2.2⟩
end
theorem g4_of (ly : LayersGenusZero) (da : CuspCoordinatesDescent) (tp : CrossRatioTransport) (ug : EqualityFromRootsOfUnity) : G4 := by
  intro p _ n K Ω P E _ _ _ _ _ _ _ _ _ _ _ X p2 κ ι u ζ ka A gd
  have H : AllLayersGenusZero X.S := ly p n P X.S
  have al := da p n K Ω P E X p2 κ ι u ζ ka A gd
  have tp := tp p n K Ω P E X p2 κ ι u ζ ka A al
  have ug := ug p n K Ω P E X p2 κ ι u ζ ka A gd
  have st : ∀ O a b c d, IsLayer₂ X.S O → ThreeDistinctCuspClasses O a b c → ThreeDistinctCuspClasses O a b d → 1 ≤ ‖cr u O a b c d - 1‖ → CrossRatioRootsEquivariantNearOne X κ ι u O a b c d := by
    intro O a b c d l s t h
    obtain ⟨y, hy⟩ := al O a b c d l
    have : Algebra.IsAlgebraic K Ω := IsAlgClosure.isAlgebraic
    refine ⟨⟨(classPreservingSubgroup X.S O).comap κ ⊓ (MulAction.stabilizer (Ω ≃ₐ[K] Ω) y).comap X.π.toMonoidHom,
      (ka.2 O l).inter ((stabilizer_isOpen_of_isIntegral y).preimage X.π.continuous)⟩, fun e m g pa _ i => ?_⟩
    have kp : CuspidalAut.PreservesLayerAndCuspClasses (κ e) O := m.1
    have fy : X.π e y = y := m.2
    have gx : g (cr u O a b c d) = cr u O a b c d := by rw [← hy, ← pa y, fy]
    have q : cr u (CuspidalAut.mp (κ e) O) ((κ e).1.2.2 a) ((κ e).1.2.2 b) ((κ e).1.2.2 c) ((κ e).1.2.2 d) = cr u O a b c d := by
      simp only [kp.1, cr, fun x => (A.sep O _ x l).2 (kp.2 x)]
    cases i with
    | zero => rw [coveringSubgroup_level_zero, Tr, q, gx]
    | succ i => exact ug O a b c d e g _ _ _ l s t pa rfl rfl q.symm h h (by rw [gx, div_self (crossRatio_ne_zero A l s t)]; exact IsOfFinOrder.one) i
  intro e g pa
  have go : ∀ O a b c d, IsLayer₂ X.S O → ThreeDistinctCuspClasses O a b c → ThreeDistinctCuspClasses O a b d → 1 ≤ ‖cr u O a b c d - 1‖ →
      1 ≤ ‖cr u (CuspidalAut.mp (κ e) O) ((κ e).1.2.2 a) ((κ e).1.2.2 b) ((κ e).1.2.2 c) ((κ e).1.2.2 d) - 1‖ → Tr u g (κ e) O a b c d := by
    intro O a b c d l s t h h'
    have x := (H O l).2.2.2 (κ e)
    have s' := cusp_triple_map_cuspidalAut H l (κ e) s
    have t' := cusp_triple_map_cuspidalAut H l (κ e) t
    have := ug O a b c d e g _ _ _ l s t pa rfl rfl rfl h h' (tp O a b c d e g _ l s t pa rfl (st O a b c d l s t h) (st _ _ _ _ _ x.1 s' t' h')) 0
    rw [Tr, (x.2 a b).2.2] at this
    rw [Tr, ← A.root _ _ _ _ _ (0 + 1) x.1 s' t', ← A.root _ _ _ _ _ (0 + 1) l s t, this, map_pow]
  intro O a b c d l s t
  have x := (H O l).2.2.2 (κ e)
  have s' := cusp_triple_map_cuspidalAut H l (κ e) s
  have t' := cusp_triple_map_cuspidalAut H l (κ e) t
  by_cases h : SameCuspClass O d c
  · rw [Tr, crossRatio_eq_one_of_sameCuspClass A l s h, crossRatio_eq_one_of_sameCuspClass A x.1 s' ((x.2 _ _).1.2 h), map_one]
  exact eq_map_of_agree_on_three_pairings g (crossRatio_other_pairings A l s t h) (crossRatio_other_pairings A x.1 s' t' (mt (x.2 _ _).1.1 h)) (go O a b c d l s t)
    (go O a c b d l ⟨mt SameCuspClass.symm s.2.1, mt SameCuspClass.symm s.1, mt SameCuspClass.symm s.2.2⟩ ⟨mt SameCuspClass.symm s.2.1, t.2.1, h⟩) (go O c b a d l ⟨s.2.2, mt SameCuspClass.symm s.2.1, s.1⟩ ⟨s.2.2, h, t.2.2⟩)
end ProPGrothendieck.AbsoluteGenusZero
