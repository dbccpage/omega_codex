import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.RingAction

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.M
open Filter MvPolynomial Classical

theorem image_tx_eq_univ_of_line_invariant {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {d : ℕ} {t : Fin d → Ω} (h6 : ∀ (x : RationalPoints₂ k t) i, ∃ P, LiesOverLine P i ∧ x ∈ IdealZeroLocus P)
    (h7 : ∀ (P : Ideal (CoordinateIntegralClosure k t)) i, LiesOverLine P i → ∀ a, ∃ x ∈ IdealZeroLocus P, tx x i = a) {R : RationalPoints₂ k t → Prop}
    (hl : ∀ P i, LiesOverLine P i → ∀ x ∈ IdealZeroLocus P, ∀ y ∈ IdealZeroLocus P, R x → R y) {x : RationalPoints₂ k t} (hx : R x) : tx '' {x | R x} = Set.univ := by
  refine Set.eq_univ_of_forall fun y => ?_
  have : ∀ A : Finset (Fin d), ∃ z, R z ∧ ∀ i ∈ A, tx z i = y i := fun A => by
    induction A using Finset.induction_on with
    | empty => exact ⟨x, hx, by simp⟩
    | insert i A n ih =>
      obtain ⟨z, r, e⟩ := ih
      obtain ⟨P, l, o⟩ := h6 z i
      obtain ⟨w, o', e'⟩ := h7 P i l (y i)
      refine ⟨w, hl P i l z o w o' r, fun j hj => ?_⟩
      rcases Finset.mem_insert.1 hj with rfl | hA
      · exact e'
      · rw [act_on l o' o (fun q => n (q ▸ hA)), e j hA]
  obtain ⟨z, r, e⟩ := this Finset.univ
  exact ⟨z, r, funext fun i => e i (Finset.mem_univ i)⟩

theorem spr_of_sml_pts_algebraicOnLines : SmallSetProperties → RationalPointProperties → AlgebraicOfAlgebraicOnLines → PointConnectedness := fun hS hP hR k _ _ _ _ d Ω _ _ _ t tb R S hs hl x y hx => by
  obtain ⟨s1, s2, s3, s4, -⟩ := hS k d
  obtain ⟨-, -, -, p4, -, p6, p7⟩ := hP k d Ω t tb
  by_contra hy
  have u1 := image_tx_eq_univ_of_line_invariant p6 p7 hl hx
  have u2 := image_tx_eq_univ_of_line_invariant (R := fun z => ¬ R z) p6 p7 (fun P i l x o y o' n r => n (hl P i l y o' x o r)) hy
  obtain ⟨m, v, hv⟩ := hR k d Ω t tb Unit (fun z => if R z then ⊤ else ⊥) S
    (fun s a b x y m => by
      have : R x ↔ R y := ⟨hs s a b x y m, hs s.symm (fun z hz => act_symm s (a z hz)) (fun i => act_symm s (b i)) y x (act_inv m)⟩
      simp only [this])
    (fun P i l => by
      by_cases c : ∃ z ∈ IdealZeroLocus P, R z
      · obtain ⟨z, o, r⟩ := c
        refine ⟨1, fun _ _ => 1, .of_forall fun a w o' _ => ?_⟩
        rw [if_pos (hl P i l z o w o' r), eq_comm, eq_top_iff]
        intro u _
        have : u = u () • fun _ => w 1 := funext fun _ => by simp
        rw [this]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
      · refine ⟨0, fun _ _ => 1, .of_forall fun a w o' _ => ?_⟩
        rw [if_neg fun r => c ⟨w, o', r⟩, sp, Set.range_eq_empty, Submodule.span_empty])
  by_cases c : ∀ a, v a () = 0
  · refine s1 (s2 _ _ ?_ hv)
    rw [← u1]
    refine Set.image_mono fun z (r : R z) (e : _ = _) => ?_
    rw [if_pos r] at e
    have : sp v z = ⊥ := Submodule.span_eq_bot.2 (by rintro _ ⟨a, rfl⟩; funext i; simp [c])
    exact top_ne_bot (e.trans this)
  · obtain ⟨a, n⟩ := not_forall.1 c
    obtain ⟨f, f0, hf⟩ := p4 _ n
    refine s1 (s2 _ _ ?_ (s3 Bool (fun b => cond b _ _) (Bool.forall_bool.2 ⟨hv, s4 f f0⟩)))
    rw [← u2]
    rintro _ ⟨z, r, rfl⟩
    by_cases e : (if R z then ⊤ else ⊥) = sp v z
    · rw [if_neg r] at e
      exact Set.mem_iUnion.2 ⟨true, hf z (congrFun (Submodule.span_eq_bot.1 e.symm _ ⟨a, rfl⟩) ())⟩
    · exact Set.mem_iUnion.2 ⟨false, z, e, rfl⟩
end ProPGrothendieck.SurfaceActionLimitTower.M
