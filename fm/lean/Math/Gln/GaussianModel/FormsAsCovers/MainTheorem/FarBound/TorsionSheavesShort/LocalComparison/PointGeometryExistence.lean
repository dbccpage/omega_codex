import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.HalfBallGeometry
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.BaseSurface
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.PrimeAndHalfBalls
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.Prime.FinitePointPath
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.Majorant.Flat

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Short
open Filter Main

variable {G : Given} {C : Choices G}

variable (C) in
abbrev IsLargeOrder : Prop := Boxes.IsLargeOrder C.o (Wild.Base.chain C.T C.target.square.full) ∧ Boxes.BoundsNodes G.n C.o

variable (G) in
theorem eventually_isGauged : ∀ᶠ C in Main.choices G, IsLargeOrder C := eventually_choices.2 fun X => .of_forall fun _ =>
  ((Boxes.eventually_gauged (Wild.Base.isChains X.T X.target.square.full)).and (Boxes.eventually_bounds X.T.bases.two X.T.bases.K')).mono fun _ h => .of_forall fun _ =>
    .of_forall fun _ _ => .of_forall fun _ => .of_forall fun _ => .of_forall fun _ _ _ => .of_forall fun _ => .of_forall fun _ _ _ => ⟨h.1, h.2.nodes⟩

variable (C) in
abbrev Trail (s : ℝ) (inner : Exact.Positions C.T.P C.k → ℝ) :=
  Boxes.Trail (goodPrime C.classes) (C.pr · |>.det) (fun p : C.chained.Place => p.1) (C.classes.V ∘ Exact.place C.k (-s)) (inner ∘ Exact.place C.k (-s))

abbrev Trail.far {s inner} (t : Trail C s inner) : C.T.P → ℝ := t.core (C.pr · |>.det) true

abbrev Trail.IsTamed {s inner} (t : Trail C s inner) : Prop := Boxes.IsTamed C.T.bases.K' (C.pr · |>.det) {p | 0 < t.far p}

variable (gauged : IsLargeOrder C) (s : ℝ)
include gauged

theorem exists_ballTrail {l} (deep : 0 < l) (i) : letI B := ((lenses C.classes).balls l).ball i; ∃ t : Trail C s B.core, t.IsTamed ∧ t.far = B.wide ∘ Exact.place C.k (-s) ∧
    ∀ j p, 0 < B.wide (Exact.place C.k (-s) p) → (∀ i, 0 < (C.pr p).det.val (t.u j i)) → ‖Exact.graphOf C.T.bases.K' (Exact.scale (-s) (C.pr p)).det - B.β‖ ≤ 1 / (j + 1) := by
  obtain ⟨L, h⟩ := (lenses C.classes).lens l i
  obtain ⟨t, core, narrow⟩ := Boxes.exists_trail (goodPrime C.classes) C.T.bases.hi C.T.bases.two C.classes.outer C.classes.bell
    (fun _ ne => (C.classes.bell.near ne).trans (by linarith [C.classes.small.2])) C.classes.family.dets (fun _ f p m i => zp_eq_zero_of_not_mem_asIdeal f p ((goodPrime_spec _).2 m i))
    (C.pr · |>.det_fixed) (Exact.place C.k (-s)) (Exact.shrink _ (-s)) (fun _ => rfl) (Boxes.isQuaternion_scale C.T.bases.hi C.T.bases.two _ <| C.pr ·)
    (ι := fun p : C.chained.Place => p.1) (Wild.Base.isChains C.T C.target.square.full) gauged.1 deep h
  refine ⟨t, ?_, core, narrow⟩
  rw [Trail.IsTamed, Trail.far, core]
  exact Boxes.isTamed_ball C.T.bases.hi C.T.bases.two C.T.bases.rot' C.classes.outer (C.classes.bell.smooth.of_le (by simp))
    (fun _ ne => (C.classes.bell.near ne).trans (by linarith [C.classes.small.2])) C.classes.bell.le (ρ := Exact.place C.k (-s)) (Exact.shrink _ (-s)).1 (fun _ => rfl) h

theorem Site.exists_trail (x : Site C.classes) : ∃ t : Trail C s x.core, t.IsTamed ∧
    (∀ p, 0 < t.far p → Graph.IsFinite (C.pr p).det ∧ t.far p ≤ C.classes.V (Exact.place C.k (-s) p)) ∧ ∃ k : ℕ, x.core ∘ Exact.place C.k (-s) ≤ k • t.far⁺ :=
  (Boxes.exists_primeTrail (goodPrime C.classes) C.T.bases.hi C.T.bases.two C.classes.outer C.classes.bell gauged.2 (C.pr · |>.det_fixed) (Exact.place C.k (-s)) (Exact.shrink _ (-s))
    (fun _ => rfl) (Boxes.isQuaternion_scale C.T.bases.hi C.T.bases.two _ <| C.pr ·) (ι := fun p : C.chained.Place => p.1) (Wild.Base.isChains C.T C.target.square.full) gauged.1
    x.ne x.divides (Rat.cast_pos.2 x.pos)).imp fun _ h => ⟨h.2.2 _, h.1, h.2.1⟩

end FormsAsCovers.Summit.Far.Short
