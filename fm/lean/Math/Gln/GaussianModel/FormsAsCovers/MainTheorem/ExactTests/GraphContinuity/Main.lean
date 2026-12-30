import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.GraphContinuity.PointwiseContinuity
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.GraphContinuity.MapPairs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.GraphContinuity.RoundTubes
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.LeafForms

namespace FormsAsCovers.Summit.Exact
open Filter Topology FormsAsCovers.Infinity FormsAsCovers.Tests FormsAsCovers.Tests.Space Steady
open FormsAsCovers.Infinity.True (wider Sound)
open FormsAsCovers.Infinity.True.Single (IsPart roots)
open FormsAsCovers.Infinity.Norm (Setup poly)
open FormsAsCovers.Near.Copy (whole)
open Grand.Limit (Divisors IsConvex)
open MvPolynomial (rename)
variable {P : Type} [Divisors P] {n m q N : ℕ} [Grand.HasField n] {pr : P → Graph.Pair n} {κ : TheoryConstantsCost} {F : Setup (whole (Up P))} {Z : (whole (Up P)).Convex} {τ V D Z' : Up P → ℝ} {W Q : P → ℝ}
  {π : Near.Arch.Patches (Up P)} {r : Up P → Up P} {Det : Up P → ℂ → ℝ → Prop} {full : Prop} {Ω : Set (P × ℝ)} {R : ℝ} {b : ℂ}

set_option maxHeartbeats 400000 in
theorem Leaf.isSteady (leaf : Leaf (wider F) Z τ V (W ∘ down) π N m r Det full) {Good : Norm.Term (wider F) (m + 1) → Prop} {ζ Δ G} {g : (wider F).coords} (dim : F.C = κ.C)
    (moves : Moves leaf.L N fun x => (pr (down x)).chain) (rounds : Rounds leaf.L π F.H) (ez : F.z = leaf.L.z) (_ : full)
    (sound : Sound q (wider F) Z τ V (W ∘ down) D π κ.K) (built : True.IsBuilt Good Z (W ∘ down) D π ζ) (computes : True.Computes m leaf.A τ V (W ∘ down) D leaf.ω ζ)
    (polys : ∀ j, ζ j ∈ (wider F).polys) (sized : Near.Arch.Sized g R) (ne : b ≠ 0) (parts : ∀ k, ∀ c ∈ roots b, IsPart (leaf.A k) V (leaf.ω k) (Δ k c) c)
    (correct : IsCorrection V leaf.A b Δ G) (deg : haveI := leaf.finite; ∀ j, (ζ j + ∑ k, poly g (G j k)).IsHomogeneous (m + 1 + 1)) (above : IsConvex (Z' - Z.1))
    (base : ∀ x y, (pr (down x)).det = (pr (down y)).det → coord x = coord y → F.z x = F.z y ∧ W (down x) = W (down y) ∧ (F.z * g.1) x = (F.z * g.1) y)
    (dQ : Q ∈ (whole P).Div) (low : ∀ x, 0 < Q (down x) → Q (down x) ≤ F.z x) {E} (dE : E ∈ (whole _).Div) (here : ∀ x, 0 < E x → (F.z * g.1) x = D x)
    (sub : ∀ x ∈ Ω, (Inert.of x ∈ along leaf.A b (‖b‖ / 8) ∧ F.z (.of x) < V (.of x)) ∧ F.z (.of x) ≤ E (.of x)) :
    haveI := leaf.finite
    IsSteady pr Q Ω (fun j => rename (· ∘ Inert.of) (ζ j + ∑ k, poly g (G j k))) (F.H ∘ Inert.of + Z' ∘ Inert.of) κ (m + 1 + 1) := fun ε pε => by
  let := leaf.finite; have := κ.one_le
  have pos : 0 < ε / (κ.K * 2 ^ (m + 1 + 1) * 2) := by positivity
  refine (moves _ (eventually_points (H := 0) leaf.charted leaf.shape sound built computes polys sized parts correct leaf.tubed
    (by rintro k x _ ⟨γ, i, _, _, -, rfl⟩; exact leaf.fixes k γ i x.1) (leaf.atlas · |>.domain) leaf.uniform
    (fun k x i => (((leaf.f k).smooth i.2).continuousAt.comp continuousAt_fst).continuousWithinAt)
    (rounds (F := big (wider F) Z 0) ez (by simp)) ne pos)).mono fun a h mem Y _ ρ σ r s moved C concavity on => ?_
  obtain ⟨h, close, turns⟩ := h mem
  replace turns := turns (ρ := Inert.of ∘ ρ) (σ := Inert.of ∘ σ) (moved · |>.1)
  replace base y := base (.of (σ y)) (.of (ρ y)) (moved y).2.1 (moved y).2.2.1
  obtain ⟨J, close⟩ := eventually_atTop.1 close
  have main (j k : ℕ) := eventually_normNear (F := big (wider F) Z 0) (κ := κ) (R := k + 1) (Q := Q ∘ Prod.fst) dim (by positivity) (Pulls.fst.div dQ) (fun x => low (.of x)) r s
    (base · |>.1) (funext (moved · |>.2.2.2)) (deg (j + J)) (polys_big (add_mem (polys _) (sum_mem fun _ _ => Norm.poly_mem _ _))) pos
    (sup_div ((Pulls.of.comp r).div sound.div.1) ((Pulls.of.comp s).div sound.div.1)) concavity (on · · |>.1) fun U l all B => by
      obtain ⟨i, -, -, level⟩ := True.exists_level (F := wider F) (W := W ∘ down) (U := U.map (Inert.of ∘ ρ)) (l := 0) (L := l) (all.mono fun y h =>
        ⟨by simpa using (F.nonneg _).trans_lt ((sub _ (on y h.1).2.1).1.2.trans_le (sound.depth.1 _)),
          (sound.depth.2 _).trans (max_lt_iff.1 h.2).1.le⟩)
      exact close _ (by omega) B (l := i) (fun k => by simp only [Carries, (leaf.atlas k).labels]; exact ⟨(turns.2 _ · · |>.1), (turns.2 _ · · |>.2)⟩) turns.1 (funext (base · |>.2.2))
        ⟨⟨B.pos, l, all.mono fun _ h => (max_lt_iff.1 h.2).1⟩, level, all.mono fun y h => (sub _ (on y h.1).2.1).1,
          ⟨E, dE, all.mono fun y h => (sub _ (on y h.1).2.1).2, fun x _ _ => here x⟩⟩
        ⟨⟨B.pos_two, l, all.mono fun y h => (max_lt_iff.1 h.2).2.trans_eq (congrArg _ (base y).1.symm)⟩, (eventually_map.1 level).mono fun y h => by
          show _ * F.z (.of (σ y)) < W (down (.of (σ y))) ∧ W (down (.of (σ y))) ≤ _ * F.z (.of (σ y))
          rw [(base y).1, (base y).2.1]; exact h, all.mono fun y h => (sub _ (on y h.1).2.2).1, ⟨E, dE, all.mono fun y h => (sub _ (on y h.1).2.2).2, fun x _ _ => here x⟩⟩
  filter_upwards [eventually_countable_forall.2 fun j => eventually_countable_forall.2 (main j), eventually_nef (Y := whole Y) (r (Pulls.of above)),
    eventually_nef (Y := whole Y) (s (Pulls.of above))] with T main n₁ n₂ fit R one x y
  have more := T.Nef.smul_mem (sub_nonneg.2 (Nat.lt_floor_add_one R).le) T.nef
  refine (eventually_ge_atTop J).mono fun j le c c' χ t near => ?_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' le
  refine (main j ⌊R⌋₊ ⟨fit, by convert add_mem (add_mem x n₁) more using 1; ext; simp; ring, by convert add_mem (add_mem y n₂) more using 1; ext; simp; ring⟩ t near).of_le
    (mul_le_mul_of_nonneg_right ?_ near.nonneg)
  grw [show ⌊R⌋₊ + 1 ≤ 2 * R by linarith [Nat.floor_le (zero_le_one.trans one)], mul_pow]; apply le_of_eq; field_simp; ring

end FormsAsCovers.Summit.Exact
