import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.MiddleLevels
import Gln.GaussianModel.FormsAsCovers.MainTheorem.MainTheorem.InscribedPolytopes
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.FibreSquare.ChartApproximation

namespace FormsAsCovers.Summit.Far.Short

open Filter Main Fibres Joint
open Grand.Limit (Divisors IsConvex majorant)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {E : P → ℝ} {δ : ℝ}

theorem exists_difference (m : E ∈ (convex P).Div) : ∃ A B, IsConvex A ∧ IsConvex B ∧ ∀ p, E p = A p - B p := by
  induction m using Submodule.span_induction with
  | mem A c => exact ⟨A, 0, c, .zero, by simp⟩
  | zero => exact ⟨0, 0, .zero, .zero, by simp⟩
  | add _ _ _ _ h k =>
    obtain ⟨⟨_, _, a, b, e⟩, _, _, c, d, f⟩ := And.intro h k
    exact ⟨_, _, a.add c, b.add d, fun p => by rw [Pi.add_apply, e, f, sub_add_sub_comm]⟩
  | smul t _ _ h =>
    obtain ⟨_, _, a, b, e⟩ := h
    obtain l | l := le_total 0 t
    · exact ⟨_, _, a.const_mul l, b.const_mul l, fun p => by simp [e, mul_sub]⟩
    · exact ⟨_, _, b.const_mul (neg_nonneg.2 l), a.const_mul (neg_nonneg.2 l), fun p => by simp [e]; ring⟩

theorem exists_concave (inscribes : X.NearlyContainsPolytopes) (m : E ∈ (convex P).Div) (pos : 0 < δ) :
    ∃ s : Finset (P → ℝ), (∀ C ∈ s, IsConvex (-C) ∧ C ≤ E) ∧ ∀ p, ∃ C ∈ s, E p ≤ C p + δ * X.weak p := by
  classical
  obtain ⟨A, B, a, b, e⟩ := exists_difference m
  obtain ⟨n, _, ⟨t, ne, rfl⟩, near⟩ := inscribes a _ (half_pos pos)
  refine ⟨t.image fun φ p => X.val n p φ - (δ / 2 * majorant p + B p), Finset.forall_mem_image.2 fun φ i => ⟨?_, fun p => ?_⟩, fun p => ?_⟩
  · exact (((IsConvex.const_mul Divisors.majorant_mem (half_pos pos).le).add b).add (.of_unit (neg_mem (X.unit n φ)))).congr fun p => by simp; ring
  · linarith [(near p).1, t.le_sup' (X.val n p) i, e p]
  obtain ⟨φ, i, k⟩ := t.exists_mem_eq_sup' ne (X.val n p)
  exact ⟨_, Finset.mem_image_of_mem _ i, by linarith [(near p).2, e p, mul_le_mul_of_nonneg_left (X.le_weak p) pos.le]⟩

theorem weak_level {f : P → P} (h : ∀ p, X.weak (f p) ≤ X.weak p) (p) : X.line.weak (level f p) ≤ X.line.weak p := add_le_add (h p.1) (by simp)

theorem weak_mid (G : Given) : OnFour G fun _ _ _ _ _ X _ mid => X.NearlyContainsPolytopes ∧ ∀ p, X.weak (mid p) ≤ X.weak p := (inscribed G).mono fun C one _ =>
  have two : C.square.NearlyContainsPolytopes := C.atlases.above.over.inscribes one rfl
  have a := weak_level (X := C.total) (f := id) fun _ => le_rfl
  have b := weak_level (weak_level (weak_level (X := C.square) (f := id) fun _ => le_rfl))
  ⟨fun _ => ⟨⟨one.line, a⟩, one.line.line, weak_level a⟩, fun _ => ⟨⟨two.line.line.line, b⟩, two.line.line.line.line, weak_level b⟩⟩

end FormsAsCovers.Summit.Far.Short
