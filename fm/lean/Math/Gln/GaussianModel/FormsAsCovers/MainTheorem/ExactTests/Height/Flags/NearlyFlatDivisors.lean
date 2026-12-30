import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Height.Flags.EntryExitTimes
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.GroupContinuity.Tubes

namespace FormsAsCovers.Summit.Height
open Grand Grand.Limit Grand.Entry FormsAsCovers.Tests.Flat FormsAsCovers.Tube Set Filter Topology Real FormsAsCovers.Infinity FormsAsCovers.Infinity.Deep FormsAsCovers.Infinity.Patch FormsAsCovers.Summit.Exact.Timed
variable {n : ℕ} {c : Chain n} {ε E E' : ℝ} {g g' : Label n} {A B A' B' : (Fin n → ℤ) → ℝ}

theorem sharp_eq (h : Sits c ε g A B E) (z : c.z = 0) : A = age (seen c g) ∧ B = age (seen c g).mirror := by
  obtain _ | h := h
  exacts [⟨rfl, rfl⟩, absurd z h.1.z_pos.ne']

theorem blurred_eq (h : Sits c ε g A B E) {b} (patch : InPatch c ε b) (small : n * ε ≤ 5⁻¹) :
    g = labelOf b ∧ E = c.z * -log (rho b) ∧ ∀ l, B l = c.z * -log (√(dualQuad b (int l)) / √b.q'.trace) := by
  obtain ⟨z, -, -⟩ | h := h
  · exact absurd z patch.1.z_pos.ne'
  · simp [h.unique patch small]

variable (c ε g E) in
structure AreTimes (t l : Fin n → ℤ) (a b C Y X Y' X' : ℝ) : Prop where
  left : |Y' + Y| * E ≤ C * c.z ^ 2
  right : b ≤ 2 * E → |X' + X| * E ≤ C * c.z ^ 2
  finite {ξ} : c.z = 0 → Starts c g ξ → Y = ξ - a ∧ min (-ξ - E - X) (3 * E) = min b (3 * E)
  entry {x} : InPatch c ε x → |Y - c.z * (log √(x.quad (int t)) + lag)| * E ≤ C * c.z ^ 2
  exit {x} : InPatch c ε x → 0 < dualQuad x (int l) ∧ (b ≤ 2 * E → |X - c.z * (log √(dualQuad x (int l)) + lag)| * E ≤ C * c.z ^ 2) ∧
    (2 * E ≤ b → X ≤ c.z * log √x.q'.trace - 2 * E + C * c.z)

set_option maxHeartbeats 600000 in
theorem exists_times {P : Type} [Divisors P] {c : P → Chain n} (U : IsUnits c) {t l : Fin n → ℤ} (ht : t ≠ 0) (hl : l ≠ 0) : ∀ᶠ ε in 𝓝[>] 0, ∃ Y X Y' X' : P → ℝ,
    (IsConvex Y ∧ IsConvex X ∧ IsConvex Y' ∧ IsConvex X') ∧ ∀ᶠ C in atTop, ∀ {p g A B E}, Sits (c p) ε g A B E → AreTimes (c p) ε E g t l (A t) (B l) C (Y p) (X p) (Y' p) (X' p) := by
  have co : ∀ᶠ g : Label n in 𝓝 std, ∃ w > 0, w ≤ 8⁻¹ ∧ 0 < coef w g l := let ⟨w, a, b, _, _, m, _, e⟩ := exists_coef l; mem_of_superset m fun g k => ⟨w, a, b, (e g k).1⟩
  obtain ⟨M, pM, ages⟩ := exists_ages n (max ‖int t‖ ‖int l‖)
  filter_upwards [Exact.Timed.exists_sized (k := 1) U (fun _ => ht) fun _ => hl, eventually_fine (n := n), eventually_near co, eventually_small n (r := 5⁻¹), Pole.eventually_unique U]
    with ε sized fine co small unique
  let Z := {p | ∃ g A B E, Sits (c p) ε g A B E}
  choose! g A B E sits using fun p (m : p ∈ Z) => m
  obtain ⟨θ, Y, X, C, h, time, size, K, pK, near⟩ := sized Z g A B E sits
  obtain ⟨⟨Y', cY, C₁, p₁, left⟩, X', cX, C₂, p₂, right⟩ := And.intro (h.left 0) (h.right 0)
  refine ⟨Y 0, X 0, Y', X', ⟨(h.convex 0).1, (h.convex 0).2, cY, cX⟩, ?_⟩
  filter_upwards [eventually_ge_atTop (C₁ * C), eventually_ge_atTop (C₂ * C), eventually_ge_atTop (K * C + M), eventually_ge_atTop (3 * C)] with L l₁ l₂ l₃ l₄ p g' A' B' E' s
  have m : p ∈ Z := ⟨_, _, _, _, s⟩
  obtain ⟨rfl, rfl⟩ := unique (sits p m) s
  have eB : B' l = B p l := by
    obtain z | z := (c p).z_nonneg.eq_or_lt'
    · rw [(sharp_eq s z).2, (sharp_eq (sits p m) z).2]
    generalize g p = g, E p = E at s
    obtain ⟨e, -, -⟩ | patch := s
    exacts [absurd e z.ne', ((blurred_eq (sits p m) patch small).2.2 l).symm]
  obtain ⟨pE, tiny⟩ := h.small m
  obtain ⟨τ, mid⟩ := h.near m
  obtain ⟨-, -, enter, leave⟩ := mid 0
  have blur {b} (patch : InPatch (c p) ε b) := ages (τ := E p / 2 + (c p).z * log √b.q.trace) patch.1 (fine (dist_labelOf patch))
    (pos_of_mul_pos_right ((blurred_eq s patch small).2.1 ▸ pE) (c p).z_nonneg).le (by rw [(blurred_eq s patch small).2.1])
  have sum {b} (patch : InPatch (c p) ε b) {x y v : ℝ} (a : |x| ≤ K * |θ p|) (b' : |y| * -log (rho b) ≤ M * (c p).z) (le : |v| ≤ |x| + |y|) : |v| * E p ≤ L * (c p).z ^ 2 := by
    have := (c p).z_nonneg
    grw [le, a, add_mul, mul_assoc, tiny, (blurred_eq s patch small).2.1, mul_left_comm |y|, b', ← l₃]; apply le_of_eq; ring
  rw [eB]
  refine ⟨by grw [← sub_neg_eq_add, left p m, mul_assoc, tiny, ← l₁, mul_assoc], fun le => by grw [← sub_neg_eq_add, right p ⟨m, le⟩, mul_assoc, tiny, ← l₂, mul_assoc],
    fun {ξ} z start => ?_, fun patch => sum patch (near p m _ patch 0).1 (blur patch t ht (le_max_left ..)).1 (abs_sub_le ..), fun {b} patch => ?_⟩
  · have eq := (start t ht).symm.trans (starts_of_eq (a := Y 0 p + A p t) (sits_sharp s z).1 (fine s.dist_le) ht (by rw [← time p m z 0, (sharp_eq (sits p m) z).1]; ring) t ht)
    simp only [z, mul_zero, abs_nonpos_iff] at enter leave
    rw [(sharp_eq s z).1, ← (sharp_eq (sits p m) z).1]
    clear * - eq enter leave pE; grind
  obtain ⟨w, hw, narrow, co⟩ := co (dist_labelOf patch)
  have pos : 0 < dualQuad b (int l) := by simpa [blur_of_blurred patch.1, dualQuad] using blur_pos patch.1 ⟨hw, narrow, fine (dist_labelOf patch)⟩ hl co 0
  obtain ⟨-, eE, eB⟩ := blurred_eq (sits p m) patch small
  refine ⟨pos, fun le => sum patch ((near p m _ patch 0).2 le) ((blur patch l hl (le_max_right ..)).2 pos (le_of_mul_le_mul_left (by linarith [eB l]) patch.1.z_pos))
    (le_of_eq_of_le (by ring_nf) (abs_sub ..)), fun le => ?_⟩
  obtain ⟨z, z'⟩ := mul_ne_zero_iff.1 (rho_pos patch.1).ne'
  rw [rho, log_mul z z'] at eE
  linarith [mul_le_mul_of_nonneg_right l₄ (c p).z_nonneg, abs_le.1 enter, abs_le.1 leave, abs_le.1 (size p m b patch 0), min_le_left (-X 0 p - τ) (4 * E p), show 5 / 2 * E p ≤ min (E p / 2 + B p l) (4 * E p) from le_min (by linarith) (by linarith)]

end FormsAsCovers.Summit.Height
