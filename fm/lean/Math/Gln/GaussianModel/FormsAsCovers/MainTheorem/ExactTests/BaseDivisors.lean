import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.BaseMajorant

namespace FormsAsCovers.Summit.Exact
open Grand Grand.Limit Filter FormsAsCovers.Infinity
open FormsAsCovers.Graph (IsChains)
open FormsAsCovers.Infinity.True (IsBasic pull)

variable {n o : ℕ} {X Q : Type} {c : X → Chain n} {υ u v : X → ℝ} {ρ : Q → X}

variable (c υ) in
inductive IsBasePolytope : (X → ℝ) → Prop
  | unit (f : Test (Fin n) ℝ) : IsBasePolytope fun p => (c p).G f
  | line (t : ℝ) : IsBasePolytope (t • υ)
  | add {u v : X → ℝ} : IsBasePolytope u → IsBasePolytope v → IsBasePolytope (u + v)
  | smul {u : X → ℝ} {t : ℝ} : 0 ≤ t → IsBasePolytope u → IsBasePolytope (t • u)
  | sup {u v : X → ℝ} : IsBasePolytope u → IsBasePolytope v → IsBasePolytope (u ⊔ v)

theorem IsBasePolytope.comp (h : IsBasePolytope c υ u) (ρ : Q → X) : IsBasePolytope (c ∘ ρ) (υ ∘ ρ) (u ∘ ρ) :=
  h.rec .unit .line (fun _ _ a b => a.add b) (fun z _ a => a.smul z) fun _ _ a b => a.sup b

theorem IsBasePolytope.eq_zero (h : IsBasePolytope c υ u) {p} (z : υ p = 0 ∧ ∀ f, (c p).G f = 0) : u p = 0 := by induction h <;> simp [*]

variable [Divisors X] [Divisors Q]

theorem exists_basePolytope (h : IsBasic c υ u) : ∀ ε > 0, ∃ v, IsBasePolytope c υ v ∧ ∀ p, |u p - v p| ≤ ε * majorant p := by
  have pos {ε : ℝ} (z : 0 < ε) (p : X) := (mul_pos z (majorant_pos p)).le
  induction h with intro ε z
  | unit f => exact ⟨_, .unit f, by simpa using pos z⟩
  | line t => exact ⟨_, .line t, by simpa using pos z⟩
  | add _ _ a b =>
    obtain ⟨⟨_, a, x⟩, _, b, y⟩ := And.intro (a _ (half_pos z)) (b _ (half_pos z))
    exact ⟨_, a.add b, fun p => by dsimp; grw [add_sub_add_comm, abs_add_le, x, y]; linarith⟩
  | @smul _ t k _ a =>
    obtain ⟨δ, q, small⟩ := exists_pos_mul_lt z |t|
    obtain ⟨_, a, x⟩ := a δ q
    exact ⟨_, a.smul k, fun p => by have := majorant_pos p; dsimp; grw [← mul_sub, abs_mul, x, ← mul_assoc, small]⟩
  | sup _ _ a b =>
    obtain ⟨⟨_, a, x⟩, _, b, y⟩ := And.intro (a _ z) (b _ z)
    exact ⟨_, a.sup b, fun p => (abs_max_sub_max_le_max ..).trans (max_le (x p) (y p))⟩
  | limit w _ near a =>
    exact (a _ (half_pos z) _ (half_pos z)).imp fun _ => .imp_right fun x p => (abs_sub_le _ (w (ε / 2) p) _).trans (by linarith [x p, near _ (half_pos z) p])

variable (o c υ u) in
structure IsOwn : Prop extends IsBase o c υ u where
  near : ∀ ε > 0, ∃ v, IsBasePolytope c υ v ∧ ∀ p, ∀ m ≥ 0, (∀ f : Test (Fin n) ℝ, |(c p).G f| ≤ f.gauge o * m) → |u p - v p| ≤ ε * (m + |υ p|)

theorem IsOwn.pull (b : IsOwn o c υ u) (h : Pulls ρ) : IsOwn o (c ∘ ρ) (υ ∘ ρ) (u ∘ ρ) :=
  ⟨b.1.pull h, fun ε z => let ⟨_, a, l⟩ := b.2 ε z; ⟨_, a.comp ρ, fun _ => l _⟩⟩

theorem IsOwn.smul (b : IsOwn o c υ u) {t : ℝ} (k : 0 ≤ t) : IsOwn o c υ (t • u) := ⟨b.1.smul k, fun ε z => by
  obtain ⟨δ, q, small⟩ := exists_pos_mul_lt z |t|
  obtain ⟨_, a, x⟩ := b.2 δ q
  exact ⟨_, a.smul k, fun p m m0 l => by dsimp; grw [← mul_sub, abs_mul, x p m m0 l, ← mul_assoc, small]⟩⟩

theorem IsOwn.add (a : IsOwn o c υ u) (b : IsOwn o c υ v) : IsOwn o c υ (u + v) := ⟨a.1.add b.1, fun ε z => by
  obtain ⟨⟨_, a, x⟩, _, b, y⟩ := And.intro (a.2 _ (half_pos z)) (b.2 _ (half_pos z))
  exact ⟨_, a.add b, fun p m m0 l => by dsimp; grw [add_sub_add_comm, abs_add_le, x p m m0 l, y p m m0 l]; linarith⟩⟩

theorem exists_isOwn_pull [HasField n] (k : IsChains c) (l : υ ∈ units X) (o : ℕ) : ∃ (Q : Type) (_ : Divisors Q) (S : Set X) (φ : X → Q) (c' : _) (υ' : _), True.Pulls S φ ∧ IsChains c' ∧
    υ' ∈ units Q ∧ (∀ p, c' (φ p) = c p ∧ υ' (φ p) = υ p) ∧ (∀ p ∉ S, υ p = 0 ∧ ∀ f, (c p).G f = 0) ∧ ∀ u : Q → ℝ, IsConvex u → IsOwn o c υ (pull S φ u) := by
  obtain ⟨Q, _, S, φ, c', υ', pulls, k', l', same, zero, base⟩ := exists_base k l o
  obtain ⟨R, _, T, ψ, c'', υ'', pulls', k'', l'', same', zero', base'⟩ := exists_base k' l' o
  have eq (u : R → ℝ) : pull (S ∩ φ ⁻¹' T) (ψ ∘ φ) u = pull S φ (pull T ψ u) := by ext p; by_cases a : p ∈ S <;> by_cases b : φ p ∈ T <;> simp [True.pull, a, b]
  have built {v} (h : IsBasePolytope c' υ' v) : IsBasePolytope c υ (pull S φ v) := by
    replace h := h.comp φ
    rw [show c' ∘ φ = c from funext (same · |>.1), show υ' ∘ φ = υ from funext (same · |>.2)] at h
    exact (congrArg (IsBasePolytope c υ) (funext fun p => Set.indicator_apply_eq_self.2 fun m => h.eq_zero (zero p m))).mpr h
  refine ⟨R, ‹_›, S ∩ φ ⁻¹' T, ψ ∘ φ, c'', υ'', fun u h => eq u ▸ pulls _ (pulls' _ h), k'', l'', fun p => by simp [same', same],
    fun p m => (not_and_or.1 m).elim (zero p) fun m => by simpa only [same] using zero' _ m, fun u h => eq u ▸ ?_⟩
  have near (ε) (z : ε > 0) : ∃ v, IsBasePolytope c υ v ∧ ∀ p, |pull S φ (pull T ψ u) p - v p| ≤ ε * pull S φ majorant p :=
    let ⟨_, b, l⟩ := exists_basePolytope (base' u h).basic ε z; ⟨_, built b, fun p => by by_cases a : p ∈ S; exacts [by simpa [True.pull, a] using l (φ p), by simp [True.pull, a]]⟩
  obtain ⟨M, le⟩ := (base _ Divisors.majorant_mem).le
  refine ⟨base _ (pulls' _ h), fun ε z => ?_⟩
  obtain ⟨δ, q, small⟩ := exists_pos_mul_lt z M
  exact (near δ q).imp fun _ => .imp_right fun x p m m0 g => by grw [x, le_of_abs_le (le p m m0 g), ← mul_assoc, mul_comm δ, small]

end FormsAsCovers.Summit.Exact
