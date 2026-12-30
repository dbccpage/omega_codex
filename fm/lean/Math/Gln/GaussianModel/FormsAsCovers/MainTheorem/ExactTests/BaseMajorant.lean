import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Basic
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Line.BaseDivisors

namespace FormsAsCovers.Summit.Exact
open Grand Grand.Limit Filter FormsAsCovers.Infinity
open FormsAsCovers.Graph (IsChains)
open FormsAsCovers.Infinity.True (IsBasic Ground pull)
open Limit.Build (HasOrder maj)
variable {n o : ℕ} {X Q : Type} [Divisors X] [Divisors Q] {c : X → Chain n} {υ u : X → ℝ} {ρ : Q → X}

variable (c υ o u) in
structure IsBase : Prop where
  basic : IsBasic c υ u
  le : ∃ M, ∀ p, ∀ m ≥ 0, (∀ f : Test (Fin n) ℝ, |(c p).G f| ≤ f.gauge o * m) → |u p| ≤ M * (m + |υ p|)

theorem Pulls.basic (h : Pulls ρ) (b : IsBasic c υ u) : IsBasic (c ∘ ρ) (υ ∘ ρ) (u ∘ ρ) := by
  induction b with
  | unit f => exact .unit f
  | line t => exact .line t
  | add _ _ a b => exact a.add b
  | smul p _ a => exact a.smul p
  | sup _ _ a b => exact a.sup b
  | limit v _ near b => exact .of_limit (fun ε p => ⟨_, b ε p, fun _ => near ε p _⟩) h.size.choose_spec.2

theorem IsBase.pull (b : IsBase o c υ u) (h : Pulls ρ) : IsBase o (c ∘ ρ) (υ ∘ ρ) (u ∘ ρ) := ⟨h.basic b.1, b.2.imp fun _ l _ => l _⟩

theorem IsBase.smul (b : IsBase o c υ u) {t : ℝ} (p : 0 ≤ t) : IsBase o c υ (t • u) :=
  let ⟨M, l⟩ := b.2; ⟨b.1.smul p, |t| * M, fun p m a k => by grw [Pi.smul_apply, smul_eq_mul, abs_mul, l p m a k, mul_assoc]⟩

theorem IsBase.add {v} (a : IsBase o c υ u) (b : IsBase o c υ v) : IsBase o c υ (u + v) :=
  let ⟨M, x⟩ := a.2; let ⟨N, y⟩ := b.2; ⟨a.1.add b.1, M + N, fun p m a k => by grw [Pi.add_apply, abs_add_le, x p m a k, y p m a k, add_mul]⟩

variable [HasField n]

theorem exists_least (k : IsChains c) (o : ℕ) : ∃ m, IsBasic c υ m ∧ 0 ≤ m ∧ (∀ p, ∀ x ≥ 0, (∀ f : Test (Fin n) ℝ, |(c p).G f| ≤ f.gauge o * x) → m p ≤ x) ∧
    ∃ l, ∃ C > 0, ∀ (f : Test (Fin n) ℝ) p, |(c p).G f| ≤ C * f.gauge l * m p := by
  obtain ⟨j, C, bound⟩ := k.bound
  have low {p j l x} (le : j ≤ l) (px : 0 ≤ x) (h : ∀ f : Test (Fin n) ℝ, |(c p).G f| ≤ f.gauge j * x) : HasOrder l (c p) ∧ maj l (c p) ≤ x := Build.hasOrder_and_majorant_le fun φ s =>
    (le_of_abs_le (h φ.val)).trans (mul_le_of_le_one_left px ((φ.val.gauge_mono le).trans ((Build.gauge_le_size l φ).trans s)))
  have order p := low (p := p) (j.le_add_right o) (mul_nonneg (abs_nonneg C) (majorant_pos p).le) fun f => by
    have := majorant_pos p; have : 0 ≤ f.gauge j := Test.gauge_nonneg ..
    grw [bound, ← le_abs_self C]; linarith
  obtain ⟨l, le, approx⟩ := Build.exists_approx n (j + o)
  obtain ⟨s, B, pB, exp⟩ := Build.exists_exponent (HasField.pos n).ne' l
  refine ⟨fun p => maj l (c p), .of_limit (fun ε e => ?_) (order · |>.2), fun p => ((order p).1.mono le).1.nonneg, fun p x px h => (low (by omega) px h).2, s, B, pB, fun f p => ?_⟩
  · obtain ⟨Δ, a, b⟩ := approx ε e
    exact ⟨_, .polytope a, fun p => b _ (order p).1⟩
  obtain ⟨ψ, a, e⟩ := exp f
  rw [e, mul_comm B]; exact ((order p).1.mono le).1.abs_le a

theorem exists_ground (k : IsChains c) (l : υ ∈ units X) (o : ℕ) : ∃ (_ : Divisors (Ground X)) (S : Set X), True.Pulls (Q := Ground X) S id ∧ IsChains (P := Ground X) c ∧
    υ ∈ units (Ground X) ∧ (∀ p ∉ S, υ p = 0 ∧ ∀ f, (c p).G f = 0) ∧ ∀ u : Ground X → ℝ, IsConvex u → IsBase o c υ (pull (Q := Ground X) S id u) := by
  classical
  obtain ⟨m₀, b₀, n₀, least, j, C, pC, bound⟩ := exists_least (υ := υ) k o
  replace n₀ (p) : 0 ≤ m₀ p := n₀ p
  obtain ⟨m, em⟩ : ∃ m : X → ℝ, ∀ p, m p = m₀ p + |υ p| := ⟨_, fun _ => rfl⟩
  have basic : IsBasic c υ m := (b₀.add ((IsBasic.line 1).sup (.line (-1)))).congr (by simp [em, abs_eq_max_neg])
  obtain ⟨M, le⟩ := Divisors.exists_le (basic.convex k l)
  let S := {p | m p ≠ 0}
  let w p := if m p = 0 then 1 else m p
  have nn p : 0 ≤ m p := by have := n₀ p; rw [em]; positivity
  have big p : m p ≤ w p := by simp only [w]; split_ifs <;> linarith
  have zero p (h : m p = 0) : υ p = 0 ∧ ∀ f, (c p).G f = 0 := by
    obtain ⟨a, b⟩ := (add_eq_zero_iff_of_nonneg (n₀ p) (abs_nonneg _)).1 ((em p).symm.trans h)
    exact ⟨abs_eq_zero.1 b, fun f => by simpa [a] using bound f p⟩
  have ind (u : X → ℝ) p : S.indicator u p = if m p = 0 then 0 else u p := by simp [Set.indicator_apply, S]
  let cone : Set (X → ℝ) := {u | IsBasic c υ (S.indicator u) ∧ ∃ M, ∀ p, |u p| ≤ M * w p}
  have add {u v} : u ∈ cone → v ∈ cone → u + v ∈ cone := fun ⟨a, M, b⟩ ⟨a', M', b'⟩ =>
    ⟨Set.indicator_add' S u v ▸ a.add a', M + M', fun p => (abs_add_le (u p) (v p)).trans (by linarith [b p, b' p])⟩
  have smul {u} {t : ℝ} (z : 0 ≤ t) : u ∈ cone → t • u ∈ cone := fun ⟨a, M, b⟩ =>
    ⟨(a.smul z).congr (by simp [ind]), t * M, fun p => by simpa [abs_of_nonneg z, mul_assoc] using mul_le_mul_of_nonneg_left (b p) z⟩
  have green f p : |(c p).G f| ≤ C * f.gauge j * w p := by have : 0 ≤ f.gauge j := Test.gauge_nonneg ..; grw [bound, ← big p, em p]; grw [← abs_nonneg, add_zero]
  have mem f (t : ℝ) : (fun p => (c p).G f) + t • υ ∈ cone := add ⟨(IsBasic.unit f).congr (by simp +contextual [ind, zero]), _, green f⟩
    ⟨(IsBasic.line t).congr (by simp +contextual [ind, zero]), |t|, fun p => by grw [← big p, em p, ← n₀ p]; simp⟩
  let Λ : Test (Fin n) ℝ × ℝ →ₗ[ℝ] X → ℝ := (LinearMap.pi fun p => (c p).G).coprod (.toSpanSingleton ℝ _ υ)
  let I : Divisors X := {
    majorant := w
    units := LinearMap.range Λ
    cone := cone
    nonempty := Divisors.nonempty X
    majorant_pos p := by simp only [w]; split_ifs with h; exacts [one_pos, (nn p).lt_of_ne' h]
    majorant_mem := ⟨basic.congr fun p => by simp only [ind, w]; split_ifs with h; exacts [h.symm, rfl], 1, fun p => by simp [abs_of_nonneg ((nn p).trans (big p))]⟩
    unit_mem := by rintro _ ⟨x, rfl⟩; exact mem x.1 x.2
    exists_le := And.right
    add_mem := add
    smul_mem := smul
    sup_mem := fun {u v} ⟨a, M, b⟩ ⟨a', M', b'⟩ => ⟨(a.sup a').congr fun p => by simp only [ind, Pi.sup_apply]; split_ifs <;> simp,
      M + M', fun p => abs_max_le_max_abs_abs.trans ((max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _)).trans (by linarith [b p, b' p]))⟩
    limit_mem := fun {u} h => ⟨.of_limit (m := m) (fun ε e => let ⟨v, a, b⟩ := h ε e; ⟨_, a.1, fun p => by
        have := b p; simp only [ind, w] at this ⊢; split_ifs at this ⊢ with z; exacts [by simp [z], this]⟩) (le_of_abs_le <| le ·),
      let ⟨v, ⟨_, M, b⟩, e⟩ := h 1 one_pos; ⟨M + 1, fun p => by linarith [b p, e p, abs_sub_abs_le_abs_sub (u p) (v p)]⟩⟩ }
  rename_i old _
  exact ⟨I, S, fun u h => @IsBasic.convex _ _ old _ _ _ _ h.1 k l, @IsChains.mk _ _ X I c (@IsChains.fixed _ _ _ old _ k) (fun f => ⟨(f, 0), by ext; simp [Λ]⟩) ⟨j, C, green⟩,
    (⟨(0, 1), by simp [Λ]⟩ : υ ∈ LinearMap.range Λ), fun p h => zero p (not_not.1 h), fun u ⟨a, M, b⟩ => @IsBase.mk _ _ _ old _ _ _ a ⟨|M|, fun p x px g => by
      refine (congrArg _ (ind u p)).trans_le ?_
      split_ifs with z
      · rw [abs_zero]; positivity
      refine (b p).trans ?_
      have := nn p
      simp only [w, z, ↓reduceIte]; grw [← least p x px g, ← em, ← le_abs_self]⟩⟩

theorem exists_base (k : IsChains c) (l : υ ∈ units X) (o : ℕ) : ∃ (Q : Type) (_ : Divisors Q) (S : Set X) (φ : X → Q) (c' : _) (υ' : _), True.Pulls S φ ∧ IsChains c' ∧ υ' ∈ units Q ∧
    (∀ p, c' (φ p) = c p ∧ υ' (φ p) = υ p) ∧ (∀ p ∉ S, υ p = 0 ∧ ∀ f, (c p).G f = 0) ∧ ∀ u : Q → ℝ, IsConvex u → IsBase o c υ (pull S φ u) :=
  let ⟨I, S, a, b, d, e⟩ := exists_ground k l o; ⟨_, I, S, _, _, _, a, b, d, fun _ => ⟨rfl, rfl⟩, e⟩

end FormsAsCovers.Summit.Exact
