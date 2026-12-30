import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Defs
import Gln.GaussianModel.FormsAsCovers.SheafTests.GlobalAtlas.LatticeAtlas

noncomputable section
namespace FormsAsCovers.Summit.Fibres
open FormsAsCovers.Tests FormsAsCovers.Tests.Global FormsAsCovers.Tests.Space Finset
open Grand.Limit (Divisors IsConvex majorant majorant_pos)
open FormsAsCovers.Summit.Exact (Pulls)
open FormsAsCovers.Near.Copy (whole)

variable {P Q Λ : Type} [Divisors P] [Divisors Q] [PseudoMetricSpace Λ] {Ω : Set P} {Ω' : Set Q} {k : ℕ}

theorem convex_max {ι : Type} [Fintype ι] {g : ι → P → ℝ} (cv : ∀ i, IsConvex (g i)) {K : Set (ι → ℝ)} (c : IsCompact K) (pos : ∀ a ∈ K, 0 ≤ a) {a : P → ι → ℝ}
    (m : ∀ p, a p ∈ K) (big : ∀ p, ∀ b ∈ K, ∑ i, b i * g i p ≤ ∑ i, a p i * g i p) : IsConvex fun p => ∑ i, a p i * g i p := Divisors.limit_mem fun ε e => by
  choose M size using fun i => Divisors.exists_le (cv i)
  obtain ⟨δ, pδ, lt⟩ := exists_pos_mul_lt e (∑ i, M i)
  obtain ⟨t, sub, net⟩ := c.elim_nhds_subcover (Metric.closedBall · δ) fun _ _ => Metric.closedBall_mem_nhds _ pδ
  choose b mem near using fun p => Set.mem_iUnion₂.1 (net (m p))
  have ne : t.Nonempty := (Divisors.nonempty P).elim fun p => ⟨_, mem p⟩
  refine ⟨t.sup' ne fun b => ∑ i, b i • g i, sup'_induction ne _ (p := (· ∈ (whole P).Convex)) (fun _ x _ => (whole P).sup_mem x)
    fun b k => sum_mem fun i _ => (whole P).Convex.smul_mem (pos b (sub b k) i) (cv i), fun p => ?_⟩
  simp only [Finset.sup'_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have := majorant_pos p
  grw [abs_of_nonneg (sub_nonneg.2 (sup'_le _ _ fun b k => big p b (sub b k))), ← le_sup' _ (mem p), ← lt, ← sum_sub_distrib, sum_mul, sum_mul]
  refine sum_le_sum fun i _ => ?_
  grw [← sub_mul, le_abs_self (_ * g i p), abs_mul, ← Real.dist_eq, dist_le_pi_dist, Metric.mem_closedBall.1 (near p), size]; linarith

theorem convex_square {A a E e : Ω → ℝ} {C : ℝ} (x : (space Ω).Dominates A a) (y : (space Ω).Dominates E e) (pos : 0 ≤ e) (pC : 0 ≤ C) (le : ∀ p, |a p| ≤ C * e p) :
    (2 * C) • A + C ^ 2 • E + a ^ 2 / e ∈ (space Ω).Convex := by
  obtain ⟨⟨⟨v₁, c₁, e₁⟩, v₂, c₂, e₂⟩, ⟨v₃, c₃, e₃⟩, v₄, c₄, e₄⟩ := And.intro x y
  let γ (t : ℝ) : Fin 4 → ℝ := ![C + t, C - t, (C ^ 2 - t ^ 2) / 2, (C ^ 2 + t ^ 2) / 2]
  have cont : Continuous γ := by fun_prop
  choose t m big using fun p => isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 (neg_le_self pC)) (f := fun t => ∑ i, γ t i * ![v₁, v₂, v₃, v₄] i p)
    (continuous_finsetSum _ fun i _ => ((continuous_apply i).comp cont).mul_const _).continuousOn
  refine ⟨_, convex_max (g := ![v₁, v₂, v₃, v₄]) (by simp [Fin.forall_fin_succ, *]) ((isCompact_Icc (a := -C) (b := C)).image cont) (Set.forall_mem_image.2 fun t ⟨l, r⟩ i => ?_)
    (fun p => Set.mem_image_of_mem γ (m p)) fun p => Set.forall_mem_image.2 (big p), funext fun p => ?_⟩
  · fin_cases i <;> dsimp [γ] <;> nlinarith
  have eq s : ∑ i, γ s i * ![v₁, v₂, v₃, v₄] i p = 2 * C * A p + C ^ 2 * E p + (2 * s * a p - s ^ 2 * e p) := by
    simp only [funext_iff, Function.comp_apply] at e₁ e₂ e₃ e₄
    simp [Fin.sum_univ_four, γ, ← e₁, ← e₂, ← e₃, ← e₄]; ring
  refine .trans (congrArg (2 * C * A p + C ^ 2 * E p + ·) (?_ : a p ^ 2 / e p = _)) (eq _).symm
  obtain z | z := (show 0 ≤ e p from pos p).eq_or_lt
  · simp [← z, show a p = 0 by simpa [← z] using le p]
  have l := isMaxOn_iff.1 (big p) (a p / e p) (abs_le.1 (by rw [abs_div, abs_of_pos z, div_le_iff₀ z]; exact le p))
  rw [eq, eq, add_le_add_iff_left] at l
  exact le_antisymm (.trans (le_of_eq (by field_simp; ring)) l) ((le_div_iff₀ z).2 (by linarith [sq_nonneg (a p - t p * e p)]))

variable (Ω Ω') in
structure MapsTo (ρ : P → Q) : Prop where
  pulls : Pulls ρ
  mem (p : Ω) : ρ p ∈ Ω'

namespace MapsTo
variable {ρ : P → Q} (h : MapsTo Ω Ω' ρ) {u e H : Ω' → ℝ} {g : Ω' → Λ}

def map (p : Ω) : Ω' := ⟨ρ p, h.mem p⟩

theorem convex : u ∈ (space Ω').Convex → u ∘ h.map ∈ (space Ω).Convex := by rintro ⟨v, c, rfl⟩; exact ⟨_, h.pulls c, rfl⟩

theorem dominates (d : (space Ω').Dominates H u) : (space Ω).Dominates (H ∘ h.map) (u ∘ h.map) := ⟨h.convex d.1, h.convex d.2⟩

theorem div (d : u ∈ (space Ω').Div) : u ∘ h.map ∈ (space Ω).Div := (h.dominates (Space.exists_dominates d).choose_spec).div

theorem weighs (d : (space Ω').Weighs g H u) : (space Ω).Weighs (g ∘ h.map) (H ∘ h.map) (u ∘ h.map) := fun w b => h.dominates (d w b)

theorem isFrame {a : Fin k → Ω' → ℝ} (f : (space Ω').IsFrame u a) : (space Ω).IsFrame (u ∘ h.map) (a · ∘ h.map) :=
  ⟨fun i => h.div (f.div i), fun i _ => f.nonneg i _, fun i _ => f.le i _, fun _ => f.zero _, fun i j => let ⟨_, c, e⟩ := f.flat i j; ⟨_, h.convex c, fun _ m => e m⟩⟩

theorem isLabel (l : (space Ω').IsLabel e g) : (space Ω).IsLabel (e ∘ h.map) (g ∘ h.map) := by
  refine ⟨h.div l.div, fun _ => l.nonneg _, l.compact.imp fun _ k => ⟨k.1, fun _ => k.2 _⟩, fun {u} d ⟨C, pC, le⟩ => ?_⟩
  obtain ⟨⟨E, k⟩, U, dom⟩ := And.intro (l.weighs l.div (.of_le l.nonneg le_rfl)) (Space.exists_dominates d)
  replace k := h.weighs k
  have pos : 0 ≤ e ∘ h.map := fun _ => l.nonneg _
  generalize e ∘ h.map = e, g ∘ h.map = g, E ∘ h.map = E at k pos le
  have base : (space Ω).Dominates E e := by convert k 1 (by simp); ext; simp [weigh]
  obtain ⟨H, key⟩ : ∃ H, ∀ w : Weight Λ, (∀ x, |w x| ≤ 1) → H + weigh g w u ∈ (space Ω).Convex := by
    refine ⟨(2⁻¹ : ℝ) • ((2 * (1 + C)) • (E + U) + (1 + C) ^ 2 • E + E + u ^ 2 / e), fun w b => ?_⟩
    have sum : (space Ω).Dominates (E + U) (weigh g w e + u) :=
      ⟨by convert add_mem (k w b).1 dom.1 using 1; abel, by convert add_mem (k w b).2 dom.2 using 1; abel⟩
    refine Set.mem_of_eq_of_mem (funext fun p => ?_) ((space Ω).Convex.smul_mem (r := 2⁻¹) (by simp) (add_mem (convex_square (C := 1 + C) sum base pos (by positivity) fun p => ?_)
      (k (w * w) fun x => by grw [Weight.mul_apply, abs_mul, b, one_mul, b]).2))
    · dsimp [weigh]
      by_cases z : e p = 0
      · simp [z, show u p = 0 by simpa [z] using le p]
      · field_simp; ring
    · grw [Pi.add_apply, abs_add_le, weigh, abs_mul, b, le, abs_of_nonneg (pos p), add_mul]
  exact ⟨H, fun w b => ⟨key w b, by convert key (-w) (by simpa) using 1; ext; simp [weigh, sub_eq_add_neg]⟩⟩

def patch (π : Patch (space Ω') k Λ) : Patch (space Ω) k Λ :=
  ⟨π.e ∘ h.map, π.label ∘ h.map, (π.a · ∘ h.map), (π.b · ∘ h.map), π.main ∘ h.map, π.two_le, h.isLabel π.isLabel, h.isFrame π.left, h.isFrame π.right, fun _ => π.twice _⟩

theorem bounded {π : Patch (space Ω') k Λ} (b : π.Bounded H) : (h.patch π).Bounded (H ∘ h.map) := ⟨fun i => h.weighs (b.left i), fun i => h.weighs (b.right i)⟩

theorem form (π : Patch (space Ω') k Λ) (w i j) : (h.patch π).form w i j = (π.form w i j).rename (· ∘ h.map) := by
  simp only [Patch.form, geom, map_sub, map_mul, map_sum, map_pow, map_neg, MvPolynomial.rename_X]; rfl

end MapsTo
end FormsAsCovers.Summit.Fibres
