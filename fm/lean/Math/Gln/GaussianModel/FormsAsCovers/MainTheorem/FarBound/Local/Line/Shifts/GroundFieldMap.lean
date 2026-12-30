import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.Shifts.Defs

noncomputable section
namespace FormsAsCovers.Summit.Far.Line
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Transport Filter Topology MulOpposite
open Summit.Model.Over hiding IsOver loss thin ground
open Submodule (span)
open scoped Pointwise

variable {P P' : Type} [Divisors P] [Divisors P'] {d d' n : ℕ} {X : Summit.Model P d} {X' : Summit.Model P' d'} {Y : X.Over} {D : P' → ℝ} {A : P → ℝ} {δ : ℝ}

variable (X') in
def padOf (Q : Val (X'.E n) → ℝ) (i : ℕ) : Set X'.F := (X'.chart n).x '' {φ ∈ (X'.chart n).grid i | ∀ G : Val _, G φ ≤ Q G} * ((X'.chart n).base i ∪ 1)

theorem pad_subset (Q i) : (X'.self.variety n).pad Q i ⊆ padOf X' Q i := by
  rintro _ ⟨_, ⟨φ, m, rfl⟩, _, ⟨b, k, rfl⟩, rfl⟩; exact ⟨_, ⟨φ, m, rfl⟩, b, .inl k, rfl⟩

theorem eventually_pads (cv : IsConvex D) {s : ℕ → ℕ → X'.F} (m : (fun n => UltraPower.mk late (s n)) ∈ X'.self.all.sec D) (p : 0 < δ) : ∀ᶠ n in late, ∃ R Q,
    IsPolytope R ∧ IsPolytope Q ∧ (∀ p, |R (X'.val n p)| ≤ δ * X'.weak p) ∧ (∀ p, |Q (X'.val n p) - D p| ≤ δ * X'.weak p) ∧ ∀ᶠ k in late, ∀ᶠ i in late,
      ∃ τ β, IsComb X'.k (padOf X' R i) τ ∧ IsComb X'.k (padOf X' Q i) β ∧ IsUnit τ ∧ ‖τ * s n k - β‖ ≤ δ := by
  have z : 0 < δ / 4 := by positivity
  have small {U} (c : IsConvex U) : ∃ t : ℚ, (0 : ℝ) < t ∧ ∀ p, |t * U p| ≤ δ / 4 * X'.weak p := by
    obtain ⟨M, M0, l⟩ := X'.exists_le_weak c
    obtain ⟨t, a, b⟩ := exists_rat_btwn (div_pos z M0)
    exact ⟨t, a, fun p => by have := X'.weak_pos p; grw [abs_mul, abs_of_pos a, l, b]; exact le_of_eq (by field_simp)⟩
  obtain ⟨t, t0, l⟩ := small X'.isConvex_first
  have big := X'.isBig_first.smul t0
  obtain ⟨⟨Q, q⟩, N, w⟩ := And.intro (X'.exists_near cv) (X'.exists_near big.convex)
  obtain ⟨N, w, pos⟩ : ∃ N, X'.Near ((t : ℝ) • X'.first) N ∧ 0 ≤ N := ⟨_, sup_of_le_left big.nonneg ▸ w.sup .zero, le_sup_right⟩
  filter_upwards [eventually_left (Y := X'.self) (s := fun _ : Unit => s) q w big.pos (fun _ => m) p, q.3 _ z, w.3 _ z] with n h a b
  obtain ⟨r, r0, k⟩ := small (X'.isConvex (X'.chart n).polytope)
  simp only [abs_le, Pi.smul_apply, smul_eq_mul, Function.comp] at l k a b
  refine ⟨N n, Q n + N n + (r : ℝ) • (X'.chart n).H, w.2 n, ((q.add w).2 n).add ((X'.chart n).polytope.ratCast_smul (mod_cast r0.le)), fun p => ?_, fun p => ?_,
    (h _ r0).mono fun k h => h.mono ?_⟩
  iterate 2 simp only [abs_le, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; constructor <;> linarith [l p, k p, a p, b p]
  rintro i ⟨τ, ⟨c, x, m, e⟩, u, h⟩
  obtain ⟨β, o, l⟩ := h ()
  exact ⟨τ, β, ⟨c, x, Submodule.span_mono (Set.union_subset (pad_subset ..) (Set.one_subset.2 ⟨_, ⟨0, ⟨zero_mem _, fun G => (map_zero G).trans_le (pos n G)⟩, rfl⟩,
    1, .inr rfl, by simp⟩)) m, e⟩, ⟨1, β, Submodule.span_mono (pad_subset ..) o, by simp⟩, u, l⟩

section
variable (ψ : X'.F →+* Y.flat.F) (norm : ∀ a, ‖ψ a‖ = ‖a‖)

def ringOf : X'.self.Ring →+* Y.flat.Fn := Y.flat.fn.comp ((ultraMap ψ norm).compLeft ℕ)

theorem ringOf_mk (s : ℕ → ℕ → X'.F) : ringOf ψ norm (fun n => .mk late (s n)) = mk₂ fun q => ψ (s q.1 q.2) :=
  congrArg Y.flat.fn (funext fun _ => ultraMap_mk ψ norm _)

end

structure Follows (ψ : X'.F →+* Y.flat.F) (π : P → P') : Prop where
  const (a : X'.k) : ∃ c, ψ (emb X'.k X'.F a) = emb Y.flat.K Y.flat.F c
  scalar (n : ℕ) : ∃ g : X'.E n →+ X.E n, (∀ p, (X.val n p).comp g = X'.val n (π p)) ∧
    ∀ φ, ∃ c, ψ ((X'.chart n).x φ) = ev (Y.flat.change.hom ((X.chart n).x (g φ))) * od (emb Y.flat.K Y.flat.F c)
  base (n i : ℕ) : ∀ b ∈ (X'.chart n).base i, ∃ a ∈ (X.chart n).base i, ψ b = ev (Y.flat.change.hom a)
  weak (p : P) : X'.weak (π p) ≤ X.weak p

namespace Follows
variable {ψ : X'.F →+* Y.flat.F} {π : P → P'} (h : Follows ψ π)
include h

theorem exists_mem {N : Set X'.F} (V : Submodule Y.Cᵐᵒᵖ Y.Fn) (k : ∀ f ∈ N, ∃ x, ψ f = .mk late x ∧ ∀ j, x j ∈ V) {b} (m : b ∈ span X'.kᵐᵒᵖ N) :
    ∃ x, ψ b = .mk late x ∧ ∀ j, x j ∈ V := by
  induction m using Submodule.span_induction with
  | mem f m => exact k f m
  | zero => exact ⟨0, by simp⟩
  | add _ _ _ _ h k => obtain ⟨⟨x, e, h⟩, y, f, k⟩ := And.intro h k; exact ⟨x + y, by rw [map_add, map_add, e, f], fun j => add_mem (h j) (k j)⟩
  | smul c _ _ k =>
    obtain ⟨⟨x, e, k⟩, a, f⟩ := And.intro k ((UltraPower.mk_surjective late).exists.1 (h.const c.unop))
    exact ⟨x * fun j => emb _ _ (a j), by rw [smul_eq, map_mul, f, emb_mk, e, map_mul], fun j => V.smul_mem (op (a j)) (k j)⟩

theorem eventually_comb (cv : IsConvex A) {V} (v : V ∈ Y.nearby A) : ∀ᶠ δ in 𝓝[>] 0, ∀ {n Q}, IsPolytope Q → (∀ p, Q (X'.val n (π p)) - A p ≤ δ * X'.weak (π p)) →
    ∀ᶠ i in late, ∀ a, IsComb X'.k (padOf X' Q i) a → ∃ x, ψ a = .mk late x ∧ ∀ j, x j ∈ V := by
  obtain ⟨η, z, near⟩ := exists_mem_nearby cv v
  filter_upwards [Ioc_mem_nhdsGT z] with δ ⟨δ0, le⟩ n Q q l
  obtain ⟨g, val, scalar⟩ := h.scalar n
  have v := near _ (X.isConvex (q.comp g)) fun p => by
    have := X.weak_pos p
    grw [Function.comp, val, ← le, ← h.weak, ← l, add_sub_cancel]
  have key := eventually_monomials (X.chart n).variety.toPads (eventually_ground (q.comp g) (eventually_const_mul v) TestsBoundedBy.even)
  filter_upwards [(X.chart n).axioms.narrow.eventually (((X.chart n).variety.tendsto_union.eventually key).curry.mono fun _ m => (X.chart n).variety.one_mem_sections m)] with i k
  rintro _ ⟨c, b, m, rfl⟩
  specialize k _ (((X'.chart n).finite_grid i Q).image g) (Set.forall_mem_image.2 fun φ m G => m.2 (G.comp g))
  obtain ⟨c, f⟩ := (UltraPower.mk_surjective late).exists.1 (h.const c)
  refine (h.exists_mem (span _ ((move TestsBoundedBy.even <| ground Y ·) '' ((X.chart n).x '' (g '' {φ ∈ (X'.chart n).grid i | ∀ G : Val _, G φ ≤ Q G}) * ((X.chart n).base i ∪ 1))))
    ?_ m).elim fun x e => ⟨(fun j => emb _ _ (c j)) * x, by rw [map_mul, f, emb_mk, e.1, map_mul], fun j => k _ (e.2 j) _⟩
  rintro _ ⟨_, ⟨φ, m, rfl⟩, b, o, rfl⟩
  obtain ⟨a, o, e⟩ : ∃ a ∈ (X.chart n).base i ∪ 1, ψ b = ev (Y.flat.change.hom a) :=
    o.elim (fun o => (h.base n i b o).imp fun _ => .imp_left .inl) fun (e : b = 1) => ⟨1, .inr rfl, by simp [e]⟩
  obtain ⟨c, f⟩ := scalar φ
  obtain ⟨r, k⟩ := UltraPower.mk_surjective late (od c)
  refine ⟨(fun _ => move TestsBoundedBy.even (ground Y ((X.chart n).x (g φ) * a))) * fun j => emb _ _ (r j), ?_,
    fun j => Submodule.smul_mem _ (op (r j)) (Submodule.subset_span (R := Y.Cᵐᵒᵖ) (Set.mem_image_of_mem (move TestsBoundedBy.even <| ground Y ·)
      (Set.mul_mem_mul (Set.mem_image_of_mem (X.chart n).x (Set.mem_image_of_mem g m)) o)))⟩
  rw [map_mul ψ, f, e, (commute_evenEmbedding_oddEmbedding ..).symm.right_comm, ← map_mul, ← map_mul, ← map_oddEmbedding, ← k, map_mul (UltraPower.mk late), emb_mk, ← move_flat]; rfl

theorem mem (norm) (cv : IsConvex D) (c : IsConvex A) (le : D ∘ π ≤ A) {s} (m : s ∈ X'.self.all.sec D) : ringOf ψ norm s ∈ Y.wideSec A := by
  obtain ⟨s, rfl⟩ := (UltraPower.mk_surjective late).comp_left s
  choose a e using fun n k => UltraPower.mk_surjective late (ψ (s n k))
  refine .inr ⟨A, c, le_rfl, fun q => a q.1 q.2.1 q.2.2, .trans (by simp only [← e]; rfl) (ringOf_mk ψ norm s).symm, nearby_of_fractions c fun U u V v ε p => eventually_threefoldUltrafilter.2 ?_⟩
  obtain ⟨δ, u, v, z, small⟩ := ((h.eventually_comb convex_zero u).and ((h.eventually_comb c v).and (Ioo_mem_nhdsGT p))).exists
  filter_upwards [eventually_pads cv m z] with n ⟨R, Q, r, q, x, y, k⟩
  refine eventually_pair_iff_eventually_eventually.2 (k.mono fun k h => ?_)
  obtain ⟨i, ⟨τ, β, first, second, unit, l⟩, u, v⟩ := (h.and ((u r fun p => (sub_zero _).trans_le (le_of_abs_le (x _))).and
    (v q fun p => (sub_le_sub_left (le p) _).trans (le_of_abs_le (y _))))).exists
  obtain ⟨⟨σ, t, u⟩, b, f, v⟩ := And.intro (u τ first) (v β second)
  replace unit := unit.map ψ
  obtain ⟨r, inv⟩ := UltraPower.mk_surjective late unit.unit⁻¹.1
  filter_upwards [(UltraPower.tendsto_rank late (σ * r - 1)).eventually_le_const (u := ε) (by simpa [inv, ← t]),
    (UltraPower.tendsto_rank late (a n k - r * b)).eventually_le_const (u := ε) (by
      rw [← rank_unit_mul unit, map_sub, mul_sub, map_mul, inv, ← mul_assoc, unit.mul_val_inv, one_mul, e, ← f, ← map_mul, ← map_sub, norm]; exact l.trans_lt small)] with j x y
  exact ⟨_, u j, _, v j, _, x, .inr y⟩

end Follows
end FormsAsCovers.Summit.Far.Line
