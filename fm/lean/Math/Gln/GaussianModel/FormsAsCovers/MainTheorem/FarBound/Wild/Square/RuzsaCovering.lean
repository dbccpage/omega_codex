import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.TrimmedRays
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.MatrixBound

noncomputable section

namespace FormsAsCovers.Summit.Far.Halves

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Set Filter Topology Diagonal Diagonal.Seeds Model
open GaussianFoundations.TestsBoundedBy (even odd)
open Toric (seg)
open Submodule (span subset_span span_le)
open scoped Pointwise

variable {K F ι : Type} [OpField K] [OpField F] [Consts K F] {A M W : Set F} {ε δ η r s ρ Λ : ℝ}

def Bare (M : Set F) : Prop := ∀ a ∈ M, Lies ∅ a

theorem Bare.move (h : Bare M) {a} (m : a ∈ M) (J) : moveHom J a = a := (move_eq (g := 1) J (h a m) (by simp)).trans (one_smul ..)

theorem Bare.commute (h : Bare M) {a} (m : a ∈ M) (z) : Commute a z := ((h a m).apart (Nominal.lies z) (empty_disjoint _)).commute

theorem Bare.mul (h : Bare M) (k : Bare A) : Bare (M * A) := forall_mem_image2.2 fun a i b j => (lying F _).mul_mem (h a i) (k b j)

theorem Bare.tens_left (h : Bare M) (A) : tens M A = od '' (M * A) := by
  rw [tens_eq, ← image2_mul, image_image2]
  exact image2_congr fun a m _ _ => by rw [map_mul, show ev a = _ from h.move m _, show od a = _ from h.move m _]

theorem Bare.few_tens_iff_few_mul (h : Bare M) (m : M.Finite) (a : A.Finite) : HasFewFunctions K δ r (tens M A) ↔ HasFewFunctions K δ r (M * A) :=
  h.tens_left A ▸ ⟨(·.of (.under_move_image odd (m.mul a))), (·.of (.move odd (m.mul a)))⟩

variable [Serves K F]

theorem exists_unit {p : ℕ → F → Prop} (add : ∀ {m n x y}, p m x → p n y → ∀ a b, p (m + n) (x + emb K F a * y * emb K F b))
    (j : ℕ) {n σ} (h : p n σ) (l : 1 ≤ 2 ^ (j + 1) * ‖σ‖) :
    ∃ m ≤ 2 ^ (j + 1) * n, ∃ τ, IsUnit τ ∧ p m τ := by
  induction j generalizing n σ with
  | zero => obtain ⟨a, b, u⟩ := exists_double K (σ := σ) (by norm_num at l; linarith); exact ⟨_, by omega, _, u, add h h a b⟩
  | succ j ih =>
    rcases le_total (1 / 2) ‖σ‖ with big | small
    · obtain ⟨a, b, u⟩ := exists_double K big
      exact ⟨_, by nlinarith [show 2 ≤ 2 ^ (j + 1 + 1) from Nat.le_self_pow (by omega) 2], _, u, add h h a b⟩
    obtain ⟨a, b, e⟩ := exists_add K (x := σ) (y := σ) (by linarith)
    exact (ih (add h h a b) (by rw [e]; rw [pow_succ] at l; linarith)).imp fun _ => .imp_left (·.trans_eq (by ring))

variable [Algebra ℚ K]

theorem few_tens_of_covering (w : W.Finite) (a : A.Finite) (h : HasFewFunctions K δ r (tens W A)) (pos : 0 < Λ) (rich : 3 / 4 ≤ excess K Λ W ∅) (lt : 4 * r < s * Λ) (p : 0 < δ)
    (k : HasFewFunctions K η ρ (tens M W)) : HasFewFunctions K (2 * η + 3 * δ) (2 * s * ρ) (tens M A) := by
  obtain ⟨z, y, ny, rank⟩ := h
  obtain ⟨u, fu, -, size, c, σ, -, unit, x, nx, cover⟩ := exists_unit_cover w a finite_empty z ((Rk.anti_right le_sup_right).trans rank) pos rich lt p
  obtain ⟨w₁, l₁, l₂, n₁⟩ := exists_ideal_sup K y (ev (emb K F c) * y)
  obtain ⟨w₂, l₃, l₄, n₂⟩ := exists_ideal_sup K w₁ x
  have under := ((Under.unit a unit).left (.comm a (finite_singleton σ))).left (.of_share (K := K) (y := w₂)
    (tens_subset.2 fun _ (e : _ = σ) x m => mem_of_eq_of_mem (congrArg (ev · * od x) e) <|
    sup_le (sup_le_sup_left ((sup_le l₁ l₂).trans l₃) _) (le_sup_of_le_right l₄) (cover x m)))
  rw [union_empty] at under
  refine ((((k.union (k.of (.lmul (od (emb K F c)) _))).of (.of_subset ?_)).tens size).under ((under.tens_left M).right (.assoc ..))).weaken
    (by linarith [rank_mul_le_right (ev (emb K F c)) y]) (by linarith)
  rw [← lmul_tens, tens, image_union, mul_union]; rfl

variable {P : Type} [Divisors P] {d : ℕ} (X : Model P d) {D R : P → ℝ}

theorem eventually_cover (cD : IsConvex D) (cR : IsConvex R) (big : 0 < X.vol R) (lt : X.vol (D + R) < s * X.vol R) (p : 0 < ε) :
    ∀ᶠ V in X.systems D, ∃ N t, X.IsSystem ε R N ∧ HasFewFunctions X.k 0 s t ∧ Under X.k ε V (tens t N) := by
  obtain ⟨⟨Q, q⟩, T, t⟩ := And.intro (X.exists_near cD) (X.exists_near cR)
  have s0 : 0 < s := pos_of_mul_pos_left ((Free.vol_nonneg X (q.add t).1).trans_lt lt) big.le
  obtain ⟨δ, δ0 : 0 < δ, lt, one⟩ := (eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds (s := Ioi 0) ((((by fun_prop : Continuous fun δ : ℝ =>
    s * (X.vol R * (1 - δ) * (1 - 2 * δ)) - δ).tendsto 0).eventually_const_lt (u := X.vol (D + R)) (by simpa)).and (eventually_lt_nhds one_pos)))).exists
  obtain ⟨j, large⟩ := pow_unbounded_of_one_lt δ⁻¹ one_lt_two
  obtain ⟨θ, z, l⟩ := exists_between (lt_min (by positivity : 0 < ε / (2 ^ (j + 1) * 2)) δ0)
  rw [lt_min_iff, lt_div_iff₀' (by positivity)] at l
  filter_upwards [systems_defect q t big (half_pos z), systems_finite D] with V h f
  obtain ⟨i, h, few, rich, sys⟩ := (h.and (((q.add t).eventually_few_tailChartSectionSet (half_pos z)).and ((t.eventually_le_excess_tailChartSectionSet (mul_pos big (sub_pos.2 one)) (by nlinarith) δ0).and
    (tendsto_systems.1 t.tendsto_pad θ z)))).exists
  have κ0 := tailChartUnit_pos (X := X) i
  have fin (Q) : (X.tailChartSectionSet Q i).Finite := (X.chart i.1).variety.finite_pad ..
  obtain ⟨pos, y, ny, rank⟩ := ((few.of (.move odd (fin _))).close (.of_excess κ0.le h)).of (.comm (fin _) f)
  obtain ⟨u, fu, -, size, σ, -, le, w, nw, cover⟩ := exists_denominator (δ := 1 - 2 * δ) (fin T) f finite_empty pos ((Rk.anti_right le_sup_right).trans rank)
    (mul_pos κ0 (mul_pos big (sub_pos.2 one))) s0 (by nlinarith [mul_lt_mul_of_pos_left lt κ0, l.2]) z
  obtain ⟨v, l₁, l₂, nv⟩ := exists_ideal_sup X.k y w
  obtain ⟨m, le, τ, unit, N, y, sys, small, k⟩ := exists_unit (K := X.k) (n := 1) (σ := σ) (p := fun n τ => ∃ N y, X.IsSystem (n * (2 * θ)) R N ∧ ‖y‖ ≤ n * (2 * θ) ∧
    ∀ x ∈ V, ev τ * od x ∈ span X.kᵐᵒᵖ (tens N u) ⊔ ideal X.k y) (by
      rintro m n x y ⟨N, v, a, b, h⟩ ⟨M, w, c, e, k⟩ α β
      obtain ⟨z, l₁, l₂, nz⟩ := exists_ideal_sup X.k v (ev (emb X.k X.F α) * w)
      refine ⟨_, z, (a.union (c.const α)).mono (by push_cast; linarith), by push_cast; linarith [rank_mul_le_right (ev (emb X.k X.F α)) w], fun s i => ?_⟩
      have := Submodule.mem_map_of_mem (f := lmul X.k (ev (emb X.k X.F α))) (Submodule.smul_mem _ (.op (ev β)) (k s i))
      rw [Submodule.map_sup, map_ideal, ← span_lmul, ← tens_lmul] at this
      rw [map_add, add_mul]
      refine add_mem (sup_le_sup (Submodule.span_mono (tens_mono subset_union_left le_rfl)) l₁ (h s i))
        (sup_le_sup (Submodule.span_mono (tens_mono subset_union_right le_rfl)) l₂ (mem_of_eq_of_mem ?_ this))
      change _ = _ * (_ * _ * emb X.k X.F (ev β))
      simp only [map_mul, mul_assoc, map_ev, (commute_evenEmbedding_oddEmbedding (emb X.k X.F β) s).eq]) j
    ⟨_, v, sys.mono (by push_cast; linarith), by push_cast; linarith, fun x m => sup_le (sup_le_sup_left l₁ _) (le_sup_of_le_right l₂) (union_empty (tens _ u) ▸ cover x m)⟩
    (by grw [← show δ ≤ ‖σ‖ by linarith, pow_succ, ← large]; field_simp; norm_num)
  replace le : m * (2 * θ) ≤ ε := by grw [le]; push_cast; linarith [l.1]
  exact ⟨N, u, sys.mono le, size, ((((Under.unit f unit).left (.comm f (finite_singleton τ))).left (.of_share (tens_subset.2 fun _ (e : _ = τ) x m => e ▸ k x m))).right
    (.comm sys.1 fu)).weaken (small.trans le)⟩

def cube [Fintype ι] {n} (φ : ι → X.E n) (p : P) : ℝ := ∑ i, max (X.val n p (φ i)) 0

theorem exists_tiles [Fintype ι] {n Q} (q : IsPolytope Q) {φ : ι → X.E n} (le : Q ≤ ∑ i, seg (φ i)) : ∃ N R, X.Near (Q ∘ X.val n) N ∧ X.Near (cube X φ) R ∧
    ∀ k : ℕ, 0 < k → ∃ S : Set (X.E n), S.Finite ∧ (∀ ψ ∈ S, ψ ∈ AddSubmonoid.closure (range φ) ∧ ∀ p, X.val n p ψ ≤ k * Q (X.val n p) + cube X (-φ) p) ∧
      ∀ {D T}, X.Near D T → ∀ᶠ i in iteratedPairUltrafilter, X.tailChartSectionSet (T + (k : ℝ) • N) i ⊆ (X.chart n).x '' S * X.tailChartSectionSet (T + R) i := by
  have this (m) : ∃ f : X.E n →+ X.E m, n ≤ m → (X.chart n).Maps (X.chart m) id f ∧ ∀ p, (X.val m p).comp f = X.val n p :=
    (em (n ≤ m)).elim (fun l => (X.mono l).imp fun _ h _ => h) fun l => ⟨0, (absurd · l)⟩
  choose f h using this
  have far : ∀ᶠ m in late, n ≤ m := Nat.hyperfilter_le_atTop (eventually_ge_atTop _)
  refine ⟨fun m G => Q (G.comp (f m)), fun m => ∑ i, seg (f m (φ i)), .of_eq (fun _ => q.comp _) (far.mono fun m l => funext fun p => by simp [(h m l).2]),
    .of_eq (by fun_prop) (far.mono fun m l => funext fun p => by simp [cube, seg, ← (h m l).2]), fun k pos =>
    ⟨{ψ ∈ range fun j : ι → Fin k => ∑ i, (j i).1 • φ i | ∀ p, X.val n p ψ ≤ k * Q (X.val n p) + cube X (-φ) p}, (finite_range _).sep _,
      fun _ ⟨⟨j, e⟩, l⟩ => ⟨e ▸ sum_mem fun i _ => nsmul_mem (AddSubmonoid.subset_closure (mem_range_self i)) _, l⟩, fun {D T} t => far.mono fun m l => ?_⟩⟩
  refine (eventually_all.2 fun j : ι → Fin k => (X.chart m).mem_grid (f m (∑ i, (j i).1 • φ i))).mono fun i grid => ?_
  rintro _ ⟨_, ⟨ψ, ⟨mem, below⟩, rfl⟩, b, base, rfl⟩
  obtain ⟨α, a, χ, c, rfl⟩ := (Toric.points_add (t.2 m) ((q.comp (f m)).natCast_smul k)).le below
  obtain ⟨j, tile⟩ := exists_tile .zero (f m <| φ ·) pos (ψ := χ) fun G => (c G).trans (by simpa [seg] using mul_le_mul_of_nonneg_left (le (G.comp (f m))) k.cast_nonneg)
  simp only [zero_add, ← map_nsmul, ← map_sum (f m)] at tile
  refine ⟨_, ⟨_, ⟨⟨j, rfl⟩, fun p => ?_⟩, rfl⟩, _, ⟨_, ⟨_, ⟨sub_mem mem (grid j), ?_⟩, rfl⟩, b, base, rfl⟩, ?_⟩
  · have := add_le_add (c (X.val m p)) (tile (-X.val m p))
    simpa [Toric.lin, seg, cube, ← (h m l).2] using this
  · rw [add_sub_assoc]; exact (map_add Toric.lin ..).trans_le (add_le_add a tile)
  · dsimp only
    rw [← mul_assoc, show (X.chart n).x _ = _ from (h m l).1.x _]
    exact congrArg (· * b) (((X.chart m).x.map_add_eq_mul ..).symm.trans (congrArg _ (add_sub_cancel ..)))

end FormsAsCovers.Summit.Far.Halves
