import Gln.GaussianModel.AllRanks.ModeratePlaces.Majorant

noncomputable section

namespace Grand.Place

open Filter Topology Toric Finset
open Chow (of)

variable {E C K : Type} [AddCommGroup E] {m d : ℕ} {Y : Numbers E m} {D D' Q : Val E → ℝ} {M M' : ℝ} {N : E → ℝ}

def HasWidth (N : E → ℝ) (D : Val E → ℝ) (M : ℝ) : Prop := ∃ s : Multiset E, (∀ G : Val E, D G ≤ (s.map fun φ => |G φ|).sum) ∧ (s.map N).sum ≤ M

namespace HasWidth

protected theorem add : HasWidth N D M → HasWidth N D' M' → HasWidth N (D + D') (M + M') :=
  fun ⟨s, a, b⟩ ⟨t, c, d⟩ => ⟨s + t, fun G => by simpa using add_le_add (a G) (c G), by simpa using add_le_add b d⟩

theorem of_le (h : HasWidth N D M) (l : D' ≤ D) : HasWidth N D' M := h.imp fun _ h => ⟨fun G => (l G).trans (h.1 G), h.2⟩

theorem below {val : C → Val E} (h : HasWidth N D M) (B : HasPlaces Y d Q N val) (a : IsToric D) : Below Y d Q D M := by
  obtain ⟨s, l, k⟩ := h
  refine (Below.of_le (D := fun G => (s.map fun φ => |G φ|).sum) ?_ a l).mono B.polytope k
  clear l k
  induction s using Multiset.induction with
  | empty => exact .zero
  | cons φ s b => simp only [Multiset.map_cons, Multiset.sum_cons]; exact (B.below_abs φ).add b

end HasWidth

theorem exists_hasWidth (N : E → ℝ) (a : IsToric D) : ∃ M, HasWidth N D M :=
  let ⟨s, l⟩ := a.exists_abs_le; ⟨_, s.1 + s.1, fun G => by simpa [two_mul] using le_of_abs_le (l G), le_rfl⟩

def SeesFar (Y : Numbers E m) (d : ℕ) (N : E → ℝ) (ζ : E) (far : K → Val E) : Prop :=
  ∀ M, ∃ η > 0, ∀ (P P' : Val E → ℝ) (T : ℕ), IsPolytope P → IsPolytope P' → P ≤ P' → HasWidth N P' M → 0 < Y.num (of (P + T • seg ζ) ^ d) →
    Y.num (of (P' + T • seg ζ) ^ d) ≤ (1 + η) * Y.num (of (P + T • seg ζ) ^ d) → ∃ k, P' (far k) ≤ P (far k) + 2

theorem SeesFar.fibre {ζ : E} {far : K → Val E} (S : SeesFar Y (d + 1) N ζ far) (q : IsPolytope Q) (pos : 0 < Y.num (of (seg ζ) * of Q ^ d)) (M : ℝ) :
    ∃ η > 0, ∀ P P', IsPolytope P → IsPolytope P' → P + Q ≤ P' → HasWidth N P' M → Y.num (of (seg ζ) * (of P' ^ d - of (P + Q) ^ d)) < η →
      ∃ k, P' (far k) ≤ (P + Q) (far k) + 2 := by
  obtain ⟨η, o, S⟩ := S M
  refine ⟨_, mul_pos o pos, fun P P' p p' l w k => ?_⟩
  have e {P} (p : IsPolytope P) (T : ℕ) : Y.num (of (P + T • seg ζ) ^ (d + 1)) = Y.num (of P ^ (d + 1)) + T * ((d + 1) * Y.num (of (seg ζ) * of P ^ d)) := by
    obtain ⟨x, e⟩ := sq_dvd_add_pow_sub_sub (T • of (seg ζ)) (of P) (d + 1)
    rw [smul_pow, show of (seg ζ) ^ 2 = 0 from Chow.of_posPart_sq ζ, Nat.add_sub_cancel] at e
    rw [← Nat.cast_succ, ← nsmul_eq_mul, ← nsmul_eq_mul, ← map_nsmul, ← map_nsmul, ← map_add, Chow.of_add p.toric (by fun_prop), Chow.of_nsmul (by simp)]
    exact congrArg _ (by rw [Nat.succ_eq_add_one]; linear_combination (norm := (simp only [nsmul_eq_mul]; ring)) e)
  have b := ((Under.right (of_mem_nef p) (of_mem_nef q)).pow d).le Y (seg_nonneg ζ)
  rw [← Chow.of_add p.toric q.toric] at b
  grw [b, mul_sub, map_sub, ← sub_pos] at k
  have t {c : ℝ} (p : 0 < c) (a) := (tendsto_natCast_atTop_atTop.atTop_mul_const (mul_pos d.cast_add_one_pos p)).eventually_gt_atTop a
  obtain ⟨T, u, u'⟩ := ((t (pos.trans_le b) (-Y.num (of (P + Q) ^ (d + 1)))).and
    (t k (Y.num (of P' ^ (d + 1)) - (1 + η) * Y.num (of (P + Q) ^ (d + 1))))).exists
  exact S _ _ T (p.add q) p' l w (by rw [e (p.add q)]; linarith) (by rw [e (p.add q), e p']; linarith)

variable {val : C → Val E} {ζ : E} {κ : K → C} {φ : ℕ → E}

def IsNull (Y : Numbers E m) (d : ℕ) (val : C → Val E) (ζ : E) (φ : ℕ → E) (F : C → ℝ) : Prop := 0 ≤ F ∧ ∃ D : ℕ → Val E → ℝ, (∀ j, IsToric (D j)) ∧
  (∀ ε > 0, ∀ᶠ j in atTop, ∀ c u, HasSum (fun i => |val c (φ i)|) u → |F c - D j (val c)| ≤ ε * u) ∧
  ∀ H, IsPolytope H → Tendsto (fun j => Y.num (of (seg ζ) * of (D j) * of H ^ d)) atTop (𝓝 0)

namespace IsNull

variable {F F' : C → ℝ}

protected theorem zero : IsNull Y d val ζ φ 0 :=
  ⟨le_rfl, 0, fun _ => .zero, fun _ p => .of_forall fun _ _ _ u => by simpa using mul_nonneg p.le (u.nonneg (by simp)), by simp⟩

protected theorem add : IsNull Y d val ζ φ F → IsNull Y d val ζ φ F' → IsNull Y d val ζ φ (F + F') := fun ⟨p, D, a, u, t⟩ ⟨p', D', a', u', t'⟩ => by
  refine ⟨add_nonneg p p', D + D', fun j => (a j).add (a' j), fun ε p => ?_, fun H h => ?_⟩
  · filter_upwards [u _ (half_pos p), u' _ (half_pos p)] with j u u' c _ s
    simp only [Pi.add_apply, add_sub_add_comm]
    grw [abs_add_le, u c _ s, u' c _ s]; linarith
  · simpa [Chow.of_add (a _) (a' _), mul_add, add_mul] using (t H h).add (t' H h)

theorem exists_small (f : IsNull Y d val ζ φ F) (B : HasPlaces Y (d + 1) Q N val) (S : SeesFar Y (d + 2) N ζ fun k => val (κ k))
    (pos : 0 < Y.num (of (seg ζ) * of Q ^ (d + 1))) (o : ∀ φ, 0 ≤ N φ) (s : HasSum (fun i => N (φ i)) M)
    (bound : ∀ k, ∃ u ≤ M, HasSum (fun i => |val (κ k) (φ i)|) u) {n : ℕ} (n0 : 0 < n) : ∃ k, n * F (κ k) ≤ 2 * M + 2 := by
  obtain ⟨f, D, a, near, lim⟩ := f
  replace near {ε} (p : 0 < ε) : ∀ᶠ j in atTop, ∀ c u, HasSum (fun i => |val c (φ i)|) u → |n * F c - (n • D j) (val c)| ≤ ε * u :=
    (near (ε / n) (by positivity)).mono fun j l c u s => by
      grw [Pi.smul_apply, nsmul_eq_mul, ← mul_sub, abs_mul, l c u s, Nat.abs_cast]; exact le_of_eq (by field_simp)
  obtain ⟨j₀, first⟩ := (near one_pos).exists
  have a₀ := (a j₀).nsmul n
  generalize n • D j₀ = D₀ at first a₀
  obtain ⟨P, p, p'⟩ := isToric_iff.1 a₀
  have q := B.polytope
  let h (J) (G : Val E) := ∑ i ∈ range J, |G (φ i)|
  have wh (J) : HasWidth N (h J) M := ⟨(range J).1.map φ, fun _ => by rw [Multiset.map_map]; rfl, by
    rw [Multiset.map_map]; exact sum_le_hasSum (range J) (fun _ _ => o _) s⟩
  obtain ⟨M₁, w₁⟩ := exists_hasWidth N ((p'.sup p).add q).toric
  obtain ⟨M₂, w₂⟩ := exists_hasWidth N (isToric_seg ζ)
  obtain ⟨η, η0, S⟩ := S.fibre q pos (M₁ + M)
  obtain ⟨A, A0, bd⟩ := Below.exists_bound Y (d + 1) q (M₂ + (M₁ + M + (M₁ + M)))
  obtain ⟨J, tail⟩ := ((((s.tendsto_sum_nat.const_sub M).mul_const A).const_mul (d + 1 : ℝ)).eventually_lt_const (u := η / 3) (by simpa)).exists
  have r : IsPolytope (P + h J) := p.add (by fun_prop)
  have r' := (p'.sup r).add q
  have l : P + h J + Q ≤ (D₀ + P) ⊔ (P + h J) + Q := by gcongr; simp
  have w : HasWidth N ((D₀ + P) ⊔ (P + h J) + Q) (M₁ + M) := (w₁.add (wh J)).of_le fun G => by
    have : 0 ≤ h J G := by positivity
    simp only [Pi.add_apply, Pi.sup_apply, max_def]; split_ifs <;> linarith
  have ex (G) : ((D₀ + P) ⊔ (P + h J) + Q) G - (P + h J + Q) G = max (D₀ G - h J G) 0 := by
    simp only [Pi.add_apply, Pi.sup_apply, max_def]; split_ifs <;> linarith
  refine (S _ _ r r' l w ?_).imp fun k l => ?_
  swap
  · obtain ⟨u, b, s⟩ := bound k
    linarith [ex (val (κ k)), le_max_left (D₀ (val (κ k)) - h J (val (κ k))) 0, le_of_abs_le (first _ _ s), sum_le_hasSum (range J) (by simp) s]
  replace r := r.add q
  generalize (D₀ + P) ⊔ (P + h J) + Q = R' at r' l w ex
  generalize P + h J + Q = R at r l ex
  obtain ⟨x, u, e⟩ := (Under.left (of_mem_nef r') (of_mem_nef r)).pow_sub (.right (of_mem_nef r') (of_mem_nef r)) d
  rw [← Chow.of_add r'.toric r.toric] at u
  have z := isPolytope_seg ζ
  have t := r'.add r
  grw [e, ← Chow.of_sub r'.toric r.toric, mul_left_comm, ((Under.refl (of_mem_nef z)).mul u).le Y (sub_nonneg.2 l)]
  obtain ⟨ε, ε0, small⟩ := exists_pos_mul_lt (show 0 < η / 3 by positivity) ((d + 1) * M * A)
  obtain ⟨j, near, lim⟩ := ((near ε0).and (((lim _ t).const_mul ((d + 1) * n : ℝ)).eventually_lt_const (u := η / 3) (by simpa))).exists
  have sum {f : ℕ → ℝ} {u} (s : HasSum f u) : HasSum (fun i => (ε + if i < J then 0 else 1) * f i) (ε * u + (u - ∑ i ∈ range J, f i)) := by
    convert (s.mul_left ε).add (s.sub (hasSum_subtype_iff_indicator.1 ((range J).hasSum f))) using 2 with i
    by_cases l : i < J <;> simp [l, add_mul]
  have b := B.below (D := R' - R - n • D j) ((r'.toric.sub r.toric).sub ((a j).nsmul n)) s.summable (fun _ => by positivity) (sum s) fun c u _ s s' => by
    have := abs_le.1 (near c u s)
    have := abs_le.1 (first c u s)
    have := sum_le_hasSum (range J) (by simp) s
    have : 0 ≤ n * F c := mul_nonneg n.cast_nonneg (f c)
    rw [s'.unique (sum s), Pi.sub_apply, Pi.sub_apply, ex, max_def]; split_ifs <;> linarith
  have k := bd (z.add t) ((w₂.add (w.add (w.of_le l))).below B (z.add t).toric) b ((sum s).nonneg fun i => mul_nonneg (by positivity) (o _))
    (x := of (seg ζ) * of (R' + R) ^ d) (by
      rw [pow_succ', Chow.of_add z.toric t.toric]
      exact (Under.left (of_mem_nef z) (of_mem_nef t)).mul ((Under.right (of_mem_nef z) (of_mem_nef t)).pow d))
  rw [Chow.of_sub (r'.toric.sub r.toric) ((a j).nsmul n), Chow.of_nsmul (a j), sub_mul, map_sub, smul_mul_assoc, map_nsmul, mul_left_comm (of (D j)),
    ← mul_assoc _ (of (D j)), nsmul_eq_mul] at k
  rw [mul_smul_comm, mul_smul_comm, map_nsmul, nsmul_eq_mul, Nat.cast_succ]
  linarith [mul_le_mul_of_nonneg_left k (d.cast_add_one_pos (α := ℝ)).le]

end IsNull

theorem exists_far_chain [TopologicalSpace K] [CompactSpace K] (B : HasPlaces Y (d + 1) Q N val) (S : SeesFar Y (d + 2) N ζ fun k => val (κ k))
    (pos : 0 < Y.num (of (seg ζ) * of Q ^ (d + 1))) (o : ∀ φ, 0 ≤ N φ) (s : Summable fun i => N (φ i)) (c : ∀ φ, Continuous fun k => val (κ k) φ)
    (l : ∀ k φ, |val (κ k) φ| ≤ N φ) : ∃ k u, HasSum (fun i => |val (κ k) (φ i)|) u ∧ ∀ F, IsNull Y d val ζ φ F → F (κ k) = 0 := by
  obtain ⟨M, s⟩ := s
  have bound (k) : ∃ u ≤ M, HasSum (fun i => |val (κ k) (φ i)|) u :=
    let ⟨u, t⟩ := s.summable.of_nonneg_of_le (fun _ => abs_nonneg _) fun i => l k (φ i); ⟨u, hasSum_le (fun _ => l ..) t s, t⟩
  have cont {F} (f : IsNull Y d val ζ φ F) : Continuous fun k => F (κ k) := by
    obtain ⟨-, D, a, near, -⟩ := f
    refine TendstoUniformly.continuous (p := atTop) (Metric.tendstoUniformly_iff.2 fun ε p => ?_) (.of_forall fun j => (a j).continuous c)
    obtain ⟨δ, p, l⟩ := exists_pos_mul_lt p M
    exact (near δ p).mono fun j n k => let ⟨u, b, s⟩ := bound k; (n _ u s).trans_lt (by nlinarith)
  have zero {F} (f : IsNull Y d val ζ φ F) : ∃ k, F (κ k) ≤ 0 := by
    obtain ⟨k, -, m⟩ := isCompact_univ.exists_isMinOn ((f.exists_small B S pos o s bound one_pos).imp fun _ _ => trivial) (cont f).continuousOn
    refine ⟨k, not_lt.1 fun p => ?_⟩
    obtain ⟨n, n0, b⟩ := ((eventually_gt_atTop 0).and ((tendsto_natCast_atTop_atTop.atTop_mul_const p).eventually_gt_atTop (2 * M + 2))).exists
    obtain ⟨k', l⟩ := f.exists_small B S pos o s bound n0
    exact b.not_ge ((mul_le_mul_of_nonneg_left (m trivial) n.cast_nonneg).trans l)
  obtain ⟨k, h⟩ := CompactSpace.iInter_nonempty (t := fun F : {F // IsNull Y d val ζ φ F} => {k | F.1 (κ k) ≤ 0})
    (fun F => isClosed_le (cont F.2) continuous_const) fun t => (zero (sum_induction Subtype.val _ (fun _ _ => IsNull.add) .zero fun F (_ : F ∈ t) => F.2)).imp
      fun k l => Set.mem_iInter₂.2 fun F m => (single_le_sum (f := Subtype.val) (fun F _ => F.2.1) m _).trans l
  obtain ⟨u, -, s⟩ := bound k
  exact ⟨k, u, s, fun F f => le_antisymm (Set.mem_iInter.1 h ⟨F, f⟩) (f.1 _)⟩

end Grand.Place
