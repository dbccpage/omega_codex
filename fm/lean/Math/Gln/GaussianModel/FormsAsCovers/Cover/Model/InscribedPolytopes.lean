import Gln.GaussianModel.FormsAsCovers.Period.Divisors.PlacesOverShtukas

noncomputable section
namespace FormsAsCovers.Cover.Model.Inscribed
open FormsAsCovers.Graph FormsAsCovers.Period Grand Grand.Place Grand.Limit Filter Topology
open Limit.Build (HasOrder maj size size_nonneg exists_cube UnitBall)
open _root_.FormsAsCovers.Graph.Measure (orders)

section
variable {E P : Type} [AddCommGroup E] {val : P → Val E} {h w u : P → ℝ}

variable (val h w) in
def IsLimit (u : P → ℝ) : Prop := ∀ ε > 0, ∃ Δ, IsPolytope Δ ∧ ∀ p, Δ (val p) - ε * h p ≤ u p ∧ u p ≤ Δ (val p) + ε * w p

theorem IsLimit.weak (l : IsLimit val h w u) (le : ∀ p, h p ≤ w p) : Measure.IsLimit val w u := fun ε e => (l ε e).imp fun _ k =>
  ⟨k.1, fun p => abs_le.2 ⟨by nlinarith [k.2 p, le p], by linarith [k.2 p]⟩⟩

abbrev divisors [Module ℝ E] [Nonempty P] (pos : ∀ p, 0 < h p) (le : ∀ p, h p ≤ w p) (smul : ∀ p (c : ℝ) φ, val p (c • φ) = c * val p φ)
    (limit : IsLimit val h w h) (bound : ∀ φ, ∃ M, ∀ p, |val p φ| ≤ M * h p) : Divisors P where
  majorant := h
  units := LinearMap.range (LinearMap.pi fun p => (⟨val p, smul p⟩ : E →ₗ[ℝ] ℝ))
  cone := {u | IsLimit val h w u ∧ ∃ M, ∀ p, |u p| ≤ M * h p}
  nonempty := ‹_›
  majorant_pos := pos
  majorant_mem := ⟨limit, 1, fun p => by simp [abs_of_pos (pos p)]⟩
  unit_mem := by
    rintro _ ⟨φ, rfl⟩
    exact ⟨fun ε e => ⟨_, isPolytope_unit φ, fun p => ⟨sub_le_self _ (mul_pos e (pos p)).le, le_add_of_nonneg_right (mul_pos e ((pos p).trans_le (le p))).le⟩⟩, bound φ⟩
  exists_le h := h.2
  add_mem := fun {u v} ⟨a, M, b⟩ ⟨a', M', b'⟩ => ⟨fun ε e => let ⟨_, x, y⟩ := a _ (half_pos e); let ⟨_, x', y'⟩ := a' _ (half_pos e)
    ⟨_, x.add x', fun p => by simp only [Pi.add_apply]; constructor <;> linarith [y p, y' p]⟩, M + M', fun p => (abs_add_le (u p) (v p)).trans (by linarith [b p, b' p])⟩
  smul_mem := fun {u c} z ⟨a, M, b⟩ => ⟨fun ε e => by
    obtain ⟨δ, d, l⟩ := exists_pos_mul_lt e c
    obtain ⟨_, ⟨s, n, rfl⟩, y⟩ := a δ d
    refine ⟨_, .fun_finsetSup' n fun φ _ => isPolytope_unit (c • φ), fun p => ?_⟩
    simp only [smul, ← Finset.mul₀_sup' z, Pi.smul_apply, smul_eq_mul]
    constructor <;> nlinarith [y p, pos p, (pos p).trans_le (le p)], c * M, fun p => by simpa [abs_of_nonneg z, mul_assoc] using mul_le_mul_of_nonneg_left (b p) z⟩
  sup_mem := fun {u v} ⟨a, M, b⟩ ⟨a', M', b'⟩ => ⟨fun ε e => let ⟨_, x, y⟩ := a _ e; let ⟨_, x', y'⟩ := a' _ e
    ⟨_, x.sup x', fun p => ⟨(max_sub_sub_right ..).ge.trans (max_le_max (y p).1 (y' p).1), (max_le_max (y p).2 (y' p).2).trans_eq (max_add_add_right ..)⟩⟩,
    M + M', fun p => abs_max_le_max_abs_abs.trans ((max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _)).trans (by linarith [b p, b' p]))⟩
  limit_mem {u} k := by
    refine ⟨fun ε z => ?_, let ⟨v, ⟨_, M, b⟩, e⟩ := k 1 one_pos; ⟨M + 1, fun p => by linarith [b p, e p, abs_sub_abs_le_abs_sub (u p) (v p)]⟩⟩
    obtain ⟨v, ⟨a, -⟩, e⟩ := k _ (half_pos z)
    obtain ⟨Δ, x, y⟩ := a _ (half_pos z)
    exact ⟨Δ, x, fun p => by constructor <;> nlinarith [abs_le.1 (e p), y p, le p]⟩
end

theorem exists_high (n k : ℕ) : ∃ l ≥ k, ∀ ε > 0, ∃ Δ, IsPolytope Δ ∧ ∀ c : Chain n, HasOrder k c → Δ c.val ≤ maj l c ∧ maj l c ≤ Δ c.val + ε * maj k c := by
  classical
  obtain ⟨l, hl, ψ, sum, h⟩ := exists_cube n k
  choose a ha e using h
  refine ⟨l, hl, fun ε hε => ?_⟩
  let x (φ : UnitBall n l) (i : ℕ) : Set.Icc (-1 : ℝ) 1 := ⟨a φ i, abs_le.1 (ha φ i)⟩
  have b (x y : Set.Icc (-1 : ℝ) 1) (i) : ‖|x.1 - y.1| * size k (ψ i)‖ ≤ 2 * size k (ψ i) := by
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (size_nonneg ..))]
    exact mul_le_mul_of_nonneg_right (by grind) (size_nonneg ..)
  have ct : Continuous fun q : (ℕ → Set.Icc (-1 : ℝ) 1) × (ℕ → Set.Icc (-1 : ℝ) 1) => ∑' i, |(q.1 i).1 - (q.2 i).1| * size k (ψ i) :=
    continuous_tsum (by fun_prop) (sum.mul_left 2) fun i _ => b ..
  obtain ⟨s, hs⟩ := (isClosed_closure (s := Set.range x)).isCompact.elim_finite_subcover (fun φ => {y | ∑' i, |(y i).1 - (x φ i).1| * size k (ψ i) < ε})
    (fun φ => isOpen_lt (ct.comp (.prodMk_left (x φ))) continuous_const) fun y hy => by
      obtain ⟨_, h, φ, rfl⟩ := mem_closure_iff.1 hy _ (isOpen_lt (ct.comp (.prodMk_right y)) (continuous_const (y := ε))) (by simpa)
      exact Set.mem_iUnion.2 ⟨φ, h⟩
  have near (φ) := Set.mem_iUnion₂.1 (hs (subset_closure (Set.mem_range_self φ)))
  have ne : s.Nonempty := ⟨_, (near default).choose_spec.1⟩
  refine ⟨fun G => s.sup' ne fun φ => G φ.1, by fun_prop, fun c h => ?_⟩
  dsimp only
  refine ⟨Finset.sup'_le _ _ fun φ _ => le_ciSup (h.mono hl).1 φ, ciSup_le fun φ => ?_⟩
  obtain ⟨φ', m, lt⟩ := near φ
  have := ((e φ c).sub (e φ' c)).norm_le_of_bounded (((sum.mul_left 2).of_norm_bounded fun i => b (x φ i) (x φ' i) i).hasSum.mul_right (maj k c)) fun i => by
    rw [← sub_mul, norm_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (h.abs_le le_rfl) (abs_nonneg _)
  linarith [(le_abs_self _).trans this, mul_le_mul_of_nonneg_right (le_of_lt lt) h.nonneg, Finset.le_sup' (fun φ => c.val φ.1) m]

def high (n k : ℕ) : ℕ := (exists_high n (orders n k).weak).choose

theorem le_high (n k) : (orders n k).weak ≤ high n k := (exists_high ..).choose_spec.1

open Over (Wide val extra)
variable {n m d k : ℕ} [HasField n] {Y : Numbers (Wide n) m} {Q : Val (Wide n) → ℝ} {S : Set (Pair n × (ℕ → ℝ))} {b : ℕ → ℝ} (p : Over.Place k b S)

def strong : ℝ := maj (high n k) p.q.1.chain + maj (high (base n) k) p.q.1.det + ∑' i, (1 / 2) ^ i * |b i * p.q.2 i|

theorem order_chain : HasOrder (high n k) p.q.1.chain := (p.chain.mono (le_high ..)).1

theorem order_det : HasOrder (high (base n) k) p.q.1.det := (p.det.mono (le_high ..)).1

theorem strong_le : strong p ≤ p.weak := add_le_add_three (p.chain.mono (le_high ..)).2 (p.det.mono (le_high ..)).2 (p.sum'.tsum_le_tsum p.term_le p.sum)

theorem abs_chain_le {φ r} (s : size (high n k) φ ≤ r) : |p.q.1.chain.val φ| ≤ r * strong p :=
  ((order_chain p).abs_le s).trans (mul_le_mul_of_nonneg_left (by rw [strong]; linarith [(order_det p).nonneg, p.tsum_nonneg]) ((size_nonneg ..).trans s))

theorem abs_det_le {φ r} (s : size (high (base n) k) φ ≤ r) : |p.q.1.det.val φ| ≤ r * strong p :=
  ((order_det p).abs_le s).trans (mul_le_mul_of_nonneg_left (by rw [strong]; linarith [(order_chain p).nonneg, p.tsum_nonneg]) ((size_nonneg ..).trans s))

theorem exists_le (pos : ∀ i, 0 < b i) (φ : Wide n) : ∃ M, ∀ p : Over.Place k b S, |val p.q φ| ≤ M * strong p := by
  refine ⟨size (high n k) φ.1.1 + size (high (base n) k) φ.1.2 + ∑ i ∈ φ.2.support, |φ.2 i| / ((1 / 2) ^ i * b i), fun p => ?_⟩
  rw [add_mul, add_mul, Finset.sum_mul]
  refine (abs_add_three ..).trans (add_le_add_three (abs_chain_le p le_rfl) (abs_det_le p le_rfl) ((Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)))
  have l := p.sum'.le_tsum i fun _ _ => by positivity
  have := pos i
  rw [abs_mul, abs_of_pos this] at l
  change |φ.2 i * p.q.2 i| ≤ _
  rw [abs_mul, div_mul_eq_mul_div, mul_div_assoc]
  gcongr
  rw [le_div_iff₀ (by positivity), strong]; linarith [(order_chain p).nonneg, (order_det p).nonneg]

theorem isLimit : IsLimit (fun p : Over.Place k b S => val p.q) strong (·.weak) strong := fun ε e => by
  obtain ⟨⟨Δ, a, x⟩, Δ', c, y⟩ := And.intro ((exists_high n (orders n k).weak).choose_spec.2 ε e) ((exists_high (base n) (orders (base n) k).weak).choose_spec.2 ε e)
  obtain ⟨N, small⟩ := exists_pow_lt_of_lt_one e one_half_lt_one
  have abs (φ : Wide n) : IsPolytope fun G : Val _ => |G φ| := by
    convert (isPolytope_unit φ).sup (isPolytope_unit (-φ)) using 1; ext; simp [abs_eq_max_neg]
  refine ⟨_, (((a.comp (.inl _ _)).add (c.comp (.inr _ _))).comp (.inl (Joint n) (ℕ →₀ ℝ))).add
    (.sum (s := Finset.range N) fun i _ => abs (0, .single i ((1 / 2) ^ i * b i))), fun p => ?_⟩
  have eq (i) : |val p.q (0, .single i ((1 / 2) ^ i * b i))| = (1 / 2) ^ i * |b i * p.q.2 i| := by simp [val, extra, mul_assoc, -Finsupp.single_mul]
  have e₁ : ((val p.q).comp (.inl _ _)).comp (.inl _ _) = p.q.1.chain.val := by simp [val, Pair.val]
  have e₂ : ((val p.q).comp (.inl _ _)).comp (.inr _ _) = p.q.1.det.val := by simp [val, Pair.val]
  have tail : ∑' i, (1 / 2) ^ (i + N) * |b (i + N) * p.q.2 (i + N)| ≤ ∑' i, ε * |b i * p.q.2 i| := by
    refine Summable.tsum_le_tsum_of_inj (· + N) (add_left_injective N) (fun _ _ => by positivity) (fun i => mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
      ((summable_nat_add_iff N).2 p.sum') (p.sum.mul_left ε)
    exact (pow_le_pow_of_le_one (by simp) (by norm_num) le_add_self).trans small.le
  have pos : 0 ≤ ε * strong p := mul_nonneg e.le (add_nonneg (add_nonneg (order_chain p).nonneg (order_det p).nonneg) p.tsum_nonneg)
  simp only [Pi.add_apply, Finset.sum_apply, eq, e₁, e₂, strong, high, Over.Place.weak, tsum_mul_left] at pos tail ⊢
  constructor <;> linarith [x _ p.chain, y _ p.det, p.sum'.sum_add_tsum_nat_add N, p.sum'.sum_le_tsum (.range N) fun _ _ => by positivity]

abbrev total [Nonempty (Over.Place k b S)] (pos : ∀ i, 0 < b i) : Divisors (Over.Place k b S) :=
  divisors (E := Wide n) (val := fun p : Over.Place k b S => val p.q) (h := strong) (w := (·.weak))
    (fun p => (add_nonneg (add_nonneg (order_chain p).nonneg (order_det p).nonneg) p.tsum_nonneg).lt_of_ne' fun z : strong p = 0 =>
      p.ne_zero (AddMonoidHom.ext fun φ => by simpa [z] using (exists_le pos φ).choose_spec p)) strong_le
    (fun p c φ => by exact Over.val_smul p.q c φ) isLimit (exists_le pos)

theorem exists_large (z : Over.Sized d Y Q) (j s : ℕ) : ∃ k C, (∀ φ : Joint n, Below Y d Q (fun G => |G (φ, 0)|) (C * φ.gauge k)) ∧
    ∃ A, ∀ φ : Test (Fin n) ℝ, φ.level ^ j * φ.sobolev s ≤ A * φ.gauge k := by
  obtain ⟨k, C, below⟩ := z.old
  obtain ⟨l, A, pos, le⟩ := Test.sobolev_le (Fin n) s
  refine ⟨k + (j + l), |C|, fun φ => (below φ).mono z.polytope ?_, A, fun φ => ?_⟩
  · exact mul_le_mul (le_abs_self C) (add_le_add (Test.gauge_mono _ le_self_add) (Test.gauge_mono _ le_self_add))
      (add_nonneg (Test.gauge_nonneg ..) (Test.gauge_nonneg ..)) (abs_nonneg C)
  grw [le, ← φ.le_gauge (j := j + l) (k := l) (l := k + (j + l)) (by omega) (by omega), Test.gauge]; exact le_of_eq (by ring)

theorem exists_series {C} (q : IsPolytope Q) (below : ∀ φ : Joint n, Below Y d Q (fun G => |G (φ, 0)|) (C * φ.gauge k))
    (small : ∀ i, Below Y d Q (fun G => |G (0, .single i (b i))|) ((1 / 2) ^ i)) :
    ∃ φ, IsMajorant Y d Q φ ∧ (∀ (p : Over.Place k b S) u, HasSum (fun i => |val p.q (φ i)|) u → p.weak ≤ u) ∧ Summable fun i => (φ i).1.1.gauge k := by
  obtain ⟨φ, s, a⟩ := (orders n k).major
  obtain ⟨ψ, t, c⟩ := (orders (base n) k).major
  have z (m) : (0 : Exponent m).gauge k = 0 := Test.gauge_zero k
  let e := (Denumerable.eqv (ℕ ⊕ ℕ ⊕ ℕ)).symm
  let χ : _ → Wide n := Sum.elim (fun i => ((φ i, 0), 0)) (Sum.elim (fun i => ((0, ψ i), 0)) fun i => ((0, 0), .single i (b i)))
  let M := Sum.elim (fun i => C * (φ i).gauge k) (Sum.elim (fun i => C * (ψ i).gauge k) fun i : ℕ => (1 / 2) ^ i)
  have le (i) : Below Y d Q (fun G => |G (χ i)|) (M i) := by
    obtain i | i | i := i
    exacts [by simpa only [Joint.gauge, z, add_zero] using! below (φ i, 0), by simpa only [Joint.gauge, z, zero_add] using! below (0, ψ i), small i]
  refine ⟨χ ∘ e, ⟨q, M ∘ e, e.summable_iff.2 (.sum _ (s.mul_left C) (.sum _ (t.mul_left C) summable_geometric_two)), fun _ => le _⟩, fun p u h => ?_,
    (e.summable_iff (f := fun i => (χ i).1.1.gauge k)).2 (.sum _ s (summable_zero.congr (by simp [χ, z])))⟩
  replace h := (e.hasSum_iff (f := fun i => |val p.q (χ i)|)).1 h
  have rest := h.summable.comp_injective Sum.inr_injective
  obtain ⟨⟨x, l⟩, ⟨y, r⟩, w, new⟩ := And.intro (h.summable.comp_injective Sum.inl_injective)
    (And.intro (rest.comp_injective Sum.inl_injective) (rest.comp_injective Sum.inr_injective))
  rw [h.unique (.sum l (.sum r new)), ← add_assoc]
  simp only [Function.comp_def, χ, Sum.elim_inl, Sum.elim_inr, val, Pair.val, extra, AddMonoidHom.coprod_apply, map_zero, add_zero, zero_add,
    LinearMap.toAddMonoidHom_coe, Finsupp.linearCombination_single, smul_eq_mul] at l r new
  exact add_le_add_three ((one_mul _).ge.trans (@a p.q.1.chain x l).2) ((one_mul _).ge.trans (@c p.q.1.det y r).2) new.tsum_eq.le

end FormsAsCovers.Cover.Model.Inscribed
