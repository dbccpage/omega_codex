import Gln.GaussianModel.AllRanks.Limit.ToricClasses.GaugeCompletion
import Gln.GaussianModel.AllRanks.Limit.ConvexDivisors
import Gln.GaussianModel.AllRanks.Toric.Chow

noncomputable section

namespace Grand.Limit.Build

open Pointwise
open Chow (of)

structure Model (E : Type) [AddCommGroup E] (n : ℕ) (P : Type) [Divisors P] where
  Y : Numbers E (2 * n)
  pos : 0 < n
  signed : Y.Signed
  val : P → Val E
  weak : P → ℝ
  le_weak (p : P) : majorant p ≤ weak p
  mem_units {u : P → ℝ} : u ∈ units P ↔ ∃ φ, u = fun p => val p φ
  approx {u : P → ℝ} : IsConvex u → ∀ ε > 0, ∃ Δ, IsPolytope Δ ∧ ∀ p, |u p - Δ (val p)| ≤ ε * weak p
  sees : ∃ C : ℝ, ∀ (ε : ℝ) (D : Val E → ℝ) (Δ : Fin (2 * n - 1) → Val E → ℝ), 0 < ε → IsToric D → (∀ j, IsPolytope (Δ j)) →
    (∀ p, |D (val p)| ≤ ε * weak p) → (∀ j p, |Δ j (val p)| ≤ weak p) → -(C * ε) ≤ Y.num (of D * ∏ j, of (Δ j))

variable {E P : Type} [AddCommGroup E] [Divisors P] {n k : ℕ} {D D' H : Val E → ℝ} {M M' r J : ℝ} {y : Chow E}

theorem mem_image_pow {s : Set (Val E → ℝ)} : y ∈ (of '' s) ^ k ↔ ∃ D : Fin k → Val E → ℝ, (∀ i, D i ∈ s) ∧ ∏ i, of (D i) = y := by
  rw [Set.mem_pow_iff_prod]
  refine ⟨fun ⟨f, h, e⟩ => ?_, fun ⟨D, h, e⟩ => ⟨_, fun i => ⟨_, h i, rfl⟩, e⟩⟩
  choose D a b using h
  exact ⟨D, a, by simpa only [b]⟩

namespace Model

variable (m : Model E n P)

theorem weak_pos (p : P) : 0 < m.weak p := (majorant_pos p).trans_le (m.le_weak p)

def ToricDivisorBoundedBy (D : Val E → ℝ) (M : ℝ) : Prop := ∀ p, |D (m.val p)| ≤ M * m.weak p

def Dom (D : Val E → ℝ) (M : ℝ) : Prop := ∃ Δ Δ', IsPolytope Δ ∧ IsPolytope Δ' ∧ m.ToricDivisorBoundedBy Δ M ∧ m.ToricDivisorBoundedBy Δ' M ∧ D = Δ - Δ'

theorem convex (h : IsPolytope H) : IsConvex fun p => H (m.val p) := by
  obtain ⟨s, hs, rfl⟩ := h
  exact .sup' hs fun φ _ => .of_unit (m.mem_units.2 ⟨φ, rfl⟩)

theorem weaken {u : P → ℝ} (h : SizeLE u M) (p : P) : |u p| ≤ M * m.weak p := (h p).trans (mul_le_mul_of_nonneg_left (m.le_weak p) h.nonneg)

variable {m}

theorem ToricDivisorBoundedBy.mono (h : m.ToricDivisorBoundedBy D M) (l : M ≤ M') : m.ToricDivisorBoundedBy D M' := fun p => (h p).trans (mul_le_mul_of_nonneg_right l (m.weak_pos p).le)
theorem ToricDivisorBoundedBy.zero (h : 0 ≤ M) : m.ToricDivisorBoundedBy 0 M := .mono (by simp [ToricDivisorBoundedBy]) h
theorem ToricDivisorBoundedBy.add (h : m.ToricDivisorBoundedBy D M) (h' : m.ToricDivisorBoundedBy D' M') : m.ToricDivisorBoundedBy (D + D') (M + M') := fun p => (abs_add_le _ _).trans (by linarith [h p, h' p])
theorem ToricDivisorBoundedBy.neg (h : m.ToricDivisorBoundedBy D M) : m.ToricDivisorBoundedBy (-D) M := by simpa [ToricDivisorBoundedBy] using h
theorem ToricDivisorBoundedBy.sup (h : m.ToricDivisorBoundedBy D M) (h' : m.ToricDivisorBoundedBy D' M) : m.ToricDivisorBoundedBy (D ⊔ D') M := fun p => abs_max_le_max_abs_abs.trans (max_le (h p) (h' p))
theorem ToricDivisorBoundedBy.smul (h : m.ToricDivisorBoundedBy D M) (hr : 0 ≤ r) : m.ToricDivisorBoundedBy (r • D) (r * M) := fun p => by
  simpa [abs_of_nonneg hr, mul_assoc] using mul_le_mul_of_nonneg_left (h p) hr

theorem ToricDivisorBoundedBy.dom (h : m.ToricDivisorBoundedBy H M) (p : IsPolytope H) (hM : 0 ≤ M) : m.Dom H M := ⟨H, 0, p, .zero, h, .zero hM, (sub_zero _).symm⟩
theorem Dom.zero (h : 0 ≤ M) : m.Dom 0 M := (ToricDivisorBoundedBy.zero h).dom .zero h
theorem Dom.toric (h : m.Dom D M) : IsToric D := let ⟨_, _, a, b, _, _, e⟩ := h; ⟨_, _, a, b, e⟩
theorem Dom.mono (h : m.Dom D M) (l : M ≤ M') : m.Dom D M' := let ⟨_, _, a, b, c, d, e⟩ := h; ⟨_, _, a, b, c.mono l, d.mono l, e⟩
theorem Dom.neg (h : m.Dom D M) : m.Dom (-D) M := let ⟨_, _, a, b, c, d, e⟩ := h; ⟨_, _, b, a, d, c, by simp [e]⟩

theorem Dom.add (h : m.Dom D M) (h' : m.Dom D' M') : m.Dom (D + D') (M + M') :=
  let ⟨_, _, a, b, c, d, e⟩ := h; let ⟨_, _, a', b', c', d', e'⟩ := h'; ⟨_, _, a.add a', b.add b', c.add c', d.add d', by rw [e, e']; abel⟩

theorem Dom.sup (h : m.Dom D M) (h' : m.Dom D' M') : m.Dom (D ⊔ D') (M + M') :=
  let ⟨_, _, a, b, c, d, e⟩ := h; let ⟨_, _, a', b', c', d', e'⟩ := h'
  ⟨_, _, (a.add b').sup (b.add a'), b.add b', (c.add d').sup (d.add c'), d.add d', by simp [e, e', sup_sub]⟩

theorem Dom.dominates (h : m.Dom D M) : ∃ H, m.ToricDivisorBoundedBy H (M + M) ∧ Toric.Dominates H D :=
  let ⟨_, _, a, b, c, d, e⟩ := h; ⟨_, c.add d, by simpa [e] using a.add a, by simpa [e] using b.add b⟩

variable [Module ℚ E]

theorem Dom.smul (h : m.Dom D M) {q : ℚ} (hq : 0 ≤ q) : m.Dom ((q : ℝ) • D) (q * M) :=
  let ⟨_, _, a, b, c, d, e⟩ := h; ⟨_, _, a.ratCast_smul hq, b.ratCast_smul hq, c.smul (mod_cast hq), d.smul (mod_cast hq), by rw [e, smul_sub]⟩

theorem Dom.exists_smul (h : m.Dom D M) (hM : 0 < M) : ∃ q : ℝ, ∃ D', |q| ≤ 2 * M ∧ of D = q • of D' ∧ m.Dom D' 1 ∧ ∀ r ≥ 0, m.ToricDivisorBoundedBy D (M * r) → m.ToricDivisorBoundedBy D' r := by
  obtain ⟨q, a, b⟩ := exists_rat_btwn (lt_two_mul_self hM)
  have q0 := hM.trans a
  have i : 0 ≤ q⁻¹ := inv_nonneg.2 (mod_cast q0.le)
  have l : ((q⁻¹ : ℚ) : ℝ) * M ≤ 1 := by push_cast; exact inv_mul_le_one_of_le₀ a.le q0.le
  refine ⟨q, _, (abs_of_pos q0).trans_le b.le, ?_, (h.smul i).mono l, fun r hr e => (e.smul (mod_cast i)).mono (by nlinarith)⟩
  rw [Chow.of_ratCast_smul h.toric, Rat.cast_inv, smul_inv_smul₀ q0.ne']

variable (m)

def ball : Set (Chow E) := of '' {D | m.Dom D 1}

def terms : Set (Chow E) := {x | ∃ (k : ℕ) (c J : ℝ) (D : Val E → ℝ) (y : Chow E), 1 ≤ J ∧ m.Dom D 1 ∧ m.ToricDivisorBoundedBy D (J ^ (2 * n + 2))⁻¹ ∧ y ∈ m.ball ^ k ∧
  (k < 2 * n + 2 → |c| ≤ J ^ (k + 1)) ∧ x = c • (of D * y)}

omit [Module ℚ E] in
theorem mul_mem_terms {x x' : Chow E} (h : x ∈ m.terms) (h' : x' ∈ m.terms) : x * x' ∈ m.terms := by
  obtain ⟨k, c, J, D, y, o, d, l, hy, b, rfl⟩ := h
  obtain ⟨k', c', J', D', y', o', d', l', hy', b', rfl⟩ := h'
  wlog le : J' ≤ J generalizing k c J D y k' c' J' D' y'
  · exact mul_comm (c • (of D * y)) _ ▸ this k' c' J' D' y' o' d' l' hy' b' k c J D y o d l hy b (le_of_not_ge le)
  refine ⟨k + k' + 1, c * c', J, D, y * y' * of D', o, d, l, ?_, fun s => ?_, by rw [smul_mul_smul]; congr 1; ring⟩
  · rw [pow_succ, pow_add]; exact Set.mul_mem_mul (Set.mul_mem_mul hy hy') ⟨D', d', rfl⟩
  · calc _ ≤ J ^ (k + 1) * J ^ (k' + 1) := by rw [abs_mul]; gcongr; exacts [b (by omega), (b' (by omega)).trans (by gcongr)]
      _ = _ := by ring

def monoid : Submonoid (Chow E) where
  carrier := insert 1 m.terms
  one_mem' := .inl rfl
  mul_mem' := by rintro x y (rfl | a) (rfl | b) <;> simp [*, m.mul_mem_terms]

variable {m} in
theorem Dom.exists_term (h : m.Dom D M) (hM : 0 < M) (hJ : 1 ≤ J) (l : m.ToricDivisorBoundedBy D (M / J ^ (2 * n + 2))) :
    ∃ s ∈ m.monoid, ∃ c : ℝ, |c| ≤ 2 * M / J ∧ of D = c • s := by
  obtain ⟨q, D', a, e, d, k⟩ := h.exists_smul hM
  have J0 : 0 < J := one_pos.trans_le hJ
  refine ⟨_, .inr ⟨0, J, J, D', 1, hJ, d, k _ (by positivity) l, rfl, by simp [abs_of_pos J0], rfl⟩, q / J, ?_, by simp [e, smul_smul, J0.ne']⟩
  rw [abs_div, abs_of_pos J0]; gcongr

def gauge : Gauge (Chow E) where
  e := 2 * n + 2
  e_pos := by omega
  S := m.monoid
  span x := by
    rw [← m.monoid.closure_eq, ← Algebra.adjoin_eq_span, Subalgebra.mem_toSubmodule]
    refine Chow.induction x (fun _ _ => add_mem) fun c k Δ h => Subalgebra.smul_mem _ (prod_mem fun i _ => ?_) c
    obtain ⟨M, hM⟩ := (m.convex (h i)).exists_size
    have l : m.ToricDivisorBoundedBy (Δ i) (max M 1) := m.weaken (hM.mono (le_max_left ..))
    obtain ⟨s, hs, c, -, e⟩ := (l.dom (h i) (by positivity)).exists_term (by positivity) le_rfl (by simpa)
    exact e ▸ Subalgebra.smul_mem _ (Algebra.subset_adjoin hs) c

variable {m} in
theorem Dom.norm_le (h : m.Dom D M) (hM : 0 < M) (hJ : 1 ≤ J) (l : m.ToricDivisorBoundedBy D (M / J ^ (2 * n + 2))) : ‖m.gauge.inc (of D)‖ ≤ (2 * M / J) ^ m.gauge.σ :=
  let ⟨_, hs, c, b, e⟩ := h.exists_term hM hJ l; e ▸ (m.gauge.norm_inc_le hs c).trans (Real.rpow_le_rpow (abs_nonneg _) b m.gauge.σ_pos.le)

omit [Module ℚ E] in
theorem num_eq_zero (hy : y ∈ m.ball ^ k) (h : k + 1 ≠ 2 * n) : m.Y.num (of D * y) = 0 := by
  obtain ⟨F, -, rfl⟩ := mem_image_pow.1 hy
  simpa [Fin.prod_univ_succ] using m.Y.graded (Fin.cons D F) h

omit [Module ℚ E] in
theorem abs_le_of_polytopes (f : Chow E →ₗ[ℝ] ℝ) (h : ∀ y ∈ (of '' {Δ | IsPolytope Δ ∧ m.ToricDivisorBoundedBy Δ 1}) ^ k, |f y| ≤ M) (hy : y ∈ m.ball ^ k) :
    |f y| ≤ 2 ^ k * M := by
  induction k generalizing f y with
  | zero => simpa using h y hy
  | succ k ih =>
    obtain ⟨y, hy, _, ⟨_, ⟨Δ, Δ', a, b, c, d, rfl⟩, rfl⟩, rfl⟩ := hy
    have key (Δ) (a : IsPolytope Δ) (c : m.ToricDivisorBoundedBy Δ 1) : |f (y * of Δ)| ≤ 2 ^ k * M :=
      ih (f ∘ₗ .mulRight ℝ (of Δ)) (fun y hy => h _ (Set.mul_mem_mul hy ⟨Δ, ⟨a, c⟩, rfl⟩)) hy
    simp only [Chow.of_sub a.toric b.toric, mul_sub, map_sub, pow_succ]
    exact (abs_sub _ _).trans (by linarith [key Δ a c, key Δ' b d])

omit [Module ℚ E] in
theorem abs_num_le : ∃ C ≥ 1, ∀ {D r k y}, 0 < r → m.ToricDivisorBoundedBy D r → y ∈ m.ball ^ k → |m.Y.num (of D * y)| ≤ C * r := by
  obtain ⟨C, hC⟩ := m.sees
  refine ⟨2 ^ (2 * n - 1) * max C 1, one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) (le_max_right ..), fun {D r k y} hr l hy => ?_⟩
  by_cases t : IsToric D
  swap
  · rw [Chow.of_eq_zero_of_not_isToric t, zero_mul, map_zero, abs_zero]; positivity
  obtain rfl | h : k = 2 * n - 1 ∨ k + 1 ≠ 2 * n := by omega
  swap
  · rw [m.num_eq_zero hy h, abs_zero]; positivity
  refine (m.abs_le_of_polytopes (M := C * r) (m.Y.num ∘ₗ .mulLeft ℝ (of D)) (fun y hy => ?_) hy).trans (by rw [mul_assoc]; gcongr; exact le_max_left ..)
  obtain ⟨Δ, h, rfl⟩ := mem_image_pow.1 hy
  have s (j p) := ((h j).2 p).trans_eq (one_mul _)
  exact abs_le.2 ⟨hC r D Δ hr t (fun j => (h j).1) l s, by simpa using hC r (-D) Δ hr t.neg (fun j => (h j).1) l.neg s⟩

theorem exists_num : ∃ F : m.gauge.Ring →L[ℂ] ℂ, ∀ x, F (m.gauge.inc x) = m.Y.num x := by
  obtain ⟨C, o, hC⟩ := m.abs_num_le
  refine m.gauge.exists_num m.Y.num (M := max |m.Y.num 1| C) ?_
  rintro _ (rfl | ⟨k, c, J, D, y, hJ, -, l, hy, b, rfl⟩)
  · exact le_max_left ..
  rw [map_smul, smul_eq_mul, abs_mul]
  obtain h | h := ne_or_eq (k + 1) (2 * n)
  · simp [m.num_eq_zero hy h]
  refine le_max_of_le_right <| (mul_le_mul ((b (by omega)).trans (pow_le_pow_right₀ hJ (by omega : k + 1 ≤ 2 * n + 2))) (hC (by positivity) l hy)
    (abs_nonneg _) (by positivity)).trans_eq (by field_simp)

def deg (H D : Val E → ℝ) : ℝ := m.Y.num (of D * of H ^ (2 * n - 1))

theorem deg_le : ∃ C ≥ 1, ∀ {H D M r}, IsPolytope H → 1 ≤ M → m.ToricDivisorBoundedBy H M → 0 < r → m.ToricDivisorBoundedBy D (r ^ 2) → m.deg H D ≤ (C * M ^ n * r) ^ 2 := by
  obtain ⟨C, o, hC⟩ := m.abs_num_le
  refine ⟨C * 2 ^ n, one_le_mul_of_one_le_of_one_le o (one_le_pow₀ one_le_two), fun {H D M r} p hM l hr d => ?_⟩
  obtain ⟨q, H', a, e, b, -⟩ := (l.dom p (by linarith)).exists_smul (by linarith)
  rw [deg, e, smul_pow, mul_smul_comm, map_smul, smul_eq_mul]
  calc _ ≤ |q| ^ (2 * n - 1) * |m.Y.num (of D * of H' ^ (2 * n - 1))| := by rw [← abs_pow, ← abs_mul]; exact le_abs_self _
    _ ≤ (2 * M) ^ (2 * n - 1) * (C * r ^ 2) := by gcongr; exact hC (by positivity) d (Set.pow_mem_pow ⟨H', b, rfl⟩)
    _ ≤ (2 * M) ^ (2 * n) * (C ^ 2 * r ^ 2) := by gcongr; exacts [by linarith, by omega, le_self_pow₀ o two_ne_zero]
    _ = _ := by ring

end Model

end Grand.Limit.Build
