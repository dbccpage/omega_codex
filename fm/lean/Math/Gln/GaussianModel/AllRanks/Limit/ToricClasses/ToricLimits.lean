import Gln.GaussianModel.AllRanks.Limit.ToricClasses.ToricDivisors
import Gln.GaussianModel.AllRanks.Limit.TameDivisors

noncomputable section

namespace Grand.Limit.Build.Model

open Filter Topology
open Chow (of)

variable {E P A : Type} [AddCommGroup E] [Divisors P] {n k : ℕ} (m : Model E n P) {u v : P → ℝ} {M M' J : ℝ}

def Near (u : P → ℝ) (D : Val E → ℝ) (M J : ℝ) : Prop := m.Dom D (M * J) ∧ ∀ p, |u p - D (m.val p)| ≤ M * (m.weak p / J ^ (4 * n + 4))

def Approx (u : P → ℝ) (D : ℕ → Val E → ℝ) : Prop := ∃ M > 0, ∀ j, m.Near u (D j) M (2 ^ j)

variable {m}

section Near
variable {D D' : Val E → ℝ}

theorem Dom.le (h : m.Dom D M) : m.ToricDivisorBoundedBy D (M + M) := let ⟨_, _, _, _, c, d, e⟩ := h; e ▸ c.add d.neg

theorem Near.neg (h : m.Near u D M J) : m.Near (-u) (-D) M J := ⟨h.1.neg, fun p => by simpa [abs_sub_comm, neg_add_eq_sub] using h.2 p⟩

theorem Near.add (h : m.Near u D M J) (h' : m.Near v D' M' J) : m.Near (u + v) (D + D') (M + M') J :=
  ⟨add_mul M M' J ▸ h.1.add h'.1, fun p => (abs_add_sub_add_le ..).trans (by linarith [h.2 p, h'.2 p])⟩
where abs_add_sub_add_le (a b c d : ℝ) : |a + b - (c + d)| ≤ |a - c| + |b - d| := dist_add_add_le a b c d

theorem Near.sub (h : m.Near u D M J) (h' : m.Near v D' M' J) : m.Near (u - v) (D - D') (M + M') J := h.add h'.neg

theorem Near.sup (h : m.Near u D M J) (h' : m.Near v D' M' J) : m.Near (u ⊔ v) (D ⊔ D') (M + M') J :=
  ⟨add_mul M M' J ▸ h.1.sup h'.1, fun p => (abs_max_sub_max_le_max ..).trans <|
    (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _)).trans (by linarith [h.2 p, h'.2 p])⟩

variable (m) in
theorem near_convex (h : IsConvex u) (s : SizeLE u (M * J)) (hM : 0 < M) (hJ : 1 ≤ J) : ∃ Δ, IsPolytope Δ ∧ m.Near u Δ (2 * M) J := by
  obtain ⟨Δ, p, e⟩ := m.approx h (M / J ^ (4 * n + 4)) (by positivity)
  have l : M / J ^ (4 * n + 4) ≤ M * J := (div_le_self hM.le (one_le_pow₀ hJ)).trans (le_mul_of_one_le_right hM.le hJ)
  refine ⟨Δ, p, ToricDivisorBoundedBy.dom (fun p => ?_) p (by positivity), fun p => ?_⟩
  · linarith [e p, m.weaken s p, abs_sub_abs_le_abs_sub (Δ (m.val p)) (u p), abs_sub_comm (u p) (Δ (m.val p)), mul_le_mul_of_nonneg_right l (m.weak_pos p).le]
  · have := (e p).trans_eq (div_mul_eq_mul_div .. |>.trans (mul_div_assoc ..))
    linarith [(abs_nonneg _).trans this]

variable (m) in
theorem near_tame (h : TameLE (4 * n + 4) u M) (hM : 0 < M) (hJ : 1 ≤ J) : ∃ D, m.Near u D (7 * M) J := by
  obtain ⟨v, ⟨a, H, b, d⟩, e⟩ := h J hJ
  obtain ⟨Δ, -, x⟩ := m.near_convex (M := 2 * M) d.1 ((b.add a).mono (by linarith)) (by positivity) hJ
  obtain ⟨Δ', -, y⟩ := m.near_convex d.convex b hM hJ
  refine ⟨_, (x.sub y).1.mono (by gcongr; linarith), fun p => (abs_sub_le _ (v p) _).trans ?_⟩
  have := (x.sub y).2 p
  rw [Pi.sub_apply, add_sub_cancel_left] at this
  exact (add_le_add (m.weaken e p) this).trans_eq (by ring)

end Near

variable {D D' : ℕ → Val E → ℝ}

namespace Approx

theorem toric (h : m.Approx u D) (j) : IsToric (D j) := let ⟨_, _, a⟩ := h; (a j).1.toric
theorem neg (h : m.Approx u D) : m.Approx (-u) (-D) := let ⟨M, a, b⟩ := h; ⟨M, a, fun j => (b j).neg⟩
theorem add (h : m.Approx u D) (h' : m.Approx v D') : m.Approx (u + v) (D + D') :=
  let ⟨_, a, b⟩ := h; let ⟨_, a', b'⟩ := h'; ⟨_, add_pos a a', fun j => (b j).add (b' j)⟩
theorem sub (h : m.Approx u D) (h' : m.Approx v D') : m.Approx (u - v) (D - D') := h.add h'.neg
theorem sup (h : m.Approx u D) (h' : m.Approx v D') : m.Approx (u ⊔ v) (D ⊔ D') :=
  let ⟨_, a, b⟩ := h; let ⟨_, a', b'⟩ := h'; ⟨_, add_pos a a', fun j => (b j).sup (b' j)⟩
theorem inf (h : m.Approx u D) (h' : m.Approx v D') : m.Approx (u ⊓ v) (D ⊓ D') := by simpa [neg_sup] using (h.neg.sup h'.neg).neg

theorem const {Δ : Val E → ℝ} (h : IsPolytope Δ) : m.Approx (fun p => Δ (m.val p)) fun _ => Δ := by
  obtain ⟨M, s⟩ := (m.convex h).exists_size
  have := s.nonneg
  refine ⟨M + 1, by positivity, fun j => ⟨(ToricDivisorBoundedBy.dom (m.weaken s) h this).mono (by nlinarith [one_le_pow₀ (M₀ := ℝ) (n := j) one_le_two]), fun p => ?_⟩⟩
  have := m.weak_pos p
  rw [sub_self, abs_zero]; positivity

theorem zero : m.Approx 0 0 := const .zero

theorem sum {s : Finset A} {u : A → P → ℝ} {D : A → ℕ → Val E → ℝ} (h : ∀ a, m.Approx (u a) (D a)) : m.Approx (∑ a ∈ s, u a) (∑ a ∈ s, D a) := by
  induction s using Finset.cons_induction with
  | empty => exact zero
  | cons a s _ ih => simpa only [Finset.sum_cons] using (h a).add ih

theorem inf' {s : Finset A} (hs : s.Nonempty) {u : A → P → ℝ} {D : A → ℕ → Val E → ℝ} (h : ∀ a, m.Approx (u a) (D a)) :
    m.Approx (s.inf' hs u) (s.inf' hs D) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => exact h a
  | cons a s _ hs ih => simpa only [Finset.inf'_cons hs] using (h a).inf ih

theorem eventually (h : m.Approx u D) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ j in atTop, ∀ p, |u p - D j (m.val p)| ≤ ε * m.weak p := by
  obtain ⟨M, -, b⟩ := h
  have t := ((tendsto_pow_atTop (n := 4 * n + 4) (by omega)).comp (tendsto_pow_atTop_atTop_of_one_lt (r := (2 : ℝ)) one_lt_two)).const_div_atTop M
  exact (t.eventually_le_const hε).mono fun j l p => ((b j).2 p).trans <| (mul_le_mul_of_nonneg_right l (m.weak_pos p).le).trans_eq' (by simp; ring)

end Approx

variable (m) in
theorem approx_convex (h : IsConvex u) : ∃ Δ, m.Approx u Δ ∧ ∀ j, IsPolytope (Δ j) := by
  obtain ⟨M, s⟩ := h.exists_size
  choose Δ a b using fun j : ℕ => m.near_convex (M := max M 1) (J := 2 ^ j) h
    (s.mono ((le_max_left ..).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ one_le_two)))) (by positivity) (one_le_pow₀ one_le_two)
  exact ⟨Δ, ⟨_, by positivity, b⟩, a⟩

variable (m) in
theorem approx_tame (h : Tame u) : ∃ D, m.Approx u D := by
  obtain ⟨M, t⟩ := tame_iff.1 h (4 * n + 4)
  choose D a using fun j : ℕ => m.near_tame (J := 2 ^ j) (t.mono (le_max_left M 1)) (by positivity) (one_le_pow₀ one_le_two)
  exact ⟨D, _, by positivity, a⟩

variable [Module ℚ E]

theorem Near.norm_le {D : Val E → ℝ} {j : ℕ} (h : m.Near 0 D M (2 ^ j)) (hM : 0 < M) :
    ‖m.gauge.inc (of D)‖ ≤ (2 * M) ^ m.gauge.σ * (2⁻¹ ^ m.gauge.σ) ^ j := by
  have o : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ one_le_two
  refine (h.1.norm_le (J := (2 ^ j) ^ 2) (by positivity) (one_le_pow₀ o) fun p => ?_).trans_eq ?_
  · have := h.2 p
    rw [Pi.zero_apply, zero_sub, abs_neg] at this
    exact (this.trans (le_mul_of_one_le_right ((abs_nonneg _).trans this) o)).trans_eq (by rw [← pow_mul _ 2, show 2 * (2 * n + 2) = 4 * n + 4 by ring]; field_simp)
  · rw [Real.rpow_pow_comm (by norm_num), ← Real.mul_rpow (by positivity) (by positivity), inv_pow]; congr 1; field_simp

variable (m)

private theorem ratio_lt : (2⁻¹ : ℝ) ^ m.gauge.σ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) m.gauge.σ_pos

theorem exists_limit (hM : 0 < M) : ∃ C, ∀ u (D : ℕ → Val E → ℝ), (∀ j, m.Near u (D j) M (2 ^ j)) →
    ∃ x, ‖x‖ ≤ C ∧ Tendsto (fun j => m.gauge.inc (of (D j))) atTop (𝓝 x) := by
  refine ⟨(2 * (M + M) / 1) ^ m.gauge.σ + (2 * (M + 2 * M)) ^ m.gauge.σ / (1 - 2⁻¹ ^ m.gauge.σ), fun u D h => ?_⟩
  have d (j) : dist (m.gauge.inc (of (D j))) (m.gauge.inc (of (D (j + 1)))) ≤ (2 * (M + 2 * M)) ^ m.gauge.σ * (2⁻¹ ^ m.gauge.σ) ^ j := by
    rw [dist_eq_norm, ← map_sub, ← Chow.of_sub (h _).1.toric (h _).1.toric]
    refine Near.norm_le (sub_self u ▸ (h j).sub ⟨(h _).1.mono (le_of_eq (by ring)), fun p => ((h _).2 p).trans ?_⟩) (by positivity)
    have := m.weak_pos p
    gcongr <;> linarith
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _ m.ratio_lt d)
  have z : m.Dom (D 0) M := by simpa using (h 0).1
  exact ⟨x, (norm_le_norm_add_const_of_dist_le ((dist_comm ..).trans_le (dist_le_of_le_geometric_of_tendsto₀ _ _ m.ratio_lt d hx))).trans
    (add_le_add ((z.mono (by linarith)).norm_le (M := M + M) (by positivity) le_rfl (by simpa using z.le)) le_rfl), hx⟩

def lim (u : P → ℝ) : m.gauge.Ring := Classical.epsilon fun x => ∃ D, m.Approx u D ∧ Tendsto (fun j => m.gauge.inc (of (D j))) atTop (𝓝 x)

variable {m} in
theorem Approx.tendsto (h : m.Approx u D) : Tendsto (fun j => m.gauge.inc (of (D j))) atTop (𝓝 (m.lim u)) := by
  obtain ⟨D', h', t⟩ : ∃ D, m.Approx u D ∧ Tendsto (fun j => m.gauge.inc (of (D j))) atTop (𝓝 (m.lim u)) :=
    Classical.epsilon_spec (p := fun x => ∃ D, m.Approx u D ∧ Tendsto (fun j => m.gauge.inc (of (D j))) atTop (𝓝 x)) <|
      let ⟨_, a, b⟩ := h; let ⟨_, c⟩ := m.exists_limit a; let ⟨x, _, t⟩ := c u D b; ⟨x, D, h, t⟩
  obtain ⟨M, a, b⟩ := sub_self u ▸ h.sub h'
  have z := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) m.ratio_lt).const_mul ((2 * M) ^ m.gauge.σ)
  rw [mul_zero] at z
  simpa [Chow.of_sub (h.toric _) (h'.toric _)] using (squeeze_zero_norm (fun j => (b j).norm_le a) z).add t

variable {m} in
theorem tendsto_prod [Fintype A] {u : A → P → ℝ} {D : A → ℕ → Val E → ℝ} (h : ∀ a, m.Approx (u a) (D a)) :
    Tendsto (fun j => m.gauge.inc (∏ a, of (D a j))) atTop (𝓝 (∏ a, m.lim (u a))) := by
  simpa only [map_prod] using tendsto_finsetProd _ fun a _ => (h a).tendsto

theorem lim_polytope {Δ : Val E → ℝ} (h : IsPolytope Δ) : m.lim (fun p => Δ (m.val p)) = m.gauge.inc (of Δ) :=
  tendsto_nhds_unique (Approx.const h).tendsto tendsto_const_nhds

theorem lim_unit (h : u ∈ units P) : m.lim u = 0 := by
  obtain ⟨φ, rfl⟩ := m.mem_units.1 h
  simpa using m.lim_polytope (isPolytope_unit φ)

theorem lim_add (h : Tame u) (h' : Tame v) : m.lim (u + v) = m.lim u + m.lim v :=
  let ⟨_, a⟩ := m.approx_tame h; let ⟨_, b⟩ := m.approx_tame h'
  tendsto_nhds_unique (a.add b).tendsto (by simpa [Chow.of_add (a.toric _) (b.toric _)] using a.tendsto.add b.tendsto)

theorem norm_lim (M : ℝ) : ∃ C, ∀ u : P → ℝ, TameLE (4 * n + 4) u M → ‖m.lim u‖ ≤ C := by
  have pos : 0 < 7 * max M 1 := by positivity
  refine (m.exists_limit pos).imp fun C h u t => ?_
  choose D a using fun j : ℕ => m.near_tame (J := 2 ^ j) (t.mono (le_max_left M 1)) (by positivity) (one_le_pow₀ one_le_two)
  obtain ⟨x, l, e⟩ := h u D a
  exact tendsto_nhds_unique e (Approx.tendsto ⟨_, pos, a⟩) ▸ l

theorem lim_smul (c : ℝ) (h : Tame u) : m.lim (c • u) = (c : ℂ) • m.lim u := by
  obtain ⟨M, t⟩ := tame_iff.1 h (4 * n + 4)
  obtain ⟨C, hC⟩ := m.norm_lim M
  let f : ℝ →+ m.gauge.Ring := .mk' (fun c => m.lim (c • u) - (c : ℂ) • m.lim u) fun a b => by
    rw [add_smul, m.lim_add (u := a • u) (v := b • u) (h.smul a) (h.smul b), Complex.ofReal_add, add_smul]; abel
  have z (k : ℤ) : f k = 0 := by rw [← zsmul_one, map_zsmul]; simp [f]
  have b (x : ℝ) : ‖f x‖ ≤ C + 1 * ‖m.lim u‖ := by
    have l : |Int.fract x| ≤ 1 := Int.abs_fract.trans_le (Int.fract_lt_one x).le
    rw [← Int.fract_add_floor x, map_add, z, add_zero]
    exact norm_sub_le_of_le (hC _ ((t.const_mul _).mono (mul_le_of_le_one_left t.nonneg l))) <| (m.gauge.norm_smul_le ..).trans <|
      mul_le_mul_of_nonneg_right (Real.rpow_le_one (norm_nonneg _) (by rwa [Complex.norm_real]) m.gauge.σ_pos.le) (norm_nonneg _)
  have s := ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).rpow_const (.inr m.gauge.σ_pos.le)).mul_const (C + 1 * ‖m.lim u‖)
  rw [Real.zero_rpow m.gauge.σ_pos.ne', zero_mul] at s
  refine sub_eq_zero.1 (norm_le_zero_iff.1 (ge_of_tendsto s ((eventually_ne_atTop 0).mono fun k hk => ?_)))
  calc ‖f c‖ = ‖(k : ℂ)⁻¹ • f (k • c)‖ := by rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ (mod_cast hk)]
    _ ≤ _ := (m.gauge.norm_smul_le ..).trans (by rw [norm_inv, Complex.norm_natCast]; gcongr; exact b _)

theorem lim_apart {u : Fin k → P → ℝ} (t : ∀ i, Tame (u i)) (pos : ∀ i, 0 ≤ u i) (h : ∀ p, ∃ i, u i p = 0) : ∏ i, m.lim (u i) = 0 := by
  choose D a using fun i => m.approx_tame (t i)
  have ne : (Finset.univ : Finset (Fin k)).Nonempty := let ⟨p⟩ := Divisors.nonempty P; ⟨(h p).choose, Finset.mem_univ _⟩
  have z : Finset.univ.inf' ne u = 0 :=
    le_antisymm (fun p => let ⟨i, e⟩ := h p; (Finset.inf'_le u (Finset.mem_univ i) p).trans e.le) (Finset.le_inf' _ _ fun i _ => pos i)
  have l := tendsto_prod fun i => (a i).sub (Approx.inf' ne a)
  simp only [z, sub_zero] at l
  refine tendsto_nhds_unique l (tendsto_const_nhds.congr fun j => ?_)
  rw [Chow.prod_eq_zero fun G => (Finset.exists_mem_eq_inf' ne fun i => D i j G).imp fun i e => ⟨e.1, by simp [e.2]⟩, map_zero]

def num : m.gauge.Ring →L[ℂ] ℂ := m.exists_num.choose

theorem num_inc (x) : m.num (m.gauge.inc x) = m.Y.num x := m.exists_num.choose_spec x

variable {m} in
theorem tendsto_num {x : ℕ → Chow E} {y} (h : Tendsto (fun j => m.gauge.inc (x j)) atTop (𝓝 y)) : Tendsto (fun j => m.Y.num (x j)) atTop (𝓝 (m.num y).re) :=
  (((Complex.continuous_re.comp m.num.continuous).tendsto y).comp h).congr fun _ => by simp [num_inc]

theorem num_star (x) : m.num (star x) = star (m.num x) :=
  m.gauge.induction (isClosed_eq (m.num.continuous.comp' continuous_star) m.num.continuous.star) (by simp [num_inc]) (by simp +contextual) x

theorem graded {u : Fin k → P → ℝ} (t : ∀ i, Tame (u i)) (h : k ≠ 2 * n) : m.num (∏ i, m.lim (u i)) = 0 := by
  choose D a using fun i => m.approx_tame (t i)
  exact tendsto_nhds_unique ((m.num.continuous.tendsto _).comp (tendsto_prod a)) <|
    tendsto_const_nhds.congr fun j => by rw [Function.comp_apply, num_inc, m.Y.graded _ h]; rfl

theorem nonneg {H : Fin k → P → ℝ} (t : Tame u) (pos : 0 ≤ u) (h : ∀ i, IsConvex (H i)) : 0 ≤ (m.num (m.lim u * ∏ i, m.lim (H i))).re := by
  obtain ⟨D, d⟩ := m.approx_tame t
  choose Δ a p using fun i => m.approx_convex (h i)
  have l := (d.sup .zero).tendsto.mul (tendsto_prod a)
  simp only [← map_mul, sup_eq_left.2 pos] at l
  exact ge_of_tendsto' (tendsto_num l) fun j => m.Y.nonneg le_sup_right fun i => p i j

theorem nonneg_convex {H : Fin k → P → ℝ} (h : ∀ i, IsConvex (H i)) : 0 ≤ (m.num (∏ i, m.lim (H i))).re := by
  obtain ne | rfl := ne_or_eq k (2 * n)
  · rw [m.graded (fun i => (h i).tame) ne]; rfl
  choose Δ a p using fun i => m.approx_convex (h i)
  exact ge_of_tendsto' (tendsto_num (tendsto_prod a)) fun j => m.Y.prod_nonneg ⟨⟨0, by have := m.pos; omega⟩, Finset.mem_univ _⟩ fun i _ => p i j

end Grand.Limit.Build.Model
