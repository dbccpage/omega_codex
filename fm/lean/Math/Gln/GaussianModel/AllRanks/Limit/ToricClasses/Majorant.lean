import Gln.GaussianModel.AllRanks.Chain.Defs
import Gln.GaussianModel.AllRanks.TestFunctions.ExponentExpansion
import Gln.GaussianModel.AllRanks.Toric.Basic

noncomputable section

namespace Grand.Limit.Build

open Filter Topology

variable {n k l : ℕ} {c c' : Chain n} {M r : ℝ} {φ : Exponent n}

def size (k : ℕ) (φ : Exponent n) : ℝ := φ.val.sobolev k

theorem gauge_le_size (k) (φ : Exponent n) : φ.gauge k ≤ size k φ := le_max_left ..
theorem size_nonneg (k) (φ : Exponent n) : 0 ≤ size k φ := (Test.gauge_nonneg ..).trans (gauge_le_size k φ)
theorem size_mono (h : k ≤ l) (φ : Exponent n) : size k φ ≤ size l φ := max_le_max (Test.gauge_mono _ h) (Test.gauge_mono _ h)
theorem size_smul (a : ℝ) (φ : Exponent n) : size k (a • φ) = |a| * size k φ := by
  simp [size, Test.sobolev, Test.gauge_smul, mul_max_of_nonneg]

variable (n k) in
abbrev UnitBall := {φ : Exponent n // size k φ ≤ 1}

instance : Inhabited (UnitBall n k) := ⟨0, (show size k 0 = 0 by simpa using size_smul (n := n) (k := k) 0 0).trans_le zero_le_one⟩

def HasOrder (k : ℕ) (c : Chain n) : Prop := BddAbove (Set.range fun φ : UnitBall n k => c.val φ.1)

def maj (k : ℕ) (c : Chain n) : ℝ := ⨆ φ : UnitBall n k, c.val φ.1

theorem hasOrder_and_majorant_le (h : ∀ φ, size k φ ≤ 1 → c.val φ ≤ M) : HasOrder k c ∧ maj k c ≤ M :=
  ⟨⟨M, Set.forall_mem_range.2 fun φ => h _ φ.2⟩, ciSup_le fun φ => h _ φ.2⟩

namespace HasOrder

theorem nonneg (h : HasOrder k c) : 0 ≤ maj k c := (map_zero c.val).ge.trans (le_ciSup h default)

theorem abs_le (h : HasOrder k c) (s : size k φ ≤ r) : |c.val φ| ≤ r * maj k c := by
  refine ge_of_tendsto ((continuous_mul_const (maj k c)).continuousWithinAt (s := Set.Ioi r)) (eventually_nhdsWithin_of_forall fun t ht => ?_)
  have t0 := ((size_nonneg k φ).trans s).trans_lt ht
  have key (a : ℝ) (ha : |a| = 1) : a * c.val φ ≤ t * maj k c := by
    have := le_ciSup h ⟨(t⁻¹ * a) • φ, by rw [size_smul, abs_mul, ha, abs_inv, abs_of_pos t0, mul_one]; exact inv_mul_le_one_of_le₀ (s.trans ht.le) t0.le⟩
    rw [← inv_mul_le_iff₀ t0]; exact le_of_eq_of_le (by simp [mul_assoc]) this
  exact abs_le'.2 ⟨by simpa using key 1 (by simp), by simpa using key (-1) (by simp)⟩

theorem pos (h : HasOrder k c) (ne : c.val ≠ 0) : 0 < maj k c :=
  h.nonneg.lt_of_ne' fun e => ne (AddMonoidHom.ext fun φ => by simpa [e] using h.abs_le (φ := φ) le_rfl)

theorem map (h : HasOrder k c) (e : ∀ φ, size l φ ≤ 1 → ∃ ψ, size k ψ ≤ r ∧ c'.val φ = c.val ψ) : HasOrder l c' ∧ maj l c' ≤ r * maj k c :=
  hasOrder_and_majorant_le fun φ s => let ⟨_, a, b⟩ := e φ s; b ▸ (le_abs_self _).trans (h.abs_le a)

theorem mono (h : HasOrder k c) (le : k ≤ l) : HasOrder l c ∧ maj l c ≤ maj k c :=
  one_mul (maj k c) ▸ h.map fun φ s => ⟨φ, (size_mono le φ).trans s, rfl⟩

theorem mirror (h : HasOrder k c) : HasOrder k c.mirror ∧ maj k c.mirror ≤ 1 * maj k c :=
  h.map fun φ s => ⟨Exponent.mirror φ, (Test.sobolev_mirror_le ..).trans s, c.mirror_G _⟩

end HasOrder

theorem exists_majorant_smul (g : GL (Fin n) 𝔸) (k : ℕ) : ∃ C, ∀ c : Chain n, HasOrder k c → HasOrder k (g • c) ∧ maj k (g • c) ≤ C * maj k c :=
  let ⟨C, pos, b⟩ := Test.sobolev_act_le g⁻¹ k
  ⟨C, fun c h => h.map fun φ s => ⟨g⁻¹ • φ, (b _).trans (mul_le_of_le_one_right pos.le s), c.smul_val g φ⟩⟩

theorem hasSum_basis (B : Exponent.Basis n) (c : Chain n) (φ : Exponent n) : HasSum (fun i => B.coeff i φ * c.val (B.fn i)) (c.val φ) := by
  obtain ⟨k, C, h⟩ := c.exists_abs_G_le φ.val.level_pos.ne'
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun s => ?_) (mul_zero |C| ▸ (B.tendsto φ k).const_mul |C|))
  have d : (φ - ∑ i ∈ s, B.coeff i φ • B.fn i).level ∣ φ.level := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons i s _ ih =>
      rw [Finset.sum_cons, sub_add_eq_sub_sub_swap, sub_eq_add_neg _ (_ • _), ← neg_smul]
      obtain e | ne := eq_or_ne (B.coeff i φ) 0
      · simpa only [e, neg_zero, zero_smul, add_zero]
      · exact Test.level_add_dvd ih ((Test.level_smul_dvd ..).trans (B.level_dvd ne))
  refine le_of_eq_of_le (by simp [abs_sub_comm]) ((h _ d).trans (mul_le_mul (le_abs_self C) ?_ (Test.seminorm_nonneg ..) (abs_nonneg C)))
  exact le_mul_of_one_le_left (Test.seminorm_nonneg ..) (one_le_pow₀ (mod_cast Test.level_pos _))

variable (n k) in
theorem exists_cube : ∃ l ≥ k, ∃ ψ : ℕ → Exponent n, Summable (fun i => size k (ψ i)) ∧
    ∀ φ : UnitBall n l, ∃ a : ℕ → ℝ, (∀ i, |a i| ≤ 1) ∧ ∀ c : Chain n, HasSum (fun i => a i * c.val (ψ i)) (c.val φ.1) := by
  obtain ⟨B⟩ : Nonempty (Exponent.Basis n) := by apply Exponent.nonempty_basis
  obtain ⟨k', C₀, p₀, h₀⟩ := Test.sobolev_le (Fin n) k
  obtain ⟨a, C₁, p₁, h₁⟩ := B.gauge_le k'
  obtain ⟨l, C₂, p₂, h₂⟩ := B.coeff_le (a + 1)
  have w (i) : 0 < B.weight i := one_pos.trans_le (B.one_le i)
  refine ⟨max k l, le_max_left .., fun i => (C₂ / B.weight i ^ (a + 1)) • B.fn i,
    (B.summable.mul_left (C₂ * C₀ * C₁)).of_nonneg_of_le (fun _ => size_nonneg ..) fun i => ?_,
    fun φ => ⟨fun i => B.weight i ^ (a + 1) * B.coeff i φ.1 / C₂, fun i => ?_, fun c => (hasSum_basis B c φ.1).congr_fun fun i => ?_⟩⟩ <;> have := w i
  · rw [size_smul, abs_of_pos (by positivity)]
    exact (mul_le_mul_of_nonneg_left ((h₀ _).trans (mul_le_mul_of_nonneg_left (h₁ i) p₀.le)) (by positivity)).trans_eq (by rw [pow_succ]; field_simp)
  · rw [abs_div, abs_mul, abs_of_pos p₂, abs_of_pos (pow_pos this _), div_le_one p₂]
    exact (h₂ _ i).trans (mul_le_of_le_one_right p₂.le ((gauge_le_size ..).trans ((size_mono (le_max_right ..) _).trans φ.2)))
  · simp only [Chain.val_apply, Exponent.val_smul, map_smul, smul_eq_mul]; field_simp

variable (n k) in
theorem exists_approx : ∃ l ≥ k, ∀ ε > 0, ∃ Δ, IsPolytope Δ ∧ ∀ c : Chain n, HasOrder k c → |maj l c - Δ c.val| ≤ ε * maj k c := by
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
  rw [maj, abs_of_nonneg (sub_nonneg.2 (Finset.sup'_le _ _ fun φ _ => le_ciSup (h.mono hl).1 φ)), sub_le_iff_le_add]
  refine ciSup_le fun φ => ?_
  obtain ⟨φ', m, lt⟩ := near φ
  have := ((e φ c).sub (e φ' c)).norm_le_of_bounded (((sum.mul_left 2).of_norm_bounded fun i => b (x φ i) (x φ' i) i).hasSum.mul_right (maj k c)) fun i => by
    rw [← sub_mul, norm_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (h.abs_le le_rfl) (abs_nonneg _)
  linarith [(le_abs_self _).trans this, mul_le_mul_of_nonneg_right (le_of_lt lt) h.nonneg, Finset.le_sup' (fun φ => c.val φ.1) m]

theorem exists_exponent (hn : n ≠ 0) (k : ℕ) : ∃ l, ∃ C > 0, ∀ φ : Test (Fin n) ℝ, ∃ ψ, size k ψ ≤ φ.gauge l * C ∧ ∀ c : Chain n, c.G φ = c.val ψ := by
  obtain ⟨l, C, p, h⟩ := Test.sobolev_le (Fin n) k
  obtain ⟨l', C', p', h'⟩ := Test.sobolev_le (Fin n) 0
  have o := Test.seminorm_nonneg (Chain.origin n) l
  have o' := Test.seminorm_nonneg (Test.mirror (Chain.origin n)) l
  refine ⟨l + l', C * (1 + C' * ((Chain.origin n).seminorm l + (Test.mirror (Chain.origin n)).seminorm l)), by positivity, fun φ => ?_⟩
  refine ⟨⟨φ + (-φ 0) • Chain.origin n + (-Test.mirror φ 0) • Test.mirror (Chain.origin n), by simp [Chain.integral_origin hn],
    (Test.mirror_apply_zero _).symm.trans (by simp only [map_add, map_smul]; simp [Chain.integral_origin hn])⟩, (h _).trans ?_, by simp⟩
  have N : (1 : ℝ) ≤ φ.level := mod_cast φ.level_pos
  have s := φ.seminorm_nonneg (l + l')
  have b : φ.sobolev 0 ≤ C' * (φ.level ^ l' * φ.seminorm (l + l')) :=
    (h' φ).trans (mul_le_mul_of_nonneg_left (Test.gauge_le dvd_rfl φ.level_pos.ne' (φ.seminorm_mono (by omega))) p'.le)
  have z (ψ : Test (Fin n) ℝ) : ‖-ψ 0‖ ≤ ψ.gauge 0 := by simpa [Test.gauge] using ψ.le_seminorm 0 0
  have d : (Chain.origin n).level ∣ φ.level := by simp
  refine (mul_le_mul_of_nonneg_left (Test.gauge_le (Test.level_add_dvd (Test.level_add_dvd dvd_rfl ((Test.level_smul_dvd ..).trans d))
    ((Test.level_smul_dvd ..).trans ((Test.level_mirror_dvd _).trans d))) φ.level_pos.ne' <| (Test.seminorm_add_le ..).trans <| add_le_add
    ((Test.seminorm_add_le ..).trans (add_le_add ((φ.seminorm_mono (l.le_add_right l')).trans (le_mul_of_one_le_left s (one_le_pow₀ (n := l') N)))
      ((Test.seminorm_smul ..).trans_le (mul_le_mul_of_nonneg_right ((z _).trans ((le_max_left ..).trans b)) o))))
    ((Test.seminorm_smul ..).trans_le (mul_le_mul_of_nonneg_right ((z _).trans ((le_max_right ..).trans b)) o'))) p.le).trans_eq ?_
  rw [Test.gauge]; ring

end Grand.Limit.Build
