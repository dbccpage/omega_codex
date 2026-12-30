import Gln.GaussianModel.FormsAsCovers.Boundary.TriangularPlaces.PeriodBound

noncomputable section
namespace FormsAsCovers.Boundary.Bars
open Grand Grand.𝔸 Grand.Chain Grand.Chain.Blocks MeasureTheory Set Filter Topology
variable {n k N : ℕ} {c : Chain n} {ε a s : ℝ} {t : Fin n → Fin n → 𝔸} {y d : Fin n → ℝ}

theorem reparam_scale_two_sub_le (z : c.z = 0) (s) : bumpMass c (c.fwd.scale 2 s) - bumpMass c s ≤ c.upto s (shrink 2 (standardBump n) - standardBump n) := by
  have := c.anomaly_nat two_ne_zero
  rw [z, Nat.cast_ofNat] at this
  rw [map_sub, upto_shrink _ two_ne_zero, isPositiveDefiniteBump_box_one.zero, bumpMass, bumpMass]; linarith [c.fibreWeight_nonneg 2]

theorem isBall_of_clean (w : Whole c) (z : c.z = 0) (std : ∀ i : Fin n, i < k → Std (slack n) 2 i (t i)) (born : ∀ i : Fin n, i < k → t i ∈ points c (y i))
    (clean : ∀ i : Fin n, i < k → Disjoint (points c (y i)) (triangularExceptionalSet n i)) (no : Disjoint (points c s) (triangularExceptionalSet n k)) (le : a ≤ s) : IsBall c.fwd.1 a := by
  refine (w.fwd a).resolve_right ?_
  rintro ⟨g, hm, r, rfl⟩
  have T : Tendsto (fun r => period c 2 (g.ρ r)) atBot (𝓝 0) := by
    obtain T | ⟨σ, T⟩ := tendsto_atBot_of_monotone g.mono.monotone
    · exact squeeze_zero (fun _ => period_nonneg ..) (fun r => by rw [period_gap, ← scale_two]; exact reparam_scale_two_sub_le z _)
        ((c.tendsto_upto_atBot (φ := shrink 2 (standardBump n) - standardBump n) (by simp [shrink_apply])).comp T)
    have T := ((continuous_bumpMass c).tendsto σ).comp T
    simpa [period_gap] using (T.comp (tendsto_atBot_add_const_right _ (Real.log 2) tendsto_id)).sub T
  replace no := no.mono_left (points_mono c le)
  clear le
  induction k using Nat.strong_induction_on generalizing r with | _ k ih
  by_cases! ex : ∃ i : Fin n, i < k ∧ ∃ r, g.ρ r ≤ y i
  · obtain ⟨i, lt, r, le⟩ := ex
    exact ih i lt (fun j l => std j (l.trans lt)) (fun j l => born j (l.trans lt)) (fun j l => clean j (l.trans lt)) r ((clean i lt).mono_left (points_mono c le))
  obtain ⟨C, -, gap⟩ := exists_gap_le n
  exact (period_gap_pos g r).not_ge ((ge_of_tendsto (T.const_mul C) ((eventually_le_atBot r).mono fun _ le =>
    gap hm std (fun i lt => points_mono c (ex i lt _).le (born i lt)) le no)).trans_eq (mul_zero C))

theorem Flag.exists_int (F : Flag n n) {G : AddSubgroup (Fin n → 𝔸)} {i j : Fin n} {x} (le : i ≤ j) (no : Disjoint (G : Set _) (triangularExceptionalSet n i))
    (mt : ∀ m ≤ j, F.t m ∈ G) (mx : x ∈ G ⊓ integralVectors₃ n) (top : ∀ m > j, F.co x m = 0) : ∃ m : ℤ, F.co x j = m := by
  have add (x m l) (z : ℤ) : F.co (x - z • F.t m) l = F.co x l - if l = m then z else 0 := by
    rw [map_sub, map_zsmul, F.co_t m.2]; by_cases e : l = m <;> simp [e]
  have mem {x m} (h : x ∈ G ⊓ integralVectors₃ n) (le : m ≤ j) (z : ℤ) : x - z • F.t m ∈ G ⊓ integralVectors₃ n := sub_mem h (zsmul_mem (AddSubgroup.mem_inf.2 ⟨mt m le, F.int m.2⟩) z)
  let T (x m) := F.co x m + ∑ l ∈ .Ioi m, F.co x l * F.mat l m
  have reduce (e : ℕ) : e ≤ j → ∀ x ∈ G ⊓ integralVectors₃ n, ∃ u ∈ G ⊓ integralVectors₃ n, (∀ m : Fin n, e ≤ m → F.co u m = F.co x m) ∧ ∀ m : Fin n, m < e → |T u m| ≤ 1 / 2 := by
    induction e with
    | zero => exact fun _ x m => ⟨x, m, by simp⟩
    | succ e ih =>
    intro le x mx
    obtain ⟨e, rfl⟩ : ∃ m : Fin n, m = e := ⟨⟨e, by omega⟩, rfl⟩
    obtain ⟨u, mu, same, small⟩ := ih (by omega) _ (mem (m := e) mx (by omega) (round (T x e)))
    have high (m) (lt : e < m) : F.co u m = F.co x m := by rw [same m lt.le, add]; simp [lt.ne']
    refine ⟨u, mu, high, fun m lt => (Nat.lt_succ_iff_lt_or_eq.1 lt).elim (small m) fun eq => ?_⟩
    obtain rfl := Fin.ext eq
    convert abs_sub_round (T x m) using 2
    change _ + _ = _ + _ - _
    rw [Finset.sum_congr rfl fun l h => by rw [high l (Finset.mem_Ioi.1 h)], same m le_rfl, add, ite_eq_left rfl]; ring
  refine ⟨round (F.co x j), not_not.1 fun ne => ?_⟩
  have pos := abs_sub_pos.2 ne
  obtain ⟨e, lo, hi⟩ := exists_nat_pow_near (x := 2 / 3 / |F.co x j - round (F.co x j)|) ((one_le_div pos).2 (by linarith [abs_sub_round (F.co x j)])) one_lt_two
  rw [le_div_iff₀ pos] at lo
  rw [div_lt_iff₀ pos, pow_succ] at hi
  obtain ⟨u, mu, same, small⟩ := reduce j le_rfl _ (nsmul_mem (mem mx le_rfl (round (F.co x j))) (2 ^ e))
  simp only [map_nsmul, Pi.smul_apply, add] at same
  have zero (m) (lt : j < m) : F.co u m = 0 := by simp [same m lt.le, top m lt, lt.ne']
  have high {m} (le : j ≤ m) : T u m = F.co u m := add_eq_left.2 (Finset.sum_eq_zero fun l h => by simp [zero l (le.trans_lt (Finset.mem_Ioi.1 h))])
  have val : |T u j| = 2 ^ e * |F.co x j - round (F.co x j)| := by simp [high le_rfl, same j le_rfl]
  have : Nonempty (Fin n) := ⟨j⟩
  obtain ⟨b, max⟩ := Finite.exists_max fun m => |real u m|
  have near (m) : |real u m - T u m| ≤ 0.06 * |real u b| := by
    have := slack_pos n
    rw [← sub_sub, F.real_eq, F.sum_sub, ← Finset.sum_compl_add_sum (.Ioi m), Finset.sum_congr (s₁ := .Ioi m) rfl
      (g := fun l => F.co u l * F.mat l m) fun l h => by simp [(Finset.mem_Ioi.1 h).ne], add_sub_cancel_right]
    grw [Finset.abs_sum_le_sum_abs, Finset.sum_le_card_nsmul _ _ (3 * (4 * (n + 1)) ^ n * |real u b| * (2 * slack n)) fun l h => by
      grw [abs_mul, F.coef_le fun j => F.real_eq u j ▸ max j, F.mat_high (.inl (by simpa using h))], nsmul_eq_mul, Finset.card_le_univ, Fintype.card_fin]
    nth_grw 1 [le_add_of_nonneg_right (a := (n : ℝ)) zero_le_one]
    linear_combination 6 * |real u b| * slack_mul n
  have : |T u b| ≤ 2 / 3 := by
    obtain lt | rfl | lt := lt_trichotomy b j
    exacts [by linarith [small b lt], by linarith, by norm_num [high lt.le, zero b lt]]
  have : |real u b| ≤ 0.71 := by linarith [near b, abs_sub_abs_le_abs_sub (real u b) (T u b)]
  refine no.notMem_of_mem_left mu.1 ⟨mu.2, fun m => by split_ifs <;> linarith [max m, n.cast_nonneg (α := ℝ)], j, le, .inl ?_⟩
  linarith [near j, abs_sub_abs_le_abs_sub (T u j) (real u j), abs_sub_comm (T u j) (real u j)]

theorem HasBars.triangular (h : HasBars c ε N t y d) (w : Whole c) (hε : ε ≤ slack n) (hN : 2 ∣ N) (z : c.z = 0) :
    c.mirror.z = 0 ∧ ∃ b, IsTriangular c b y d ∧ ∀ i, b i = real (t i) := by
  have std (i : Fin n) (_ : i < n) := (h.std i).mono hε hN
  have ball (s) : IsBall c.fwd.1 s := isBall_of_clean w z std (fun i _ => h.born i) (fun i _ => (h.clean i).mono_left (points_mono c (h.lt i).le))
    (disjoint_right.2 fun _ ⟨_, _, j, le, _⟩ => by omega) le_rfl
  constructor
  · have : 0 ≤ c.mirror.anomaly 2 := le_of_tendsto' (c.mirror.tendsto_upto_atBot (φ := shrink 2 (standardBump n) - standardBump n) (by simp [shrink_apply])) fun s => by
      have le := scale_le_of_ball (ball (c.fwd.scale 2⁻¹ (-s))) Nat.prime_two
      rw [Nat.cast_ofNat, scale_inv c two_ne_zero, neg_le, ← scale_mirror c two_ne_zero, neg_neg] at le
      rw [map_sub, upto_shrink _ two_ne_zero, isPositiveDefiniteBump_box_one.zero, ← bumpMass, ← bumpMass]; linarith [bumpMass_mono c.mirror le]
    simp [Chain.z, this]
  let F := Flag.of std
  let b := Module.Basis.ofEquivFun ((WithLp.linearEquiv 2 ℝ _).trans F.equiv.symm)
  have repr (x j) : b.repr (real x) j = F.co x j := rfl
  have eq (i) : b i = real (t i) := b.ext_elem fun j => by rw [repr, show F.co (t i) = _ from F.co_t i.2, b.repr_self, Finsupp.single_eq_pi_single]
  have mem {i s} (le : y i ≤ s) := w.mem_stab (ball s) (points_mono c le (h.born i))
  refine ⟨b, ⟨ball, fun i => ⟨t i, ⟨mem le_rfl, (h.std i).int⟩, (eq i).symm⟩, ?_⟩, eq⟩
  rintro i j _ ⟨x, mx, rfl⟩ le top
  obtain ⟨m, le, a, b⟩ : ∃ m ≤ j, d i ≤ d m ∧ d j ≤ d m := (le_total (d i) (d j)).elim (⟨j, le_rfl, ·, le_rfl⟩) (⟨i, le, le_rfl, ·⟩)
  exact F.exists_int le (w.points_eq (ball _) ▸ h.clean m) (fun _ l => mem ((h.mono l).trans ((h.lt j).le.trans b))) ⟨c.stab_mono a mx.1, mx.2⟩ top

end FormsAsCovers.Boundary.Bars
