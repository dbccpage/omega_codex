import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.FarguesFontaine.FrobeniusEigenspaces
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces.Far
open C.Rec (Unif)
variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  [IsUltrametricDist K] {U : Unif p K} {T : Type} [NormedField T] [IsUltrametricDist T] {r : C.Rec.LF.O K →+* T}
  {P : Per U r} {t a b δ l : ℝ} {u v w y ξ : P.B} {x z : T} {j : ℕ}
namespace Per
open Set

structure Simple (t l : ℝ) (ξ : P.B) : Prop extends Gen t l ξ where
  ne : ξ ≠ 0
  surj : ∀ w, ∃ v ∈ P.E 1, P.N t v ≤ P.N t w ∧ Q t ξ (w - v) ≤ l * P.N t w
  ord : ∀ w, ∃ m : ℕ, Q t (ξ ^ m) w = P.N t w

theorem Simple.unit (h : Simple t l ξ) (k : IsUnit u) : Simple t l (u * ξ) :=
  ⟨⟨h.le, h.lt, by rw [Q_unit k]; exact h.one, by rw [Q_unit k]; exact h.gen⟩, k.mul_right_eq_zero.not.2 h.ne, by rw [Q_unit k]; exact h.surj,
    by simpa only [mul_pow, Q_unit (k.pow _)] using h.ord⟩

theorem Simple.sim (h : Simple t a ξ) (s : Sim t l y ξ) (al : a ≤ l) (l1 : l < 1) : Simple t l y := by
  have l0 := h.pos.le.trans al
  have key {w v} (n : P.N t v ≤ P.N t w) (q : Q t ξ (w - v) ≤ a * P.N t w) : Q t y (w - v) ≤ l * P.N t w :=
    s.Q_le l0 l1 (q.trans (by gcongr)) (by gcongr; exact gaussNorm_sub_le le_rfl n)
  exact ⟨⟨h.le.trans al, l1, by simpa using s.Q_eq (w := 1) l0 l1 (by simpa using h.one), fun w => (h.gen w).imp fun c k => key (h.gaussNorm_teichmuller_le_of_quotientNorm_le k) k⟩,
    (P.N t).pos_iff.1 (s.eq l1 ▸ (P.N t).pos h.ne), fun w => (h.surj w).imp fun v k => ⟨k.1, k.2.1, key k.2.1 k.2.2⟩,
    fun w => (h.ord w).imp fun m => (s.pow l0 l1 m).Q_eq l0 l1⟩

theorem normalise (t : ℝ) (h : w ≠ 0) : ∃ u : P.Bˣ, P.N t u * P.N t w = 1 := by
  obtain ⟨s, c, -, D⟩ := exists_isTeichmullerDigits w t t
  obtain ⟨i, e⟩ := (D t (by simp)).1.dominant
  obtain ⟨u, hu⟩ := isUnit_mon (P := P) (i := i) (x := c i) fun z => h (by simpa [z] using e.symm)
  exact ⟨u⁻¹, by rw [← e, ← hu, ← map_mul]; simp⟩

theorem norm_teichmuller_lt_one_iff : P.N t (P.tm x) < 1 ↔ ‖x‖ < 1 := by rw [P.NormTeichmuller, Real.rpow_lt_one_iff' (norm_nonneg _) (Real.exp_pos t)]

theorem Q_eq_zero (l0 : 0 ≤ l) (l1 : l < 1) (h : ∀ n : ℕ, Q t ξ w ≤ l ^ n * δ) : Q t ξ w = 0 :=
  ((ge_of_tendsto' ((tendsto_pow_atTop_nhds_zero_of_lt_one l0 l1).mul_const δ) h).trans_eq (zero_mul _)).antisymm Q_nonneg

theorem Simple.onto_one (h : Simple t l ξ) (hu : Q t ξ (1 - u) ≤ l) (w) : ∃ v ∈ P.E 1, P.N t v ≤ P.N t w ∧ Q t ξ (w - u * v) = 0 := by
  obtain rfl | w0 := eq_or_ne w 0
  · exact ⟨0, by simp [Q_dvd]⟩
  have w0 := (P.N t).pos w0
  obtain ⟨m, lm, m1⟩ := exists_between h.lt
  have l0 := h.pos
  have m0 := l0.trans lm
  obtain ⟨y, hy, k⟩ := limit t (fun n (v : P.B) => P.N t v ≤ P.N t w ∧ ∃ g, P.N t (w - u * v - ξ * g) ≤ m ^ n * P.N t w) m0.le m1 w0.le
    (P.E 1).zero_mem ⟨by simp, 0, by simp⟩ fun n v ⟨le, g, e⟩ => by
      obtain ⟨v', hv, a, b⟩ := h.surj (w - u * v - ξ * g)
      refine ⟨v', hv, a.trans e, gaussNorm_add_le₂ le ((a.trans e).trans (mul_le_of_le_one_left w0.le (pow_le_one₀ m0.le m1.le))),
        Exists.imp (fun _ => le_of_lt) <| Q_lt.1 ((quotientNorm_le_of_dvd_sub (v := w - u * (v + v')) (quotientNorm_add_le₂ b (quotientNorm_mul_le hu (Q_le_N.trans a))) ⟨g, by ring⟩).trans_lt ?_)⟩
      grw [e, pow_succ', mul_assoc]; gcongr
  refine ⟨y, hy, let ⟨v, a, b⟩ := k 0; nle (by simpa using b) a.1, Q_eq_zero (δ := P.N t w) m0.le m1 fun n => ?_⟩
  obtain ⟨v, ⟨-, g, a⟩, b⟩ := k n
  exact quotientNorm_le_of_eq (quotientNorm_add_le₂ ((Q_le g).trans a) ((quotientNorm_mul_le (qle (quotientNorm_sub_le_symm (hu.trans h.lt.le)) h.one.le) (Q_le_N.trans (gaussNorm_sub_le_symm b))).trans_eq (one_mul _))) (by ring)

theorem Simple.onto (h : Simple t l ξ) (hu : Q t ξ (1 - u) ≤ l) (w) (j) : ∃ v ∈ P.E (j + 1), P.N t v ≤ Q t ξ w ∧ Q t ξ (w - u * v) = 0 := by
  induction j with
  | zero =>
    obtain e | w0 := (Q_nonneg (t := t) (ξ := ξ) (w := w)).eq_or_lt
    · exact ⟨0, by simp [← e]⟩
    obtain ⟨c, k, e⟩ := h.digit w
    obtain ⟨g, k⟩ := Q_lt.1 (k.trans_lt (mul_lt_of_lt_one_left w0 h.lt))
    obtain ⟨v, m, a, b⟩ := h.onto_one hu (w - ξ * g)
    exact ⟨v, m, a.trans (gaussNorm_le_of_eq (gaussNorm_add_le₂ k.le e.le) (by ring)), (quotientNorm_le_of_dvd_sub b.le ⟨g, by ring⟩).antisymm Q_nonneg⟩
  | succ j ih =>
    obtain ⟨v, m, a, b⟩ := ih
    obtain ⟨v', m', a', b'⟩ := h.onto_one (u := 1) (by simp [Q_dvd, h.pos.le]) 1
    exact ⟨_, mul_mem_E m m', by grw [map_mul, a', map_one, mul_one, a],
      (quotientNorm_le_of_eq (quotientNorm_add_le₂ b.le ((quotientNorm_mul_le (u := u * v) le_rfl b'.le).trans_eq (mul_zero _))) (by ring)).antisymm Q_nonneg⟩

variable [IsAlgClosed T]

theorem Simple.newton (h : Simple t l ξ) (hξ : ξ ∈ P.E 1) (lt : Q t ξ w < P.N t w) : ∃ y ∈ P.E 1, ∃ l, Simple t l y ∧ Q t y w = 0 := by
  obtain ⟨e, he⟩ := normalise t ((P.N t).pos_iff.1 (Q_nonneg.trans_lt lt))
  suffices ∃ y ∈ P.E 1, ∃ l, Simple t l y ∧ Q t y (e * w) = 0 from let ⟨y, m, l, s, q⟩ := this
    ⟨y, m, l, s, le_antisymm (by simpa using quotientNorm_mul_le (u := e⁻¹.val) le_rfl q.le) Q_nonneg⟩
  replace lt := ((quotientNorm_mul_le (u := e.val) Q_le_N le_rfl).trans_lt (mul_lt_mul_of_pos_left lt (by simp))).trans_eq he
  rw [← map_mul] at he
  generalize e.val * w = w at he lt
  obtain ⟨u, hu⟩ := normalise t h.ne
  obtain ⟨m, ord⟩ := h.ord w
  have m0 : m ≠ 0 := fun e => by simp [e, Q_dvd, he] at ord
  have root {x y : ℝ} (hx : x < 1) (hy : y < 1) : ∃ a ∈ Ioo x 1, y < a ^ m := (Eventually.and (Ioo_mem_nhdsLT hx)
    (nhdsWithin_le_nhds (((continuous_pow m).tendsto' 1 1 (one_pow m)).eventually (lt_mem_nhds hy)))).exists
  obtain ⟨a, ⟨la, a1⟩, lt⟩ := root h.lt lt
  obtain ⟨b, ⟨b0, b1⟩, ab⟩ := root one_pos a1
  have a0 := h.pos.trans la
  have le (n : ℕ) : b ^ n * a ≤ a := mul_le_of_le_one_left a0.le (pow_le_one₀ b0.le b1.le)
  obtain ⟨y, hy, k⟩ := limit (δ := a * P.N t ξ) t (fun n v => Sim t a v ξ ∧ Q t v w ≤ (b ^ n * a) ^ m) b0.le b1 (by positivity) hξ
    ⟨.refl a0.le _, by simpa using lt.le⟩ fun n v ⟨s, q⟩ => by
      obtain ⟨γ, hγ, k⟩ := ((h.sim s la.le a1).unit u.isUnit).step (m := m) ab (pow_lt_one₀ b0.le b1 m0) (by rw [map_mul, s.eq a1, hu]) he
        (by rw [mul_pow, Q_unit (u.isUnit.pow m), (s.pow a0.le a1 m).Q_eq a0.le a1 ord, he]) (by positivity) ((le n).trans ab.le)
        (by rwa [Q_unit u.isUnit])
      obtain ⟨γ, rfl⟩ := u.isUnit.dvd (a := γ)
      obtain ⟨v', hv, n', q'⟩ := h.surj γ
      have sm : P.N t (-v') ≤ b ^ n * a * P.N t ξ := by grw [← hγ, map_mul, mul_right_comm, hu]; simpa
      have s' : Sim t a (v + -v') ξ := gaussNorm_le_of_eq (gaussNorm_add_le₂ s (sm.trans (by grw [le n]))) (by ring)
      refine ⟨_, neg_mem hv, by rwa [← mul_assoc], s', (k _ ?_).trans_eq (by ring)⟩
      rw [map_mul, mul_left_comm]
      exact quotientNorm_le_of_dvd_sub (quotientNorm_mul_le Q_le_N (quotientNorm_sub_le_symm <| s'.Q_le a0.le a1 (q'.trans (by gcongr; linarith)) (by gcongr; exact gaussNorm_sub_le le_rfl n'))) ⟨u, by ring⟩
  refine ⟨y, hy, a, h.sim (let ⟨v, s, e⟩ := k 0; ntr (by simpa using e) s.1) la.le a1, Q_eq_zero (δ := a) b0.le b1 fun n => ?_⟩
  obtain ⟨v, ⟨s, q⟩, e⟩ := k n
  rw [← mul_assoc, ← s.eq a1] at e
  exact Sim.Q_le e (by positivity) ((le n).trans_lt a1) (q.trans (pow_le_of_le_one (by positivity) ((le n).trans a1.le) m0)) (by simp [he])

theorem ord_lin (h : P.N t (P.tm x) = ‖U.π‖) (w) : ∃ m : ℕ, Q t (P.lin x ^ m) w = P.N t w := by
  have G := gen_lin h
  obtain ⟨d, u, e, l, l1, s⟩ : ∃ (d : ℕ) (u : _), Q t (P.lin x) u = P.N t u ∧ ∃ l < 1, Sim t l w (P.lin x ^ d * u) := by
    revert w
    refine induction t t _ (fun k z => ⟨0, P.mon k z, ?_, 0, by simp [Sim]⟩) (fun z a ha hz => ?_) ?_ ?_
    · obtain rfl | z0 := eq_or_ne z 0
      exacts [by simp [Q_dvd], Q_of_unit G.one (isUnit_mon z0)]
    · obtain rfl := ha.1.antisymm ha.2
      have n : P.N t (P.tm (x - z) - (P.lin z - P.lin x)) < ‖U.π‖ := by
        simpa [lin, zero_mon] using (norm_smul_teichmuller_sub_sub_le (P := P) (t := t) (k := 1) (x := x) (z := z) (δ := ‖U.π‖) (by simp [h]) (by simp [hz])).trans_lt
          (mul_lt_of_lt_one_left (pi_pos U) U.lt)
      obtain e | e := (Q_le_N (t := t) (ξ := P.lin x) (w := P.lin z)).eq_or_lt
      · exact ⟨0, _, e, 0, by simp [Sim]⟩
      refine ⟨1, 1, by simp [G.one], sim_of_lt ?_⟩
      simp only [pow_one, mul_one, N_lin, h, hz, max_self] at e ⊢
      obtain ⟨g, e⟩ := Q_lt.1 e
      have := (quotientNorm_teichmuller (x := x - z) G.one).ge.trans_lt (Q_lt.2 ⟨g - 1, lt_of_le_of_lt (gaussNorm_le_of_eq le_rfl (by ring)) (gaussNorm_add_lt n e)⟩)
      rw [AbsoluteValue.map_sub] at n; simpa using gaussNorm_add_lt n this
    · rintro u v ⟨d, f, e, l, l1, s⟩ ⟨d', g, e', m, m1, s'⟩
      refine ⟨d + d', f * g, by rw [map_mul, ← e, ← e']; exact map_mul G.abs f g, _, max_lt l1 m1, ?_⟩
      rw [pow_add, mul_mul_mul_comm]; exact (s.mono (le_max_left _ _)).mul (s'.mono (le_max_right _ _)) (max_lt l1 m1)
    · rintro u v ⟨l, l1, s⟩ ⟨d, g, e, m, m1, s'⟩
      exact ⟨d, g, e, _, max_lt l1 m1, ((s t (by simp)).mono (le_max_left _ _)).trans (s'.mono (le_max_right _ _)) (max_lt l1 m1)⟩
  obtain rfl | w0 := eq_or_ne w 0
  · simp [Q_dvd]
  have : Q t (P.lin x ^ (d + 1)) (P.lin x ^ d * u) = P.N t w := by rw [pow_succ, Q_mul, e, ← map_mul, s.eq l1]
  exact ⟨d + 1, (quotientNorm_eq_of_sub_lt (((quotientNorm_sub_le_symm Q_le_N).trans_lt ((s.symm l1).lt l1 w0)).trans_eq this.symm)).trans this⟩

variable [CharP T p]

theorem simple_lin (h : P.N t (P.tm x) = ‖U.π‖) : Simple t ‖U.π‖ (P.lin x) := by
  have G := gen_lin h
  refine ⟨G, lin_ne, fun w => ?_, ord_lin h⟩
  obtain rfl | w0 := eq_or_ne w 0
  · exact ⟨0, by simp [Q_dvd]⟩
  obtain ⟨k, w, rfl, le⟩ : ∃ (k : K) (v : P.B), k • v = w ∧ P.N t v ≤ ‖U.π‖ := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos (pi_pos U) ((P.N t).pos w0)) U.lt
    exact ⟨_, _, inv_smul_smul₀ (pow_ne_zero n U.ne) w, by rw [N_smul, norm_pow, ← le_div_iff₀ (by simpa)]; exact hn.le⟩
  suffices ∃ v ∈ P.E 1, P.N t v ≤ P.N t w ∧ Q t (P.lin x) (w - v) ≤ ‖U.π‖ * P.N t w from let ⟨v, m, n, q⟩ := this
    ⟨k • v, Submodule.smul_mem _ k m, by grw [N_smul, N_smul, n], by
      rw [← smul_sub, Algebra.smul_def, Algebra.smul_def, map_mul, mul_left_comm]; exact quotientNorm_mul_le Q_le_N q⟩
  obtain ⟨c, hc⟩ := G.gen w
  obtain ⟨s, h0, L⟩ := ((eventually_ge_atTop {0}).and (lam_uniform (U := U) one_ne_zero (norm_teichmuller_lt_one_iff.1 (h.trans_lt U.lt))
    (mul_pos (pi_pos U) ((P.N t).pos (right_ne_zero_of_smul w0))) t)).exists
  have h0 := Finset.singleton_subset_iff.1 h0
  obtain ⟨z, e, bd⟩ : ∃ z, ∑ i ∈ s, x ^ (-i) * fr U i z = c ∧ ∀ i ∈ s, ‖x ^ (-i) * fr U i z‖ ≤ ‖c‖ := by
    obtain ⟨m, hm⟩ := s.bddBelow
    obtain ⟨z, e, bd⟩ := exists_root s (fun i => x ^ (-i)) (fun i => (p ^ U.f) ^ (i + -m).toNat)
      (fun i hi j hj e => by have := hm hi; have := hm hj; have := Nat.pow_right_injective (one_lt_q U) e; omega)
      (by simp [hp.out.ne_zero]) h0 (by simp) c
    have E i (hi : i ∈ s) : fr U i (fr U (-m) z) = z ^ (p ^ U.f) ^ (i + -m).toNat := by
      rw [← fr_nat, ← fr_add, Int.toNat_of_nonneg (by have := hm hi; omega)]
    exact ⟨fr U (-m) z, (Finset.sum_congr rfl fun i hi => by rw [E i hi]).trans e, fun i hi => E i hi ▸ bd i hi⟩
  have bd i hi := (N_break h).trans_le ((gaussNorm_teichmuller_le_iff.2 (bd i hi)).trans (G.gaussNorm_teichmuller_le_of_quotientNorm_le hc))
  have zl : P.N t (P.tm z) ≤ ‖U.π‖ := by simpa [zero_mon] using (bd 0 h0).trans le
  have L := L T r P z (gaussNorm_teichmuller_le_iff.1 (zl.trans h.ge)) t le_rfl
  simp only [term_eq, Nat.cast_one, mul_one] at L
  exact ⟨_, P.lam_mem one_ne_zero (norm_teichmuller_lt_one_iff.1 (zl.trans_lt U.lt)), nle (L.trans (mul_le_of_le_one_left (by simp) U.lt.le)) (gaussNorm_sum_le₂ (by simp) bd),
    quotientNorm_sub_le_trans hc (quotientNorm_sub_le_symm (quotientNorm_sub_le_trans (Q_le_N.trans L) (e ▸ Q_ser h (by simp) bd)))⟩

theorem zeros (hy : y ∈ P.E 1) (y0 : y ≠ 0) : ∃ a, (∀ t (i : ℤ), t + i * ell U = a → ∃ l, Simple t l y) ∧
    ∀ t, (∃ i : ℤ, t + i * ell U = a) ∨ Q t y 1 < 1 := by
  obtain ⟨x, x1, x0, S⟩ := sim_lam hy
  have z0 : 0 < ‖x ^ (p ^ U.f - 1)‖ := norm_pos_iff.2 (pow_ne_zero _ (mt x0 y0))
  have z1 : ‖x ^ (p ^ U.f - 1)‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) x1 (Nat.sub_ne_zero_of_lt (one_lt_q U))
  obtain ⟨a, h⟩ : ∃ a, P.N a (P.tm (x ^ (p ^ U.f - 1))) = ‖U.π‖ := ⟨.log (.logb ‖x ^ (p ^ U.f - 1)‖ ‖U.π‖), by
    rw [P.NormTeichmuller, Real.exp_log (Real.logb_pos_of_base_lt_one z0 z1 (pi_pos U) U.lt), Real.rpow_logb z0 z1.ne (pi_pos U)]⟩
  have key {t} {i : ℤ} (hi : t + i * ell U ∈ Ico a (a + ell U)) : ∃ u z, IsUnit u ∧
      P.N t (P.tm z) = P.N (t + i * ell U) (P.tm (x ^ (p ^ U.f - 1))) ∧ ∃ l < 1, ‖U.π‖ ≤ l ∧ Sim t l y (u * P.lin z) := by
    obtain ⟨u, hu, l, l1, s⟩ := lam_lin x1 h hi
    exact ⟨u, _, hu, by rw [← N_fr, P.NormTeichmuller, norm_neg, P.NormTeichmuller], _, max_lt U.lt l1, le_max_left _ _,
      (((S t).symm U.lt).mono (le_max_left _ _)).trans (s.mono (le_max_right _ _)) (max_lt U.lt l1)⟩
  refine ⟨a, fun t i e => ?_, fun t => ?_⟩
  · obtain ⟨u, z, hu, n, l, l1, le, s⟩ := key ⟨e.ge, by linarith [ell_pos U]⟩
    exact ⟨l, ((simple_lin (by rw [n, e, h])).unit hu).sim s le l1⟩
  obtain ⟨i, hi, -⟩ := existsUnique_add_zsmul_mem_Ico (ell_pos U) t a
  rw [zsmul_eq_mul] at hi
  obtain ⟨u, z, hu, n, l, l1, le, s⟩ := key hi
  refine hi.1.eq_or_lt.imp (⟨i, ·.symm⟩) fun lt => (s.Q_le ((norm_nonneg _).trans le) l1 (le_max_left _ _) (le_max_right _ _)).trans_lt (max_lt ?_ (by simpa))
  have : P.N t (P.tm z) < ‖U.π‖ := by rw [n, ← h, P.NormTeichmuller, P.NormTeichmuller]; exact Real.rpow_lt_rpow_of_exponent_gt z0 z1 (by simpa)
  rw [Q_unit hu]
  exact Q_lt.2 ⟨P.mon (-1) 1, by simpa [lin, sub_mul, mon_mul, zero_mon, N_mon, mul_inv_lt_iff₀ (pi_pos U)]⟩

theorem Simple.divide (s : Simple t l y) (hy : y ∈ P.E 1) (hw : w ∈ P.E (j + 1)) (q : Q t y w = 0) : ∃ g ∈ P.E j, w = y * g := by
  obtain ⟨a, -, Z⟩ := zeros hy s.ne
  obtain ⟨i, hi⟩ := (Z t).resolve_right s.one.not_lt
  obtain ⟨g, rfl⟩ : y ∣ w := dvd_of_Q s.ne fun b => by
    obtain ⟨k, hk⟩ | lt := Z b
    · rw [show b = t + (i - k : ℤ) * ell U by push_cast; linarith]; exact Q_shift hy hw _ q
    · exact (Q_nonneg.eq_of_not_lt fun h => by simpa using (quotientNorm_mul_le le_rfl le_rfl).trans_lt (mul_lt_of_lt_one_left h lt)).symm
  refine ⟨g, ?_, rfl⟩
  rw [mem_E] at *
  have : (U.π • y) * (P.φ g - U.π ^ j • g) = 0 := by rw [mul_sub, smul_mul_smul_comm, ← pow_succ', ← hw, map_mul, hy, pow_one, sub_self]
  have := congrArg (P.N 0) this
  rw [map_mul] at this
  simpa [U.ne, s.ne, sub_eq_zero] using this

theorem exists_factor (hw : w ∈ P.E (j + 1)) : ∃ y ∈ P.E 1, ∃ g ∈ P.E j, w = y * g := by
  obtain rfl | w0 := eq_or_ne w 0
  · exact ⟨0, zero_mem _, 0, by simp⟩
  have lp := ell_pos U
  have pp := pi_pos U
  obtain ⟨t, -, z, g, h, m, m1, S⟩ | ⟨k, x, e⟩ := break_or_mon 0 (2 * ell U) w
  · obtain ⟨x, e⟩ := IsAlgClosed.exists_pow_nat_eq (-z) (Nat.sub_pos_of_lt (one_lt_q U))
    have x1 : ‖x‖ < 1 := lt_of_pow_lt_pow_left₀ (p ^ U.f - 1) zero_le_one (by
      rw [← norm_pow, e]; simpa using norm_teichmuller_lt_one_iff.1 (h.trans_lt U.lt))
    obtain ⟨u, hu, l, l1, s⟩ := lam_lin (P := P) (a := t) (t := t) (i := 0) x1 (by rw [e, ← h, P.NormTeichmuller, P.NormTeichmuller, norm_neg]) (by simpa)
    rw [fr_zero, e, neg_neg] at s
    have s := s.mono (le_max_right ‖U.π‖ _)
    have l1 := max_lt U.lt l1
    obtain ⟨y, hy, l, s, q⟩ := (((simple_lin h).unit hu).sim s (le_max_left _ _) l1).newton (w := w) (P.lam_mem one_ne_zero x1)
      (Q_le_N.lt_of_ne fun e => ((Q_lt (w := w) (ξ := P.lin z)).2 ⟨g, ((P.N t).map_sub _ _).trans_lt ((S.symm m1).lt m1 w0)⟩).ne
        (by rw [← Q_unit hu]; exact (s.symm l1).Q_eq (by positivity) l1 e))
    exact ⟨y, hy, s.divide hy hw q⟩
  have x0 : 0 < ‖x‖ := norm_pos_iff.2 fun z => w0 (by simpa [z] using e 0 ⟨le_rfl, by positivity⟩)
  have E (n : ℕ) (hn : (n : ℝ) ≤ 2) : Real.exp (ell U) ^ n * Real.log ‖x‖ = n * Real.log (‖U.π‖ ^ (j + 1)) + Real.log ‖x‖ := by
    have := N_E hw 0 n
    rw [zero_add, e _ ⟨by positivity, by gcongr⟩, e 0 ⟨le_rfl, by positivity⟩, N_mon, N_mon, mul_left_comm, mul_right_inj' (by positivity),
      P.NormTeichmuller, P.NormTeichmuller, Real.exp_zero, Real.rpow_one, Real.exp_nat_mul] at this
    rw [← Real.log_rpow x0, this, Real.log_mul (by positivity) x0.ne', Real.log_pow]
  have e1 := E 1 (by simp)
  have e2 := E 2 (by simp)
  push_cast at e1 e2
  exact ((mul_neg_of_pos_of_neg (sub_pos.2 (Real.one_lt_exp_iff.2 lp)) (Real.log_neg (pow_pos pp _) (pow_lt_one₀ pp.le U.lt j.add_one_ne_zero))).ne
    (by linear_combination e2 - (Real.exp (ell U) + 1) * e1)).elim

end Per
end ArtinSoluble.L.BerkovichSpaces.Far
