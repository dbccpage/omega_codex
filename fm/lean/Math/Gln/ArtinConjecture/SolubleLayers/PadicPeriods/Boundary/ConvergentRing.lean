import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Boundary.TeichmullerDigits

open Filter Topology WittVector

noncomputable section
namespace ArtinSoluble.P.Bdry
open Phase
variable {p : ℕ} [hp : Fact p.Prime] {C : Type} [NormedField C] [NormedAlgebra (PadicAlgCl p) C] {B : Boundary p C}
  {x y : WittVector p B.T} {m n k i : ℕ} {M M' : ℝ} {a b : C}

def Bd (n : ℕ) (M : ℝ) (x : WittVector p B.T) : Prop := ∀ i, B.term n x i ≤ M

def ConvergentRingGraph (n : ℕ) (x : WittVector p B.T) (a : C) : Prop := HasSum (fun i => (p : C) ^ i * B.tm n (B.digit x i)) a

theorem norm_term : ‖(p : C) ^ i * B.tm n (B.digit x i)‖ = B.term n x i := by rw [norm_mul, norm_pow, B.norm_prime_eq_inv₈, term_eq]
theorem term_nonneg : 0 ≤ B.term n x i := norm_term (B := B) ▸ norm_nonneg _
theorem ConvergentRingGraph.conv (h : ConvergentRingGraph n x a) : B.Conv n x := by
  have := (HasSum.summable h).tendsto_atTop_zero.norm
  simp only [norm_term, norm_zero] at this; exact this
theorem ConvergentRingGraph.eq (h : ConvergentRingGraph n x a) : B.ιW n x = a := HasSum.tsum_eq h
theorem gr (h : B.Conv n x) : ConvergentRingGraph n x (B.ιW n x) := by
  have := B.ultraC; have := B.complete
  refine Summable.hasSum (f := fun i => (p : C) ^ i * B.tm n (B.digit x i)) (NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_)
  rw [Nat.cofinite_eq_atTop, tendsto_zero_iff_norm_tendsto_zero]
  simp only [norm_term]; exact h

theorem null_of {ι : Type} {l : Filter ι} {f : ι → ℝ} (h0 : ∀ i, 0 ≤ f i) (h : ∀ ε > 0, ∀ᶠ i in l, f i ≤ ε) : Tendsto f l (𝓝 0) :=
  Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε e => (h ε e).mono fun i h => by simpa [abs_of_nonneg (h0 i)] using h

theorem Bd.nonneg (h : Bd n M x) : 0 ≤ M := term_nonneg.trans (h 0)
theorem Bd.mono (h : Bd n M x) (l : M ≤ M') : Bd n M' x := fun i => (h i).trans l
theorem Bd.zero (h : 0 ≤ M) : Bd n M (0 : WittVector p B.T) := fun i => by simpa [term_eq] using h
theorem Bd.norm (h : Bd n M x) (g : ConvergentRingGraph n x a) : ‖a‖ ≤ M :=
  have := B.ultraC; HasSum.tsum_eq g ▸ IsUltrametricDist.norm_tsum_le_of_forall_le fun i => norm_term.trans_le (h i)
theorem exists_bd (h : B.Conv n x) : ∃ M > 0, Bd n M x :=
  (Tendsto.bddAbove_range h).elim fun M h => ⟨max M 1, by positivity, fun i => le_max_of_le_left (h ⟨i, rfl⟩)⟩

theorem le_term (h : i ≤ k) : (p : ℝ)⁻¹ ^ k * ‖B.tm n (B.digit x i)‖ ≤ B.term n x i :=
  term_eq (B := B) ▸ mul_le_mul_of_nonneg_right (qle h) (norm_nonneg _)

theorem Bd.sub (h : Bd n M x) (h' : Bd n M y) : Bd n M (x - y) :=
  fun _ => (carry (fun i l => (le_term l).trans (h i)) fun i l => (le_term l).trans (h' i)).1
theorem Bd.neg (h : Bd n M x) : Bd n M (-x) := by simpa using (Bd.zero h.nonneg).sub h
theorem Bd.add (h : Bd n M x) (h' : Bd n M y) : Bd n M (x + y) := by simpa using h.sub h'.neg
theorem Bd.sum {ι : Type} {s : Finset ι} {x : ι → WittVector p B.T} (h0 : 0 ≤ M) (h : ∀ i ∈ s, Bd n M (x i)) :
    Bd n M (∑ i ∈ s, x i) := Finset.sum_induction _ _ (fun _ _ => Bd.add) (.zero h0) h

theorem ev_le (h : B.Conv n x) (e : 0 < M) : ∀ᶠ k in atTop, WeightedDigitsLe n k M x := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Tendsto.eventually_le_const e h)
  filter_upwards [(Set.finite_Iic N).eventually_all.2 fun i _ =>
    ((tendsto_inv_prime_pow_zero₃ (p := p)).mul_const ‖B.tm n (B.digit x i)‖).eventually_le_const (u := M) (by simpa using e)] with k h i l
  exact (le_total i N).elim (h i) fun g => (le_term l).trans (hN i g)

theorem ConvergentRingGraph.tendsto (h : ConvergentRingGraph n x a) : Tendsto (psum n · x) atTop (𝓝 a) := (HasSum.tendsto_sum_nat h).comp (tendsto_add_atTop_nat 1)

theorem ConvergentRingGraph.zero : ConvergentRingGraph n (0 : WittVector p B.T) 0 := by simp [ConvergentRingGraph, hasSum_zero]
theorem ConvergentRingGraph.sub (h : ConvergentRingGraph n x a) (h' : ConvergentRingGraph n y b) : ConvergentRingGraph n (x - y) (a - b) := by
  have := fun ε (e : ε > 0) => ((ev_le h.conv e).and (ev_le h'.conv e)).mono fun _ h => carry h.1 h.2
  have g := gr (n := n) (x := x - y) (null_of (fun _ => term_nonneg) fun ε e => (this ε e).mono fun _ h => h.1)
  rwa [← sub_eq_zero.1 (norm_eq_zero.1 (tendsto_nhds_unique (g.tendsto.sub (h.tendsto.sub h'.tendsto)).norm
    (null_of (fun _ => norm_nonneg _) fun ε e => (this ε e).mono fun _ h => h.2)))]
theorem ConvergentRingGraph.neg (h : ConvergentRingGraph n x a) : ConvergentRingGraph n (-x) (-a) := by simpa using ConvergentRingGraph.zero.sub h
theorem ConvergentRingGraph.add (h : ConvergentRingGraph n x a) (h' : ConvergentRingGraph n y b) : ConvergentRingGraph n (x + y) (a + b) := by simpa using h.sub h'.neg
theorem ConvergentRingGraph.sum {ι : Type} (s : Finset ι) {x : ι → WittVector p B.T} {a : ι → C} (h : ∀ i, ConvergentRingGraph n (x i) (a i)) :
    ConvergentRingGraph n (∑ i ∈ s, x i) (∑ i ∈ s, a i) := Finset.sum_hom_rel .zero fun i _ _ => (h i).add

theorem term_p : B.term n (x * p) (i + 1) = B.term n x i * (p : ℝ)⁻¹ := by rw [term_eq, term_eq, digit_p_succ]; ring
theorem Bd.mul_p (h : Bd n M x) : Bd (B := B) n (M * (p : ℝ)⁻¹) (x * p)
  | 0 => by simpa [term_eq, digit_p_zero] using mul_nonneg h.nonneg (q0 (p := p)).le
  | i + 1 => term_p.trans_le (mul_le_mul_of_nonneg_right (h i) q0.le)
theorem ConvergentRingGraph.mul_p (h : ConvergentRingGraph n x a) : ConvergentRingGraph (B := B) n (x * p) (a * p) := (hasSum_nat_add_iff' 1).1 <| by
  simpa [digit_p_zero, digit_p_succ, pow_succ, mul_right_comm _ (p : C)] using HasSum.mul_right (p : C) h

theorem Bd.mul_mon (h : Bd n M x) (c : B.T) (k : ℕ) :
    Bd (B := B) n (M * (‖B.tm n c‖ * (p : ℝ)⁻¹ ^ k)) (x * (teichmuller p c * p ^ k)) := by
  induction k with
  | zero =>
    intro i
    simpa [term_eq, mul_comm x, digit_teichmuller_mul, mul_comm c, mul_assoc] using mul_le_mul_of_nonneg_right (h i) (norm_nonneg (B.tm n c))
  | succ k ih => simpa only [pow_succ, mul_assoc] using ih.mul_p
theorem ConvergentRingGraph.mul_mon (h : ConvergentRingGraph n x a) (c : B.T) (k : ℕ) : ConvergentRingGraph (B := B) n (x * (teichmuller p c * p ^ k)) (a * (B.tm n c * p ^ k)) := by
  induction k with
  | zero => simpa [ConvergentRingGraph, mul_comm x, digit_teichmuller_mul, mul_comm c, mul_assoc] using HasSum.mul_right (B.tm n c) h
  | succ k ih => simpa only [pow_succ, mul_assoc] using ih.mul_p

theorem Bd.of_approx (h : ∀ k, ∃ y, (p : WittVector p B.T) ^ k ∣ y - x ∧ Bd n M y) : Bd n M x := fun i => by
  obtain ⟨y, d, h⟩ := h (i + 1)
  simpa only [term_eq, dvd_iff.1 d i i.lt_succ_self] using h i

theorem Bd.mul (h : Bd n M x) (h' : Bd n M' y) : Bd n (M * M') (x * y) := .of_approx fun k => by
  have := ((dvd_iff (k := k) (y := y)).2 fun j h => (digit_ser (B.digit y)).trans (if_pos h)).mul_left x
  rw [mul_sub, Finset.mul_sum] at this
  exact ⟨_, this, .sum (mul_nonneg h.nonneg h'.nonneg) fun i _ => (h.mul_mon _ i).mono
    (mul_le_mul_of_nonneg_left (by rw [mul_comm, ← term_eq]; exact h' i) h.nonneg)⟩

theorem conv_of_lim {ι : Type} {l : Filter ι} [l.NeBot] {y : ι → WittVector p B.T} {a : ι → C} (g : ∀ j, ConvergentRingGraph n (y j) (a j))
    (h : ∀ ε > 0, ∀ᶠ j in l, Bd n ε (x - y j)) : B.Conv n x ∧ Tendsto a l (𝓝 (B.ιW n x)) := by
  have c : B.Conv n x := null_of (fun _ => term_nonneg) fun ε e => by
    obtain ⟨j, h⟩ := (h ε e).exists
    filter_upwards [ev_le (g j).conv e] with k l
    simpa using (carry l fun i l => (le_term l).trans (h.neg i)).1
  exact ⟨c, tendsto_iff_norm_sub_tendsto_zero.2 <| null_of (fun _ => norm_nonneg _) fun ε e =>
    (h ε e).mono fun j h => (norm_sub_rev _ _).trans_le (h.norm ((gr c).sub (g j)))⟩

theorem ConvergentRingGraph.mul (h : ConvergentRingGraph n x a) (h' : ConvergentRingGraph n y b) : ConvergentRingGraph n (x * y) (a * b) := by
  obtain ⟨M, M0, hM⟩ := exists_bd h.conv
  obtain ⟨c, t⟩ := conv_of_lim (x := x * y) (l := atTop) (fun k => ConvergentRingGraph.sum (.range k) fun i => h.mul_mon (B.digit y i) i) fun ε e => by
    filter_upwards [eventually_forall_ge_atTop.2 (Tendsto.eventually_le_const (div_pos e M0) h'.conv)] with k l
    rw [← Finset.mul_sum, ← mul_sub, ← mul_div_cancel₀ ε M0.ne']
    refine hM.mul fun i => ?_
    rw [term_eq, digit_tail]
    split_ifs with g
    · rw [← term_eq]; exact l i g
    · simpa using (div_pos e M0).le
  simp only [mul_comm (B.tm n _)] at t
  rw [← tendsto_nhds_unique t (HasSum.mul_left a h').tendsto_sum_nat]; exact gr c

theorem digit_teichmuller (c : B.T) : B.digit (teichmuller p c) i = if i = 0 then c else 0 := by simpa using digit_mon (k := 0) (i := i) c
theorem ConvergentRingGraph.tch (c : B.T) : ConvergentRingGraph n (teichmuller p c) (B.tm n c) :=
  (hasSum_ite_eq 0 _).congr_fun fun i => by cases i <;> simp [digit_teichmuller]
theorem ConvergentRingGraph.one : ConvergentRingGraph n (1 : WittVector p B.T) 1 := by simpa using ConvergentRingGraph.tch (n := n) (1 : B.T)
theorem Bd.tch (c : B.T) : Bd n ‖B.tm n c‖ (teichmuller p c) := fun i => by cases i <;> simp [term_eq, digit_teichmuller]

theorem Bd.teichmuller_add_sub_bound (c d : B.T) :
    Bd n ((p : ℝ)⁻¹ * max ‖B.tm n c‖ ‖B.tm n d‖) (teichmuller p (c + d) - teichmuller p c - teichmuller p d) := by
  set r := max ‖B.tm n c‖ ‖B.tm n d‖
  have t : ∀ c, ‖B.tm n c‖ ≤ r → ∀ i, ‖B.tm n (B.digit (teichmuller p c) i)‖ ≤ r := fun c h i =>
    le_trans (by cases i <;> simp [digit_teichmuller]) h
  have s : ∀ {x y}, (∀ i, ‖B.tm n (B.digit x i)‖ ≤ r) → (∀ i, ‖B.tm n (B.digit y i)‖ ≤ r) → ∀ i, ‖B.tm n (B.digit (x - y) i)‖ ≤ r :=
    fun a b k => le_of_mul_le_mul_left (term_eq.symm.trans_le (carry (fun i _ => mul_le_mul_of_nonneg_left (a i) (pow_pos q0 k).le)
      fun i _ => mul_le_mul_of_nonneg_left (b i) (pow_pos q0 k).le).1) (pow_pos q0 k)
  rintro (_ | i)
  · rw [term_eq, digit_nil, RingHom.map_sub, RingHom.map_sub]; simp; positivity
  rw [term_eq]
  refine mul_le_mul (pow_le_of_le_one q0.le q1.le i.succ_ne_zero) (s (s (t _ ?_) (t c le_sup_left)) (t d le_sup_right) _) (norm_nonneg _) q0.le
  simpa only [r, B.teichmuller_apply, B.norm_sharp, map_add] using IsUltrametricDist.norm_add_le_max _ _

theorem term_pow_le (h : m ≤ n) : B.term n x i ^ p ^ n ≤ B.term m x i ^ p ^ m := by
  simp only [term_eq, mul_pow, B.norm_teichmuller_pow, ← pow_mul]
  exact mul_le_mul_of_nonneg_right (qle (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp.1.pos h))) (norm_nonneg _)

theorem conv_mono (h : m ≤ n) (c : B.Conv m x) : B.Conv n x := null_of (fun _ => term_nonneg) fun ε e =>
  ((Tendsto.pow c (p ^ m)).eventually_le_const (u := ε ^ p ^ n) (by rw [zero_pow (NeZero.ne _)]; positivity)).mono
    fun _ l => le_of_pow_le_pow_left₀ (NeZero.ne _) e.le ((term_pow_le h).trans l)

theorem ev_pow_ge (h : 1 < M) (r : ℝ) : ∀ᶠ n : ℕ in atTop, r ≤ M ^ p ^ n :=
  ((tendsto_pow_atTop_atTop_of_one_lt h).comp (tendsto_pow_atTop_atTop_of_one_lt hp.1.one_lt)).eventually_ge_atTop r

theorem ev_bd (c : B.Conv m x) (h : 1 < M) : ∀ᶠ n in atTop, Bd n M x := by
  obtain ⟨r, -, hr⟩ := exists_bd c
  filter_upwards [ev_pow_ge (p := p) h (r ^ p ^ m), eventually_ge_atTop m] with n a l i
  exact le_of_pow_le_pow_left₀ (NeZero.ne _) (by linarith) ((term_pow_le l).trans ((pow_le_pow_left₀ term_nonneg (hr i) _).trans a))

theorem conv_of_mul_p (c : B.Conv n (x * p)) : B.Conv n x := by
  have := ((tendsto_add_atTop_iff_nat 1).2 c).div_const (p : ℝ)⁻¹
  simp only [term_p, mul_div_cancel_right₀ _ (q0 (p := p)).ne', zero_div] at this; exact this

end ArtinSoluble.P.Bdry
