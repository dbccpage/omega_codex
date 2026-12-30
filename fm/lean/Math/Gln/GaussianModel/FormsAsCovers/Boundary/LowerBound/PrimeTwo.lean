import Gln.GaussianModel.FormsAsCovers.Boundary.LowerBound.TriangularDivisor
import Gln.GaussianModel.FormsAsCovers.SheafTests.Tubes.Main
import Gln.GaussianModel.AllRanks.TestFunctions.LocalComponents

noncomputable section
namespace FormsAsCovers.Boundary.Lower
open Grand Grand.𝔸 Grand.Chain Grand.Chain.Blocks MeasureTheory Finset
open Tube (Stays duration)
open scoped Matrix
variable {n k : ℕ} {c : Chain n} {s a b ρ : ℝ} {x : Fin n → 𝔸} {t : Fin n → Fin n → 𝔸} {y w : 𝔸} {q : ℚ}

theorem smul_mem_stab (z : q ≠ 0) (m : x ∈ c.fwd.stab s) : q • x ∈ c.fwd.stab (c.fwd.scale q s) := scalarGL_mulVec z x ▸ (c.carries_scale z).mem_stab m

theorem Standard.cubeUpto_scale (h : Standard c) (m : ℤ) (s) : cubeUpto c (c.fwd.scale (2 ^ m) s) = cubeUpto c s - m * c.anomaly 2 := by
  have (m : ℤ) : cubeUpto c (c.fwd.scale (2 ^ (m - 1)) s) = cubeUpto c (c.fwd.scale (2 ^ m) s) + c.anomaly 2 := by
    rw [zpow_sub_one₀ two_ne_zero, mul_comm, c.fwd.scale_mul (by simp) (by positivity), h.period]
  induction m with
  | zero => simp
  | succ m ih => have := this (m + 1); rw [add_sub_cancel_right] at this; push_cast at ih ⊢; linarith
  | pred m ih => rw [this, ih]; push_cast; ring

theorem Standard.zpow_mem (h : Standard c) (mem : x ∈ c.fwd.stab a) (m : ℤ) (l : cubeUpto c a - m * c.anomaly 2 ≤ cubeUpto c b) : (2 ^ m : ℚ) • x ∈ c.fwd.stab b :=
  c.stab_mono (strictMono_cubeUpto.le_iff_le.1 ((h.cubeUpto_scale m a).trans_le l)) (smul_mem_stab (by positivity) mem)

def odd : AddSubgroup 𝔸 := (⊥ : AddSubgroup ℝ).prod (⨅ m : ℤ, multiples (2 ^ m))

theorem mem_odd : y ∈ odd ↔ y.1 = 0 ∧ ∀ m : ℤ, y.2 ∈ multiples (2 ^ m) := .and .rfl AddSubgroup.mem_iInf

theorem odd_le : odd ≤ null := fun _ h => mem_null.2 ⟨h.1, by simpa using (mem_odd.1 h).2 1⟩

theorem zpow_mem_odd (h : y ∈ odd) (m : ℤ) : (2 ^ m : ℚ) • y ∈ odd := mem_odd.2 ⟨by simp [(mem_odd.1 h).1], fun l => by
  simpa [← zpow_add₀] using smul_mem_multiples (2 ^ m) ((mem_odd.1 h).2 (l - m))⟩

def Holds (c : Chain n) (s : ℝ) (v : Fin n → 𝔸) : Prop := ∃ x ∈ c.fwd.stab s, ∀ i, x i - v i ∈ odd

theorem holds_int (h : ∀ j, Holds c s (Pi.single j 1)) (v : Fin n → ℤ) : Holds c s (v ·) := by
  choose x m e using h
  exact ⟨∑ j, v j • x j, sum_mem fun j _ => zsmul_mem (m j) _, fun i => by simpa [mul_sub, Pi.single_apply] using sum_mem (t := univ) fun j _ => zsmul_mem (e j i) (v j)⟩

theorem integral_of_odd {v : Fin n → ℤ} (h : ∀ i, x i - v i ∈ odd) : Integral x := fun i => by
  simpa using add_mem (int_of_null (odd_le (h i))) (intCast_mem Zhat (v i))

theorem Standard.stays (h : Standard c) (z : 0 < c.anomaly 2) (B : ∀ j, Holds c a (Pi.single j 1)) (A : HasIntegerLeadingCoords c 0 b) (ab : a ≤ b) :
    Stays c ∧ cubeUpto c b - cubeUpto c a ≤ duration c := by
  have sharp : c.fwd.BeginsSharp := fun s => .inr (h.ball s)
  have atom : c.Atomic b := by
    obtain ⟨s, l⟩ := c.exists_atomic
    obtain ⟨m, lt⟩ := exists_int_gt ((cubeUpto c b - cubeUpto c s) / c.anomaly 2)
    exact (c.carries_scale (k := 2 ^ m) (by positivity)).atomic.1 (l.mono (strictMono_cubeUpto.le_iff_le.1 (by rw [h.cubeUpto_scale]; linarith [(div_lt_iff₀ z).1 lt])))
  have mem {s} (l : a ≤ s) (r : s ≤ b) : c.time 1 s ∈ Tube.stay c (Tube.grid n) := ⟨(atom.mono r).time_mem 1, AddSubgroup.ext fun u => by
    change (∃ x ∈ c.group 1 _, _) ↔ _
    rw [(atom.mono r).group_time 1]
    have e (v) : ∃ x ∈ c.fwd.stab s, real x = Tube.ι v ∧ finite x ∈ lattice (Fin n) 1 := (holds_int B v).imp fun x m =>
      ⟨c.stab_mono l m.1, by ext i; exact sub_eq_zero.1 (m.2 i).1, integral_iff.1 (integral_of_odd m.2)⟩
    refine ⟨?_, fun ⟨v, k⟩ => k ▸ e v⟩
    rintro ⟨x, m, rfl, i⟩
    obtain ⟨y, my, e, iy⟩ := e fun j => round (x j).1
    refine ⟨_, e.symm.trans (PiLp.ext fun j => .symm (sub_eq_zero.1 (A.small (c.stab_mono r (sub_mem m my)) (integral_iff.2 (sub_mem i iy)) (fun j _ => ?_) j (by simp)).1))⟩
    change |_ - real y j| < 1
    rw [e]; exact (abs_sub_round _).trans_lt (by norm_num)⟩
  have S : Stays c := ⟨sharp.z_eq_zero, _, mem ab le_rfl⟩
  simp only [S.stay_eq] at mem
  refine ⟨S, le_trans ?_ (sub_le_sub (mem ab le_rfl).2.le (mem le_rfl ab).1)⟩
  have K := isCompact_box (ι := Fin n) 0 (1 : ℕ)
  rw [sharp.time_sub 1 atom ab, cubeUpto, cubeUpto, c.upto_sub ab, ← integral_indicator_one K.measurableSet]
  refine integral_mono_ae (c.fwd.integrable ..) ((integrableOn_const K.measure_ne_top).integrable_indicator K.measurableSet) (((h.ball b).1 a).mono fun x m =>
    le_of_ne_zero (Set.indicator_nonneg (by simp) _) fun z => (cube_le x).trans (Set.indicator_of_mem ?_ 1).ge)
  have ⟨i, l⟩ := of_cube z
  exact ⟨norm_le_zero_iff.2 (PiLp.ext fun j => (A.small m i (fun j _ => l j) j (by simp)).1), integral_iff.1 i⟩

def twoPowDiagonal (m : Fin n → ℤ) : GL (Fin n) 𝔸 :=
  ratGL ⟨.diagonal (2 ^ m ·), .diagonal fun i => 2 ^ (-m i), by simp [zpow_ne_zero], by simp [zpow_ne_zero]⟩

theorem val_diagonal_two_zpow (m : Fin n → ℤ) : (twoPowDiagonal m).1 = .diagonal fun i => algebraMap ℚ 𝔸 (2 ^ m i) := Matrix.diagonal_map (map_zero _)

theorem diagonal_two_zpow_mulVec (m : Fin n → ℤ) (x) : (twoPowDiagonal m).1 *ᵥ x = fun i => (2 ^ m i : ℚ) • x i := by ext1; rw [val_diagonal_two_zpow, Matrix.mulVec_diagonal, Algebra.smul_def]

theorem Standard.slide {a : Fin n → ℝ} (h : Standard c) (z : 0 < c.anomaly 2) (mono : Monotone a) (B : ∀ j, Holds c (a j) (Pi.single j 1))
    (A : ∀ (k : Fin n) s, cubeUpto c s ≤ cubeUpto c (a k) + ρ → HasIntegerLeadingCoords c k s) (big : 2 * c.anomaly 2 < ρ) :
    ∃ m : ℝ → ℤ, Stays ((twoPowDiagonal (m ∘ a))⁻¹ • c) ∧ ρ - 2 * c.anomaly 2 ≤ duration ((twoPowDiagonal (m ∘ a))⁻¹ • c) := by
  obtain ⟨s, top⟩ := Finite.exists_le a
  have floor {u} (p : 0 ≤ u) : ⌊u / c.anomaly 2⌋₊ * c.anomaly 2 ≤ u ∧ u < (⌊u / c.anomaly 2⌋₊ + 1) * c.anomaly 2 :=
    ⟨(le_div_iff₀ z).1 (Nat.floor_le (by positivity)), (div_lt_iff₀ z).1 (Nat.lt_floor_add_one _)⟩
  let m (k) := ⌊(cubeUpto c s - cubeUpto c (a k)) / c.anomaly 2⌋₊
  have hm (k) : m k * c.anomaly 2 ≤ _ ∧ _ < (m k + 1) * c.anomaly 2 := floor (sub_nonneg.2 (strictMono_cubeUpto.monotone (top k)))
  have anti : Antitone m := fun i j l => by have := (strictMono_cubeUpto (c := c)).monotone (mono l); simp only [m]; gcongr
  obtain ⟨L, l1, l2⟩ : ∃ L : ℤ, (L + 1) * c.anomaly 2 ≤ ρ ∧ ρ < (L + 1 + 1) * c.anomaly 2 := ⟨⌊ρ / c.anomaly 2⌋₊ - 1, by simpa using floor (u := ρ) (by linarith)⟩
  have wb := h.cubeUpto_scale (-L) s
  rw [Int.cast_neg] at wb
  have le : s ≤ c.fwd.scale (2 ^ (-L)) s := (strictMono_cubeUpto (c := c)).le_iff_le.1 (by linarith)
  refine ⟨fun r => -⌊(cubeUpto c s - cubeUpto c r) / c.anomaly 2⌋₊, ?_⟩
  change Stays ((twoPowDiagonal fun k => -m k)⁻¹ • c) ∧ _ ≤ duration ((twoPowDiagonal fun k => -m k)⁻¹ • c)
  have B' (j) : Holds ((twoPowDiagonal fun k => -m k)⁻¹ • c) s (Pi.single j 1) := by
    obtain ⟨x, mem, e⟩ := B j
    refine ⟨fun i => (2 ^ (m i - m j : ℤ) : ℚ) • x i, mem_stab_moved.2 ?_, fun i => ?_⟩
    · convert h.zpow_mem (b := s) mem (-m j) (by push_cast; linarith [hm j]) using 1
      ext1; simp only [diagonal_two_zpow_mulVec, smul_smul, ← zpow_add₀ (two_ne_zero (α := ℚ)), sub_eq_add_neg, neg_add_cancel_left, Pi.smul_apply]
    · have := zpow_mem_odd (e i) (m i - m j)
      by_cases k : i = j <;> simpa [k] using this
  have A' : HasIntegerLeadingCoords ((twoPowDiagonal fun k => -m k)⁻¹ • c) 0 (c.fwd.scale (2 ^ (-L)) s) := fun k _ x mem int hi => by
    choose v hv using fun j => exists_int_sub_mem (mem_multiples_one.2 (int j)) (pow_ne_zero (m j) two_ne_zero)
    obtain ⟨y, my, e⟩ := holds_int B' fun j => if j < k then v j else 0
    replace mem := smul_mem_stab (q := 2 ^ (m k : ℤ)) (by positivity) (mem_stab_moved.1 (sub_mem mem (stab_mono _ le my)))
    simp only [diagonal_two_zpow_mulVec, Pi.smul_def, smul_smul, ← zpow_add₀ (two_ne_zero (α := ℚ)), ← sub_eq_add_neg] at mem
    have ey {j} (l : k ≤ j) : y j ∈ null := by simpa [l.not_gt] using odd_le (e j)
    have nat {j} (l : k ≤ j) (w : 𝔸) : (2 ^ (m k - m j : ℤ) : ℚ) • w = 2 ^ (m k - m j) • w := by rw [← Nat.cast_sub (anti l), ← Nat.cast_smul_eq_nsmul ℚ]; simp
    obtain ⟨r, e⟩ := A k _ (by rw [h.cubeUpto_scale]; push_cast; linarith [hm k]) k le_rfl _ mem (fun j => by
      obtain l | l := le_or_gt k j
      · simp only [nat l]; exact nsmul_mem (sub_mem (int j) (int_of_null (ey l))) _
      have : ((x - y) j).2 ∈ multiples (2 ^ (m j : ℤ)) := by
        simpa [l] using sub_mem (show (x j).2 - v j ∈ multiples (2 ^ (m j : ℤ)) by simpa using hv j) ((mem_odd.1 (e j)).2 (m j))
      have := smul_mem_multiples (2 ^ (m k - m j : ℤ)) this
      rw [← zpow_add₀ two_ne_zero, sub_add_cancel] at this
      exact mem_Zhat_of_multiples (N := 2 ^ m k) (by simpa using this)) fun j l => by simp only [nat l.le]; exact nsmul_mem (sub_mem (hi j l) (ey l.le)) _
    exact ⟨r, by simpa [sub_right_comm _ (y k)] using add_mem e (ey le_rfl)⟩
  have h' : Standard ((twoPowDiagonal fun k => -m k)⁻¹ • c) := ⟨fun s => isBall_smul (h.ball s) _, fun k => ⟨s, fun i _ => (B' i).imp fun x ⟨m, e⟩ => ⟨m,
    (isVec_single i).int.sub_iff.1 (int_of_null <| odd_le <| e ·), by simpa using odd_le (e i), fun j l => by simpa [l.ne'] using odd_le (e j)⟩, A'.mono le⟩⟩
  refine (h'.stays (by simpa) B' A' le).imp_right (le_trans ?_)
  erw [h'.cubeUpto_scale (-L) s]; simp only [smul_anomaly, Int.cast_neg]; linarith

def idem : 𝔸 := (1, single 2 1)

theorem idem_mul : idem * idem = idem := Prod.ext (mul_one _) (by simp [idem, ← map_mul])

theorem idem_odd (h : y.2 ∈ Zhat) : (1 - idem) * y ∈ odd := mem_odd.2 ⟨by simp [idem], fun m => (mem_multiples_iff_ev (by positivity)).2 fun p hp => by
  obtain rfl | ne := eq_or_ne p 2
  · simp [idem]; positivity
  have : ‖(2 : ℚ_[p])‖ = 1 := by simpa using Padic.norm_natCast_eq_one_iff (p := p) (n := 2) |>.2 ((Nat.coprime_primes hp.out Nat.prime_two).2 ne)
  simpa [idem, ev_single_ne ne, this] using mem_Zhat_iff.1 h p⟩

theorem mul_null (a : y.2 ∈ Zhat) (b : w ∈ null) : y * w ∈ null :=
  mem_null.2 ⟨by simp [(mem_null.1 b).1], by simpa using mul_mem_multiples (mem_multiples_one.2 a) b.2⟩

def frame (t : Fin n → Fin n → 𝔸) : Matrix (Fin n) (Fin n) 𝔸 := idem • (Matrix.of t)ᵀ + (1 - idem) • 1

theorem frame_sub (v : ∀ i, IsVec i (t i)) (j i) : frame t j i - t i j ∈ null := by
  convert odd_le (idem_odd (y := (Pi.single i 1 : Fin n → 𝔸) j - t i j) (sub_mem ((isVec_single i).int j) ((v i).int j))) using 1
  simp only [frame, Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply, Pi.single_apply, smul_eq_mul]; ring

theorem frame_int (v : ∀ i, IsVec i (t i)) (j i) : (frame t j i).2 ∈ Zhat := by simpa using add_mem (int_of_null (frame_sub v j i)) ((v i).int j)

theorem frame_low (v : ∀ i, IsVec i (t i)) {j i} (l : i ≤ j) : frame t j i - (1 : Matrix _ _ 𝔸) j i ∈ null := by
  simpa [Matrix.one_apply, Pi.single_apply] using add_mem (frame_sub v j i) ((v i).sub_mem (isVec_single i) l)

theorem det_null {A : Matrix (Fin n) (Fin n) 𝔸} (int : ∀ j i, (A j i).2 ∈ Zhat) (low : ∀ {j i}, i ≤ j → A j i - (1 : Matrix _ _ 𝔸) j i ∈ null) : A.det - 1 ∈ null := by
  induction n with
  | zero => simp
  | succ n ih =>
    have i (f g : Fin n → Fin (n + 1)) : (A.submatrix f g).det ∈ Zhat.comap (.snd ℝ _) :=
      Matrix.det_apply' (A.submatrix f g) ▸ sum_mem fun _ _ => mul_mem (intCast_mem ..) (prod_mem fun _ _ => int _ _)
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ, add_sub_right_comm]
    refine add_mem ?_ (sum_mem fun j _ => ?_)
    · simpa [mul_sub] using add_mem (mul_null (int 0 0) (ih (A := A.submatrix Fin.succ Fin.succ) (fun _ _ => int _ _) fun l => by
        simpa [Matrix.one_apply] using low (Fin.succ_le_succ_iff.2 l))) (low (le_refl 0))
    · rw [mul_comm]; exact mul_null (i _ _) (mul_null (pow_mem (neg_mem (one_mem Zhat)) _) (by simpa using low j.succ.zero_le))

theorem exists_idele (det : y - 1 ∈ null) (other : ∀ (p) [Fact p.Prime], p ≠ 2 → ev p y.2 = 1) : ∃ u : 𝔸ˣ, u.1 = y ∧ inorm u = 1 := by
  have two : ‖ev 2 y.2‖ = 1 := by
    have := (mem_multiples_iff_ev two_ne_zero).1 (mem_null.1 det).2 2
    simpa using Padic.norm_eq_of_norm_sub_lt_right (p := 2) (z1 := ev 2 y.2) (z2 := 1) (by simpa using this.trans_lt (by simpa using Padic.norm_p_lt_one (p := 2) : _ < (1 : ℝ)))
  have real : y.1 = 1 := sub_eq_zero.1 det.1
  have inv : y * (1, 1 - single 2 1 + single 2 (ev 2 y.2)⁻¹) = 1 := Prod.ext (by simpa) <| ext_ev fun p _ => by
    obtain rfl | ne := eq_or_ne p 2
    exacts [by simp [norm_ne_zero_iff.1 (two.trans_ne one_ne_zero)], by simp [ev_single_ne ne, other p ne]]
  have a : y.2 ∈ Zhat := by simpa using add_mem (int_of_null det) (one_mem Zhat)
  have b : 1 - single 2 1 + single 2 (ev 2 y.2)⁻¹ ∈ Zhat := add_mem (sub_mem (one_mem _) (single_mem_Zhat.2 (by simp))) (single_mem_Zhat.2 (by simp [two]))
  exact ⟨.mkOfMulEqOne _ _ inv, rfl, (inorm_of_unit (a := .mkOfMulEqOne _ _ inv) a b).trans (by simp [real])⟩

theorem exists_frame (v : ∀ i, IsVec i (t i)) : ∃ S : GL (Fin n) 𝔸, S.1 = frame t ∧ absDet S = 1 := by
  obtain ⟨u, e, one⟩ := exists_idele (det_null (frame_int v) (frame_low v)) fun p _ ne => by
    have : ((ev p).comp (.snd ℝ _)).mapMatrix (frame t) = 1 := by ext j i; simp [frame, idem, ev_single_ne ne, Matrix.one_apply]; split_ifs <;> simp [ev_single_ne ne]
    rw [← Matrix.det_one (n := Fin n), ← this, ← RingHom.map_det, RingHom.comp_apply, RingHom.coe_snd]
  obtain ⟨S, eS⟩ := (frame t).isUnit_iff_isUnit_det.2 ⟨u, e⟩
  exact ⟨S, eS, by rw [absDet, MonoidHom.comp_apply, show Matrix.GeneralLinearGroup.det S = u from Units.ext (by simp [eS, e]), one]⟩

theorem Standard.cubeUpto_le {S : GL (Fin n) 𝔸} (h : Standard c) (h' : Standard (S • c)) (z : 0 < c.anomaly 2)
    (l : cubeUpto (S • c) s ≤ cubeUpto (S • c) a + (ρ - c.anomaly 2)) : cubeUpto c s ≤ cubeUpto c a + ρ := by
  obtain ⟨m, lo, hi⟩ : ∃ m : ℤ, m * c.anomaly 2 ≤ ρ ∧ ρ < (m + 1) * c.anomaly 2 := ⟨_, (le_div_iff₀ z).1 (Int.floor_le _), (div_lt_iff₀ z).1 (Int.lt_floor_add_one _)⟩
  have : s ≤ (S • c).fwd.scale (2 ^ (-m)) a := (strictMono_cubeUpto (c := S • c)).le_iff_le.1 (by rw [h'.cubeUpto_scale, smul_anomaly, Int.cast_neg]; linarith)
  exact (strictMono_cubeUpto.monotone (b := c.fwd.scale _ a) this).trans (by rw [h.cubeUpto_scale, Int.cast_neg]; linarith)

theorem Standard.exists_tube {a : Fin n → ℝ} (h : Standard c) (z : 0 < c.anomaly 2) (mono : Monotone a) (v : ∀ i, IsVec i (t i)) (mem : ∀ i, t i ∈ c.fwd.stab (a i))
    (A : ∀ (k : Fin n) s, cubeUpto c s ≤ cubeUpto c (a k) + ρ → HasIntegerLeadingCoords c k s) (big : 3 * c.anomaly 2 < ρ) :
    ∃ (m : ℝ → ℤ) (T : GL (Fin n) 𝔸), T.1 = frame t * (twoPowDiagonal (m ∘ a)).1 ∧ absDet T = 1 ∧ Stays (T⁻¹ • c) ∧ ρ - 3 * c.anomaly 2 ≤ duration (T⁻¹ • c) := by
  obtain ⟨S, e, det⟩ := exists_frame v
  have B (j) : Holds (S⁻¹ • c) (a j) (Pi.single j 1) := by
    refine ⟨idem • Pi.single j 1 + (1 - idem) • t j, mem_stab_moved.2 ?_, fun i => ?_⟩
    · convert mem j using 1
      simp only [e, frame, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_single_one (Matrix.of t)ᵀ]
      ext1 i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply, Matrix.transpose_apply, Matrix.of_apply]
      linear_combination (2 * t j i - (Pi.single j 1 : Fin n → 𝔸) i - ((Matrix.of t)ᵀ *ᵥ t j) i) * idem_mul
    · convert idem_odd (y := t j i - (Pi.single j 1 : Fin n → 𝔸) i) (sub_mem ((v j).int i) ((isVec_single j).int i)) using 1
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have alive {k s} (A : HasIntegerLeadingCoords c k s) : HasIntegerLeadingCoords (S⁻¹ • c) k s := fun j l x m int hi => by
    have key {i} (l : j ≤ i) : (frame t *ᵥ x) i - x i ∈ null := by
      rw [← congrFun (Matrix.one_mulVec x) i, ← Pi.sub_apply, ← Matrix.sub_mulVec]
      exact sum_mem fun b _ => (le_or_gt b i).elim (fun a => mul_comm (x b) _ ▸ mul_null (int b) (frame_low v a)) fun a =>
        mul_null (by simpa [a.ne] using frame_int v i b) (hi b (l.trans_lt a))
    exact (A j l _ (e ▸ mem_stab_moved.1 m) (integral_iff.2 (finite_mulVec (frame t) x ▸ mulVec_mem_of_integral (frame_int v) (integral_iff.1 int)))
      fun i l => by simpa using add_mem (key l.le) (hi i l)).imp fun r a => by simpa using sub_mem a (key le_rfl)
  have h' : Standard (S⁻¹ • c) := ⟨fun s => isBall_smul (h.ball s) _, fun k => ⟨a k, fun i l => (B i).imp fun x ⟨m, e⟩ => ⟨stab_mono _ (mono (Nat.le_of_lt_succ l)) m,
    (isVec_single i).int.sub_iff.1 (int_of_null <| odd_le <| e ·), by simpa using odd_le (e i), fun j l => by simpa [l.ne'] using odd_le (e j)⟩, alive (A k _ (by linarith))⟩⟩
  obtain ⟨m, p, q⟩ := h'.slide (ρ := ρ - c.anomaly 2) (by simpa) mono B (fun k s l => alive (A k s (h.cubeUpto_le h' z l))) (by rw [smul_anomaly]; linarith)
  refine ⟨m, S * twoPowDiagonal (m ∘ a), by rw [← e]; rfl, by simp [det, twoPowDiagonal], ?_⟩
  rw [mul_inv_rev, mul_smul]
  exact ⟨p, by rw [smul_anomaly] at q; linarith⟩

end FormsAsCovers.Boundary.Lower
