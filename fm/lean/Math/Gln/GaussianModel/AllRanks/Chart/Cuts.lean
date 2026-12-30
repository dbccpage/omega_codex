import Gln.GaussianModel.AllRanks.Chart.Weights

noncomputable section

namespace Grand.Tube

open Matrix Set Limit Ample AtomicBall
open Entry (Moderate)

variable {n : ℕ} {N : Window} {c : Chain n} {R R' T r t a : ℝ} {k : ℤ} {B : AtomicBall n N}

theorem coord_eq {j} (f : FramedBall n N j) (u : f.Atom) : f.coord u = (N.den : ℝ)⁻¹ • pt u.1 := by ext; simp [div_eq_inv_mul]

theorem length_eq {j} (f : FramedBall n N j) (u : f.Atom) :
    (N.den : ℝ) ^ 2 * (f.quad (f.coord u) + ‖(f.addr u).1‖ ^ 2) = quad f.q (pt u.1) + (f.g *ᵥ pt u.1) ⬝ᵥ (f.g *ᵥ pt u.1) := by
  have e (v : Fin n → ℝ) : ‖WithLp.toLp 2 v‖ ^ 2 = v ⬝ᵥ v := by rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]
  have d := NeZero.ne (N.den : ℝ)
  rw [FramedBall.addr_fst, BallForms.pos_apply, e, BallForms.quad, ← quad, ← quad_gram, ← quad_gram, coord_eq, quad_smul_vec, quad_smul_vec]
  field_simp

theorem moderate_of_spaced (s : B.Spaced T) (b : B.BlurLE T) (o : 1 ≤ T) (l : (n + N.den) * T ≤ r) : Moderate r B := by
  have d : (1 : ℝ) ≤ N.den := Nat.one_le_cast.2 (NeZero.pos N.den)
  have p : 0 ≤ n * T := by positivity
  have u : 1 ≤ N.den * T := one_le_mul_of_one_le_of_one_le d o
  have v : 1 ≤ r := by linarith
  refine ⟨(Real.sqrt_le_left (by linarith)).2 ?_, fun {j} f e w z => Real.le_sqrt_of_sq_le ?_⟩
  · have : B.q'.trace ≤ ∑ _ : Fin n, T := Finset.sum_le_sum fun i _ => by simpa using b (Pi.single i 1)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this; nlinarith
  have h := (s j f e _ z).trans (mul_le_mul_of_nonneg_left (form_le_length f.g f.q f.q'_nonneg _) (by linarith))
  rw [← length_eq, ← mul_assoc] at h
  rw [inv_pow, inv_le_iff_one_le_mul₀' (by positivity)]
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (add_nonneg (quad_nonneg f.q_nonneg _) (sq_nonneg _)))
  calc _ ≤ T ^ 2 * N.den ^ 2 := by gcongr; nlinarith
    _ ≤ _ := by rw [← mul_pow]; gcongr; linarith

theorem spaced_of_moderate (h : Moderate r B) (o : 1 ≤ r) (l : (n + 1) * r ^ 4 ≤ T) : B.Spaced T ∧ B.BlurLE T := by
  obtain ⟨j, f, rfl⟩ := B.exists_frame
  have u := (Real.sqrt_le_left (by linarith)).1 h.radius
  rw [AtomicBall.q'_ball] at u
  have b := quad_le_of_diag f.q'_nonneg fun i => (Finset.single_le_sum (f := fun i => f.q' i i) (fun _ _ => f.q'_nonneg.diag_nonneg) (Finset.mem_univ i)).trans u
  rw [Fintype.card_fin] at b
  have w : r ^ 2 ≤ r ^ 4 := pow_le_pow_right₀ o (by omega)
  refine ⟨AtomicBall.Spaced.mono (R := r ^ 2 * (1 + n * r ^ 2)) (spaced_ball.2 fun t z => ?_) (by linarith), fun ξ => (AtomicBall.q'_ball f ▸ b ξ).trans ?_⟩
  · have v := (Real.le_sqrt' (by positivity)).1 (h.length f rfl (t, 0) z)
    have := (v.trans (le_mul_of_one_le_left ((sq_nonneg _).trans v) (one_le_pow₀ (n := 2) (Nat.one_le_cast.2 (NeZero.pos N.den))))).trans
      ((length_eq f _).trans_le (length_le_form f.g f.q_nonneg f.q'_nonneg (by positivity) b _))
    rwa [inv_pow, inv_le_iff_one_le_mul₀' (by positivity), ← mul_assoc] at this
  · exact mul_le_mul_of_nonneg_right (le_trans (by gcongr ?_ * ?_; linarith) l) (dot_nonneg ξ)

theorem density_move_le (B : AtomicBall n N) (l : Real.exp (2 * |a|) ≤ T) : (B.move a).density ≤ T ^ n * B.density := by
  have o : 1 ≤ T := (Real.one_le_exp (by positivity)).trans l
  rcases ne_or_eq B.rank n with r | r
  · rw [density_of_rank r, density_of_rank (by simpa), mul_zero]
  obtain ⟨d, x, p, rfl⟩ := exists_datum r
  have q := p.flow (Real.exp_pos (2 * a))
  rw [d.move_ball p, d.density_ball p, d.density_ball q, mul_left_comm]
  gcongr
  refine (Coord.det_le_iff p.posDef q.posDef (by positivity)).1
    ((det_le_of_le q.posDef p.posSemidef (p.le_flow (Real.exp_pos _) ((exp_le_abs a).1.trans l) o)).trans ?_)
  rw [Fintype.card_fin]; exact mul_le_mul_of_nonneg_right (le_self_pow₀ (one_le_pow₀ o) two_ne_zero) q.posDef.det_pos.le

theorem le_density_move (B : AtomicBall n N) (l : Real.exp (2 * |a|) ≤ T) : B.density ≤ T ^ n * (B.move a).density := by
  simpa [move_move] using density_move_le (B.move a) (a := -a) (T := T) (by simpa)

theorem density_of_cut_ne_zero (z : exactCut N k a B ≠ 0) (l : Real.exp (2 * |a|) ≤ T) : B.density ≤ T ^ n * (2 * (11 / 10) ^ k) := by
  have o : 0 ≤ T := (Real.exp_pos _).le.trans l
  refine (le_density_move B l).trans ?_
  gcongr; linarith [lt_of_not_ge (mt stepAt_eq_zero z), (by positivity : (0 : ℝ) < (11 / 10) ^ k)]

theorem density_of_cut_ne_one (z : exactCut N k a B ≠ 1) (l : Real.exp (2 * |a|) ≤ T) : (11 / 10) ^ k ≤ 2 * (T ^ n * B.density) := by
  linarith [lt_of_not_ge (mt stepAt_eq_one z), (by positivity : (0 : ℝ) < (11 / 10) ^ k), density_move_le B l]

variable (n) in
theorem exists_cutPower : ∃ C : ℕ, ∀ (N : Window) (T : ℝ), 2 ≤ T → N.size ≤ T → (∀ B : AtomicBall n N, B.Spaced T → B.BlurLE T → Moderate (T ^ C) B) ∧
    ∀ c ∈ Omega (n := n) N T, ∀ t ∈ c.times N.mod, (c.ball N t).density ≤ T ^ (n + 2) → Moderate (T ^ C) (c.ball N t) := by
  obtain ⟨C, h⟩ := exists_heightLE_of_density n
  obtain ⟨A, hA⟩ := exists_le_pow n
  refine ⟨A + 1 + 1 + ((n + 2) * C + 1), fun N T o l => ?_⟩
  have u : T ≤ T ^ ((n + 2) * C + 1) := le_self_pow₀ (by linarith) (by simp)
  have v : T ≤ T ^ (n + 2) := le_self_pow₀ (by linarith) (by simp)
  have k {B : AtomicBall n N} {S} (w : S ≤ T ^ ((n + 2) * C + 1)) (s : B.Spaced S) (b : B.BlurLE S) : Moderate (T ^ (A + 1 + 1 + ((n + 2) * C + 1))) B :=
    moderate_of_spaced (s.mono w) (b.mono w) (by linarith) <| by
      rw [pow_add T (A + 1 + 1)]; gcongr; exact add_le_pow o (hA T o) (by simpa using (den_le_size N).trans l)
  refine ⟨fun B => k u, fun c m t e d => ?_⟩
  obtain ⟨t₀, e₀, b⟩ := id m
  rcases le_total t t₀ with a | a
  · exact k u ((precedes e₀ a).spaced (by linarith) b.shapeLE.spaced) ((precedes e₀ a).blurLE b.blurLE)
  have := h N _ (o.trans v) (l.trans v) c (Omega_mono v m) t e (b.shapeLE.le_density.trans
    (mul_le_mul (pow_le_pow_two o (by omega)) (precedes e a).density_le (density_nonneg _) (by positivity))) d
  exact k (pow_mul T (n + 2) C ▸ pow_le_pow_two o (by omega)) this.shapeLE.spaced this.blurLE

variable (n) in
theorem exists_coverPower (A : ℕ) : ∃ C : ℕ, ∀ (N : Window) (T : ℝ), 2 ≤ T → N.size ≤ T → ∀ B : AtomicBall n N, Moderate (2 * T ^ A) B →
    B.Spans T ∨ 1 ≤ T ^ (n + 2) * B.density → B.HeightLE (T ^ C) := by
  obtain ⟨C, h⟩ := exists_shapeLE n
  obtain ⟨D, hD⟩ := Bounded.exists_le (R := fun T : ℝ => T) (b := fun T => max ((n + 1) * (2 * T ^ A) ^ 4) (T ^ (n + 2))) (by have := Bounded.self (R := fun T : ℝ => T); bounded)
  refine ⟨D * C + D, fun N T o l B m k => ?_⟩
  obtain ⟨u, v⟩ := max_le_iff.1 (big_eq o ▸ hD T : _ ≤ T ^ D)
  have w := (le_self_pow₀ (by linarith) (by simp)).trans v
  obtain ⟨s, b⟩ := spaced_of_moderate m (by linarith [one_le_pow₀ (n := A) (by linarith : 1 ≤ T)]) u
  exact ((h N B _ (o.trans w) (k.imp (fun k => ⟨s, k.mono w⟩) fun k => .inl ⟨s, l.trans w, k.trans (mul_le_mul_of_nonneg_right v B.density_nonneg)⟩)).mono
    (pow_mul T D C ▸ pow_le_pow_two o (by omega))).heightLE (b.mono (pow_le_pow_two o (by omega)))

variable (n N) in
def reach (R : ℝ) : ℝ := (big R * big N.size) ^ (n + 1)

theorem mul_le_reach : big R * big N.size ≤ reach n N R := le_self_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_big _) (one_le_big _)) (by simp)

theorem two_mul_le_reach : 2 * R ≤ reach n N R := le_trans (by nlinarith [two_le_big N.size, le_big R, big_pos R]) mul_le_reach

theorem le_reach : R ≤ reach n N R := le_trans (by nlinarith [two_le_big N.size, le_big R, big_pos R]) mul_le_reach

theorem size_le_reach : N.size ≤ reach n N R := le_trans (by nlinarith [two_le_big R, le_big N.size, big_pos N.size]) mul_le_reach

theorem two_le_reach : 2 ≤ reach n N R := le_trans (by nlinarith [two_le_big R, two_le_big N.size]) mul_le_reach

theorem one_le_reach : 1 ≤ reach n N R := one_le_two.trans two_le_reach

variable (n N) in
def cutRadius (R : ℝ) : ℝ := reach n N R ^ (exists_cutPower n).choose

variable (n N) in
def coverHeight (R : ℝ) : ℝ := 2 * reach n N R ^ (exists_coverPower n (exists_cutPower n).choose).choose

theorem one_le_cutRadius : 1 ≤ cutRadius n N R := one_le_pow₀ one_le_reach

def plateau (N : Window) (R : ℝ) (B : AtomicBall n N) : ℝ := cover N (coverHeight n N R) B * cut (cutRadius n N R) B

def basicCut (N : Window) (R : ℝ) (k : ℤ) (a : ℝ) (B : AtomicBall n N) : ℝ :=
  cut (cutRadius n N R) B - plateau N R B + plateau N R B * exactCut N k a B

theorem basicCut_sub (R k a k' a') (B : AtomicBall n N) :
    basicCut N R k' a' B - basicCut N R k a B = plateau N R B * (exactCut N k' a' B - exactCut N k a B) := by unfold basicCut; ring

theorem plateau_nonneg (R) (B : AtomicBall n N) : 0 ≤ plateau N R B := mul_nonneg (cover_nonneg _ _) (cut_nonneg _ _)

theorem plateau_le_cut (R) (B : AtomicBall n N) : plateau N R B ≤ cut (cutRadius n N R) B := mul_le_of_le_one_left (cut_nonneg _ _) (cover_le_one _ _)

theorem plateau_le_one (R) (B : AtomicBall n N) : plateau N R B ≤ 1 := (plateau_le_cut R B).trans (cut_le_one _ _)

theorem basicCut_nonneg (R k a) (B : AtomicBall n N) : 0 ≤ basicCut N R k a B :=
  add_nonneg (sub_nonneg.2 (plateau_le_cut R B)) (mul_nonneg (plateau_nonneg R B) (exactCut_nonneg ..))

theorem basicCut_le_cut (R k a) (B : AtomicBall n N) : basicCut N R k a B ≤ cut (cutRadius n N R) B := by
  unfold basicCut; linarith [mul_le_of_le_one_right (plateau_nonneg R B) (exactCut_le_one k a B)]

theorem basicCut_le_one (R k a) (B : AtomicBall n N) : basicCut N R k a B ≤ 1 := (basicCut_le_cut ..).trans (cut_le_one _ _)

theorem cut_of_spaced (s : B.Spaced (reach n N R)) (b : B.BlurLE (reach n N R)) : cut (cutRadius n N R) B = 1 :=
  cut_eq_one (zero_lt_one.trans_le one_le_cutRadius) (((exists_cutPower n).choose_spec N _ two_le_reach size_le_reach).1 B s b)

theorem plateau_eq_cut (h : B.Spans (reach n N R) ∨ 1 ≤ reach n N R ^ (n + 2) * B.density) : plateau N R B = cut (cutRadius n N R) B :=
  mul_left_eq_self₀.2 <| or_iff_not_imp_right.2 fun z =>
    cover_eq_one ((exists_coverPower n _).choose_spec N _ two_le_reach size_le_reach B (moderate_of_cut z) h) le_rfl

theorem plateau_eq_one (h : B.HeightLE (reach n N R)) : plateau N R B = 1 :=
  (plateau_eq_cut (.inl h.shapeLE.spans)).trans (cut_of_spaced h.shapeLE.spaced h.blurLE)

theorem heightLE_of_plateau (z : plateau N R B ≠ 0) : B.HeightLE (2 * coverHeight n N R) := heightLE_of_cover (left_ne_zero_of_mul z)

theorem basicCut_eq_zero (s : B.Spans (reach n N R)) (z : exactCut N k a B = 0) : basicCut N R k a B = 0 := by simp [basicCut, plateau_eq_cut (.inl s), z]

theorem basicCut_eq_one (s : B.Spaced (reach n N R)) (b : B.BlurLE (reach n N R)) (z : exactCut N k a B = 1) : basicCut N R k a B = 1 := by
  simp [basicCut, cut_of_spaced s b, z]

theorem basicCut_origin (h : n ≠ 0) (R k a) : basicCut N R k a (0 : AtomicBall n N) = 1 := by
  simp [basicCut, exactCut_origin h, cut_zero (zero_lt_one.trans_le one_le_cutRadius)]

variable (n N) in
structure InReach (R : ℝ) (k : ℤ) (a : ℝ) : Prop where
  index : (11 / 10 : ℝ) ^ k.natAbs ≤ reach n N R
  move : Real.exp (2 * |a|) ≤ reach n N R

theorem inReach_of_le (h : (11 / 10 : ℝ) ^ k.natAbs ≤ R) : InReach n N R k 0 := ⟨h.trans le_reach, by simpa using one_le_reach⟩

theorem inReach_zero : InReach n N R 0 0 := ⟨by simpa using one_le_reach, by simpa using one_le_reach⟩

theorem _root_.Grand.Chart.Adapted.inReach {U : Chart n N} (A : U.Adapted k) (l : U.height ≤ R) : InReach n N R k 0 := by
  refine ⟨?_, by simpa using one_le_reach⟩
  have h : (U.datum.ball U.box.center).ShapeLE (big R) :=
    (Datum.shapeLE_ball _ U.box.center_le.proper).2 ⟨1, by simpa using U.box.center_le.1.mono (l.trans (le_big R))⟩
  have o : 2 ≤ big R * big N.size := by nlinarith [two_le_big R, two_le_big N.size]
  have u : U.density ≤ (big R * big N.size) ^ n := (h.density_le (le_big _)).trans_eq (by ring)
  have v : 1 ≤ (big R * big N.size) ^ n * U.density := (h.mono (le_mul_of_one_le_right (big_pos R).le (one_le_big N.size))).le_density
  rw [reach, pow_succ, ← zpow_natCast (11 / 10 : ℝ)]
  generalize big R * big N.size = T at o u v
  have p : 0 < T ^ n := by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left o p.le)
  obtain e | e : (k.natAbs : ℤ) = k ∨ (k.natAbs : ℤ) = -k := by omega
  · rw [e]; linarith [A.lower]
  · rw [e, _root_.zpow_neg, inv_le_iff_one_le_mul₀ (by positivity)]; linarith [mul_le_mul_of_nonneg_left A.upper p.le]

theorem InReach.basicCut_eq (h : InReach n N R k a) (m : c ∈ Omega N (reach n N R)) (e : t ∈ c.times N.mod) :
    basicCut N R k a (c.ball N t) = exactCut N k a (c.ball N t) := by
  have o := two_le_reach (n := n) (N := N) (R := R)
  have u (z : exactCut N k a (c.ball N t) ≠ 0) : cut (cutRadius n N R) (c.ball N t) = 1 :=
    cut_eq_one (zero_lt_one.trans_le one_le_cutRadius) <| ((exists_cutPower n).choose_spec N _ o size_le_reach).2 c m t e <|
      (density_of_cut_ne_zero z h.move).trans (by rw [pow_add, sq]; gcongr; exact (zpow_le_abs k).1.trans h.index)
  have v (z : exactCut N k a (c.ball N t) ≠ 1) : plateau N R (c.ball N t) = cut (cutRadius n N R) (c.ball N t) := plateau_eq_cut <| .inr <| by
    have := (c.ball N t).density_nonneg
    calc (1 : ℝ) = ((11 / 10) ^ k)⁻¹ * (11 / 10) ^ k := (inv_mul_cancel₀ (by positivity)).symm
      _ ≤ reach n N R * (reach n N R * (reach n N R ^ n * (c.ball N t).density)) := by
        gcongr; exacts [(zpow_le_abs k).2.trans h.index, (density_of_cut_ne_one z h.move).trans (by gcongr)]
      _ = _ := by ring
  unfold basicCut; grind

theorem total_congr {W W' : AtomicBall n N → ℝ} (z : W 0 = W' 0) (h : ∀ t ∈ c.times N.mod, W (c.ball N t) = W' (c.ball N t)) : c.total N W = c.total N W' := by
  rw [Chain.total, indicator_congr h, z, Chain.total]

theorem InReach.half_eq (h : InReach n N R k a) (m : c ∈ Omega N (reach n N R)) (φ) : half (basicCut N R k a) φ c = half (exactCut N k a) φ c :=
  total_congr (by rw [basicCut_origin c.dim_ne_zero, exactCut_origin c.dim_ne_zero]) fun t e => by rw [h.basicCut_eq m e]

theorem InReach.hodge_eq (h : InReach n N R k a) (m : c ∈ Omega N (reach n N R)) (φ) : hodge (basicCut N R k a) φ c = hodge (exactCut N k a) φ c :=
  total_congr (by rw [basicCut_origin c.dim_ne_zero, exactCut_origin c.dim_ne_zero]) fun t e => by rw [h.basicCut_eq m e]

theorem _root_.Grand.Chart.mem_reach {U : Chart n N} (m : c ∈ U.patch) (l : U.height ≤ R) : c ∈ Omega N (reach n N R) :=
  Omega_mono (le_trans (by linarith) two_mul_le_reach) (U.patch_subset m)

variable {ι : Type} {R S a : ι → ℝ} {N : ι → Window} {k : ι → ℤ} (hN : Bounded R fun i => ((N i).size : ℝ)) (hS : Bounded R S)

include hN hS

theorem bounded_reach : Bounded R fun i => reach n (N i) (S i) := (hS.big.mul hN.big).pow _

theorem bounded_coverHeight : Bounded R fun i => coverHeight n (N i) (S i) := (Bounded.const 2).mul ((bounded_reach hN hS).pow _)

theorem weight_cut : Weight R N fun i => cut (n := n) (cutRadius n (N i) (S i)) := .cut ((bounded_reach hN hS).pow _) fun _ => one_le_cutRadius

theorem exceptional_plateau : Exceptional R N fun i => plateau (n := n) (N i) (S i) := (exceptional_cover hN (bounded_coverHeight hN hS)).mul (weight_cut hN hS)

theorem basic_basicCut (hk : Bounded R fun i => (11 / 10 : ℝ) ^ (k i).natAbs) (ha : Bounded R fun i => Real.exp (2 * |a i|)) :
    Basic R N fun i => basicCut (n := n) (N i) (S i) (k i) (a i) :=
  ⟨hN, ((weight_cut hN hS).sub (exceptional_plateau hN hS).weight).add ((exceptional_plateau hN hS).mul_exactCut hk ha).weight,
    fun i => 2 * cutRadius n (N i) (S i), (Bounded.const 2).mul ((bounded_reach hN hS).pow _), fun _ => mul_pos two_pos (zero_lt_one.trans_le one_le_cutRadius),
    fun _ _ z => moderate_of_cut (((basicCut_nonneg ..).lt_of_ne' z).trans_le (basicCut_le_cut ..)).ne'⟩

end Grand.Tube
