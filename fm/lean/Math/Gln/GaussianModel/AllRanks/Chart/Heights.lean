import Gln.GaussianModel.AllRanks.Chart.Frames
import Gln.GaussianModel.AllRanks.Chart.ReductionTheory.SuccessiveMinima
import Gln.GaussianModel.AllRanks.Chart.ReductionTheory.Temperate

noncomputable section

namespace Grand

open Matrix Tube Set

variable {n j : ℕ} {N N' : Window} {R R' κ t t' : ℝ} {x y : Coord n} {B B' : AtomicBall n N} {c : Chain n}

namespace Tube.Coord

theorem density_sq (h : x.Q.PosDef) : x.density ^ 2 * x.Q.det = 1 := by
  rw [density, inv_pow, Real.sq_sqrt h.det_pos.le, inv_mul_cancel₀ h.det_pos.ne']

theorem det_le_iff (hx : x.Q.PosDef) (hy : y.Q.PosDef) (k : 0 ≤ κ) : x.Q.det ≤ κ ^ 2 * y.Q.det ↔ y.density ≤ κ * x.density := by
  have p := hx.det_pos
  have q := hy.det_pos
  rw [density, density, le_mul_inv_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity), Real.sqrt_le_left (by positivity),
    mul_pow, Real.sq_sqrt q.le, mul_comm]

theorem det_le (h : x.Q.PosDef) (l : 1 ≤ R * x.density) : x.Q.det ≤ R ^ 2 := by
  have := le_mul_of_one_le_left h.det_pos.le (one_le_pow₀ (n := 2) l)
  rwa [mul_pow, mul_assoc, density_sq h, mul_one] at this

theorem lower_of_density (h : x.Q.PosDef) (r : 1 ≤ R) (u : ∀ t, quad x.Q t ≤ R * (t ⬝ᵥ t)) (l : x.density ≤ R) (t) :
    t ⬝ᵥ t ≤ R ^ (n + 2) * quad x.Q t := calc
  _ = x.density ^ 2 * (x.Q.det * (t ⬝ᵥ t)) := by rw [← mul_assoc, density_sq h, one_mul]
  _ ≤ R ^ 2 * (R ^ n * quad x.Q t) :=
    mul_le_mul (pow_le_pow_left₀ (density_pos h).le l 2) (lower_of_upper h r u t) (mul_nonneg h.det_pos.le (dot_nonneg t)) (sq_nonneg R)
  _ = _ := by ring

theorem density_sharp (q : x.q = 0) (q' : x.q' = 0) : x.density = |x.g.det|⁻¹ := by
  simp [density, Q, form, q, q', Real.sqrt_mul_self_eq_abs]

theorem ShapeLE.density_le (h : x.ShapeLE R) : x.density ≤ R ^ n := by
  have : 1 ≤ R ^ n * x.Q.det := by simpa using det_le_of_le (c := R) h.posDef PosSemidef.one (by simpa using h.lower)
  have o := one_le_pow₀ (n := n) h.one_le
  have : x.density ^ 2 ≤ R ^ n := le_of_mul_le_mul_right (by rwa [density_sq h.posDef]) h.posDef.det_pos
  nlinarith

theorem ShapeLE.le_density (h : x.ShapeLE R) : 1 ≤ R ^ n * x.density := by
  have : x.Q.det ≤ R ^ n := by simpa using det_le_of_le (c := R) PosDef.one h.posSemidef (by simpa using h.upper)
  have o := one_le_pow₀ (n := n) h.one_le
  rw [density, le_mul_inv_iff₀ (Real.sqrt_pos.2 h.posDef.det_pos), one_mul, Real.sqrt_le_left (by linarith)]
  nlinarith

variable (n) in
theorem exists_shapeLE : ∃ C : ℕ, ∀ (x : Coord n) (R : ℝ), x.Proper → 2 ≤ R →
    Spaced x.Q R ∧ Spans x.Q R ∨ Spaced x.Q R ∧ 1 ≤ R * x.density ∨ Spans x.Q R ∧ x.density ≤ R → ∃ γ, (x.act γ).ShapeLE (R ^ C) := by
  obtain ⟨C, -, h⟩ := exists_round n
  obtain ⟨a, ha⟩ := exists_le_pow C
  refine ⟨(a + 1) * (n + 2), fun x R p r k => (h _ p.posDef).imp fun γ h => ?_⟩
  have q := p.act γ
  have b : C * R ≤ R ^ (a + 1) := by rw [pow_succ]; gcongr; exact ha R r
  have l : R ≤ R ^ (a + 1) := le_self_pow₀ (by linarith) (by simp)
  rw [pow_mul]
  generalize R ^ (a + 1) = T at b l
  have o : 1 ≤ T := by linarith
  have e : T ≤ T ^ (n + 2) := le_self_pow₀ o (by simp)
  rw [← Q_act] at h
  have lo (s) (t) := ((h R (by linarith)).1 s t).trans (mul_le_mul_of_nonneg_right b (q.nonneg t))
  have up (s) (t) := ((h R (by linarith)).2 s t).trans (mul_le_mul_of_nonneg_right b (dot_nonneg t))
  rcases k with ⟨s, u⟩ | ⟨s, u⟩ | ⟨s, u⟩
  · exact ShapeLE.mono ⟨q.1, o, lo s, up u⟩ e
  · refine ⟨q.1, o.trans e, fun t => (lo s t).trans (mul_le_mul_of_nonneg_right e (q.nonneg t)), fun t =>
      (upper_of_lower q.posDef o (lo s) t).trans (mul_le_mul_of_nonneg_right ?_ (dot_nonneg t))⟩
    rw [pow_add, det_act]; gcongr; exact (det_le p.posDef u).trans (by gcongr)
  · exact ⟨q.1, o.trans e, lower_of_density q.posDef o (up s) (by simpa using u.trans l),
      fun t => (up s t).trans (mul_le_mul_of_nonneg_right e (dot_nonneg t))⟩

end Tube.Coord

namespace AtomicBall

def Spaced (B : AtomicBall n N) (R : ℝ) : Prop := ∀ j (f : FramedBall n N j), f.ball = B → Tube.Spaced f.Q R

def Spans (B : AtomicBall n N) (R : ℝ) : Prop := ∃ f : FramedBall n N n, f.ball = B ∧ Tube.Spans f.Q R

def BlurLE (B : AtomicBall n N) (R : ℝ) : Prop := ∀ ξ, quad B.q' ξ ≤ R * (ξ ⬝ᵥ ξ)

theorem spaced_ball {f : FramedBall n N j} : f.ball.Spaced R ↔ Tube.Spaced f.Q R := by
  refine ⟨fun h => h j f rfl, fun h j' f' e t z => ?_⟩
  obtain rfl : j' = j := by simpa using congr(rank $e)
  obtain ⟨γ, e, -⟩ := FramedBall.exists_turn e.symm
  rw [e, BallForms.Q_turn, quad_conj, ofInt_mulVec]
  exact h _ (mt (det_ne_zero_iff.1 (isUnits_det_units γ).ne_zero t) z)

theorem spans_ball {f : FramedBall n N n} : f.ball.Spans R ↔ Tube.Spans f.Q R := by
  refine ⟨fun ⟨f', e, h⟩ => ?_, fun h => ⟨f, rfl, h⟩⟩
  obtain ⟨γ, e, -⟩ := FramedBall.exists_turn e.symm
  rwa [e, BallForms.Q_turn, spans_turn] at h

theorem Spaced.mono (h : B.Spaced R) (l : R ≤ R') : B.Spaced R' := fun j f e => (h j f e).mono f.Q_posDef.posSemidef l
theorem Spans.mono (h : B.Spans R) (l : R ≤ R') : B.Spans R' := h.imp fun _ h => ⟨h.1, h.2.mono l⟩
theorem BlurLE.mono (h : B.BlurLE R) (l : R ≤ R') : B.BlurLE R' := fun ξ => (h ξ).trans (mul_le_mul_of_nonneg_right l (dot_nonneg ξ))
theorem Spans.rank_eq (h : B.Spans R) : B.rank = n := by obtain ⟨f, rfl, -⟩ := h; simp
theorem ShapeLE.spaced (h : B.ShapeLE R) : B.Spaced R := by obtain ⟨f, rfl, h⟩ := h; exact spaced_ball.2 (spaced_of_lower h.lower)
theorem ShapeLE.spans (h : B.ShapeLE R) : B.Spans R := h.imp fun _ h => ⟨h.1, spans_of_upper h.2.upper⟩
theorem HeightLE.blurLE (h : B.HeightLE R) : B.BlurLE R := by obtain ⟨f, rfl, h⟩ := h; simpa [BlurLE] using h.blur

theorem ShapeLE.heightLE (h : B.ShapeLE R) (b : B.BlurLE R) : B.HeightLE R := by
  obtain ⟨f, rfl, h⟩ := h; exact ⟨f, rfl, h, by simpa [BlurLE] using b⟩

theorem IsSharp.blurLE (h : B.IsSharp) (r : 0 ≤ R) : B.BlurLE R := fun ξ => by
  obtain ⟨j, f, rfl⟩ := B.exists_frame
  simpa [((isSharp_ball f).1 h).2] using mul_nonneg r (dot_nonneg ξ)

theorem le_density_ball (f : FramedBall n N n) : f.coords.density ≤ f.ball.density :=
  density_ball f ▸ le_mul_of_one_le_left (Coord.density_pos f.proper.posDef).le (Nat.one_le_cast.2 Nat.card_pos)

theorem density_ball_le (f : FramedBall n N n) (h : N.size ≤ R) : f.ball.density ≤ R ^ n * f.coords.density :=
  density_ball f ▸ mul_le_mul_of_nonneg_right
    (le_trans (by exact_mod_cast f.datum.card_tors_le) (pow_le_pow_left₀ N.size.cast_nonneg h n)) (Coord.density_pos f.proper.posDef).le

theorem ShapeLE.le_density (h : B.ShapeLE R) : 1 ≤ R ^ n * B.density := by
  obtain ⟨f, rfl, h⟩ := h
  exact h.le_density.trans (mul_le_mul_of_nonneg_left (le_density_ball f) (pow_pos h.pos n).le)

theorem ShapeLE.density_le (h : B.ShapeLE R) (l : N.size ≤ R') : B.density ≤ R' ^ n * R ^ n := by
  obtain ⟨f, rfl, h⟩ := h
  exact (density_ball_le f l).trans (mul_le_mul_of_nonneg_left h.density_le (pow_nonneg (N.size.cast_nonneg.trans l) n))

variable (n) in
theorem exists_shapeLE : ∃ C : ℕ, ∀ (N : Window) (B : AtomicBall n N) (R : ℝ), 2 ≤ R →
    B.Spaced R ∧ B.Spans R ∨ B.Spaced R ∧ N.size ≤ R ∧ 1 ≤ R * B.density ∨ B.Spans R ∧ B.density ≤ R → B.ShapeLE (R ^ C) := by
  obtain ⟨C, h⟩ := Coord.exists_shapeLE n
  refine ⟨(n + 1) * C, fun N B R r k => ?_⟩
  obtain ⟨j, f, rfl⟩ := B.exists_frame
  obtain rfl : j = n := (rank_ball f).symm.trans <|
    k.elim (·.2.rank_eq) (·.elim (fun k => rank_of_density (pos_of_mul_pos_right (zero_lt_one.trans_le k.2.2) (by linarith))) (·.1.rank_eq))
  have l : R ≤ R ^ (j + 1) := le_self_pow₀ (by linarith) (by simp)
  rw [← f.ball_coords, Datum.shapeLE_ball _ f.proper, pow_mul]
  refine h _ _ f.proper (r.trans l) (k.imp (fun k => ⟨spaced_ball.1 (k.1.mono l), spans_ball.1 (k.2.mono l)⟩)
    (.imp (fun k => ⟨spaced_ball.1 (k.1.mono l), k.2.2.trans ?_⟩) fun k => ⟨spans_ball.1 (k.1.mono l), (le_density_ball f).trans (k.2.trans l)⟩))
  rw [pow_succ', mul_assoc]; gcongr; exact density_ball_le f k.2.1

def Embeds (B : AtomicBall n N) (B' : AtomicBall n N') (κ : ℝ) : Prop :=
  ∃ (j j' : ℕ) (f : FramedBall n N j) (f' : FramedBall n N' j'), f.ball = B ∧ f'.ball = B' ∧ Tube.Embeds f.Q f'.Q κ

theorem Embeds.spaced {B' : AtomicBall n N'} (h : B.Embeds B' κ) (r : 0 ≤ R) (s : B'.Spaced R) : B.Spaced (κ * R) := by
  obtain ⟨j, j', f, f', rfl, rfl, h⟩ := h
  exact spaced_ball.2 (h.spaced r (spaced_ball.1 s))

theorem Embeds.exists_full {B' : AtomicBall n N'} (h : B.Embeds B' κ) (r : B.rank = n) :
    ∃ (f : FramedBall n N n) (f' : FramedBall n N' n), f.ball = B ∧ f'.ball = B' ∧ Tube.Embeds f.Q f'.Q κ := by
  obtain ⟨j, j', f, f', rfl, rfl, h⟩ := h
  obtain rfl : j = n := by simpa using r
  obtain rfl := le_antisymm f'.rank_le h.rank_le
  exact ⟨f, f', rfl, rfl, h⟩

theorem Embeds.spans {B' : AtomicBall n N'} (h : B.Embeds B' κ) (k : 0 ≤ κ) (s : B.Spans R) : B'.Spans (κ * R) := by
  obtain ⟨f, f', rfl, rfl, e⟩ := h.exists_full s.rank_eq
  exact spans_ball.2 (e.spans k (spans_ball.1 s))

theorem IsSharp.embeds {B' : AtomicBall n N'} (s : B.IsSharp) (s' : B'.IsSharp) {a : ℝ} (z : a ≠ 0)
    (h : ∀ x ∈ B.points, ∃ y ∈ B'.points, y.1 = a • x.1) : B.Embeds B' ((a * N'.den / N.den) ^ 2) := by
  obtain ⟨j, f, rfl⟩ := B.exists_frame
  obtain ⟨j', f', rfl⟩ := B'.exists_frame
  simp only [isSharp_ball, points_ball] at s s' h
  have d := NeZero.ne (N.den : ℝ)
  have d' := NeZero.ne (N'.den : ℝ)
  have k (i) : ∃ u : Fin j' → ℤ, ∀ k, ∑ l, f'.g k l * u l = a * N'.den / N.den * f.g k i := by
    obtain ⟨_, ⟨u, rfl⟩, e⟩ := h _ ⟨(Pi.single i 1, 0), rfl⟩
    refine ⟨u.1, fun k => ?_⟩
    have : (∑ l, f'.g k l * u.1 l) / N'.den = a * f.g k i / N.den := by
      simpa [BallForms.pos_apply, mulVec, dotProduct, ← mul_div_assoc, ← Finset.sum_div, Pi.single_apply] using congr($e k)
    rw [(div_eq_iff d').1 this]; ring
  choose u hu using k
  have e (t) : quad f'.Q (ofInt (of u)ᵀ *ᵥ t) = (a * N'.den / N.den) ^ 2 * quad f.Q t := by
    rw [BallForms.Q, BallForms.Q, s.1, s.2, s'.1, s'.2, ← quad_smul_vec, quad_form_sharp, quad_form_sharp, mulVec_mulVec,
      show f'.g * ofInt (of u)ᵀ = (a * N'.den / N.den) • f.g from Matrix.ext fun k i => hu i k, smul_mulVec, mulVec_smul]
  refine ⟨j, j', f, f', rfl, rfl, _, fun t o => by_contra fun w => ?_, fun t => (e t).le⟩
  have := e (pt t)
  rw [ofInt_mulVec, o, pt_zero, quad_zero_vec] at this
  exact (mul_pos (by positivity) (Tube.quad_pos f.Q_posDef (mt pt_eq_zero.1 w))).ne this

structure Precedes (B B' : AtomicBall n N) : Prop where
  embeds : B.Embeds B' 1
  tors : B.tors ≤ B'.tors
  blur (ξ) : quad B.q' ξ ≤ quad B'.q' ξ

theorem precedes_move (B : AtomicBall n N) {a : ℝ} (h : 0 ≤ a) : B.Precedes (B.move a) := by
  obtain ⟨j, f, rfl⟩ := B.exists_frame
  have o : 1 ≤ Real.exp (2 * a) := Real.one_le_exp (by linarith)
  rw [move_ball]
  refine ⟨⟨j, j, f, _, rfl, rfl, 1, by simp, fun t => ?_⟩, by simp [FramedBall.move], fun ξ => ?_⟩
  · simpa [BallForms.Q, FramedBall.move, BallForms.flow, Real.exp_neg] using form_flow_le f.g f.q_nonneg f.q'_nonneg o t
  · simpa [FramedBall.move, BallForms.flow, quad_smul] using le_mul_of_one_le_left (Tube.quad_nonneg f.q'_nonneg ξ) o

namespace Precedes

theorem spaced (h : B.Precedes B') (r : 0 ≤ R) (s : B'.Spaced R) : B.Spaced R := one_mul R ▸ h.embeds.spaced r s

theorem spans (h : B.Precedes B') (s : B.Spans R) : B'.Spans R := one_mul R ▸ h.embeds.spans zero_le_one s

theorem blurLE (h : B.Precedes B') (s : B'.BlurLE R) : B.BlurLE R := fun ξ => (h.blur ξ).trans (s ξ)

theorem rank_eq (h : B.Precedes B') (r : B.rank = n) : B'.rank = n := by obtain ⟨f, f', -, rfl, -⟩ := h.embeds.exists_full r; simp

theorem density_le (h : B.Precedes B') : B.density ≤ B'.density := by
  rcases ne_or_eq B.rank n with r | r
  · exact (density_of_rank r).trans_le B'.density_nonneg
  obtain ⟨f, f', rfl, rfl, e⟩ := h.embeds.exists_full r
  rw [density_ball, density_ball]
  refine mul_le_mul (Nat.cast_le.2 (AddSubgroup.card_le_of_le (by simpa using h.tors))) ?_ (Coord.density_pos f.proper.posDef).le (by positivity)
  simpa using (Coord.det_le_iff f'.proper.posDef f.proper.posDef zero_le_one).1 (by simpa using (e.reverse f.Q_posDef f'.Q_posDef).1)

theorem reverse (h : B.Precedes B') (r : B.rank = n) (k : 0 ≤ κ) (l : B'.density ≤ κ * B.density) : B'.Embeds B (κ ^ 2) := by
  obtain ⟨f, f', rfl, rfl, e⟩ := h.embeds.exists_full r
  refine ⟨n, n, f', f, rfl, rfl, (e.reverse f.Q_posDef f'.Q_posDef).2 _ ((Coord.det_le_iff f.proper.posDef f'.proper.posDef k).2 ?_)⟩
  rw [density_ball, density_ball] at l
  have : (Nat.card f.tors : ℝ) ≤ Nat.card f'.tors := Nat.cast_le.2 (AddSubgroup.card_le_of_le (by simpa using h.tors))
  refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 (Nat.card_pos (α := f.tors)))
  linarith [mul_le_mul_of_nonneg_right this (Coord.density_pos f'.proper.posDef).le]

end Precedes

theorem IsSharp.mem_tors (s : B.IsSharp) {a} : a ∈ B.tors ↔ (0, a) ∈ B.points := by
  obtain ⟨j, f, rfl⟩ := B.exists_frame
  simp only [isSharp_ball, points_ball, tors_ball] at s ⊢
  refine ⟨fun h => ⟨(0, ⟨a, h⟩), by ext <;> simp [BallForms.pos_apply, mulVec, dotProduct]⟩, fun ⟨u, e⟩ => ?_⟩
  have g : f.g *ᵥ f.coord u = 0 := by simpa [BallForms.pos_apply] using congr($e.1)
  have z : f.coord u = 0 := by_contra fun z => by simpa [s.1, quad_gram, g] using Tube.quad_pos f.posDef z
  have o (i) : u.1 i = 0 := by simpa [NeZero.ne] using congr($z i)
  have : u.2.1 = a := by simpa [o, ← Pi.zero_def] using congr($e.2)
  exact this ▸ u.2.2

theorem IsSharp.precedes (s : B.IsSharp) (s' : B'.IsSharp) (h : B.points ≤ B'.points) : B.Precedes B' := by
  refine ⟨by simpa [NeZero.ne] using s.embeds s' one_ne_zero fun x m => ⟨x, h m, by simp⟩,
    fun a m => s'.mem_tors.2 (h (s.mem_tors.1 m)), fun ξ => (s.blurLE le_rfl ξ).trans ?_⟩
  obtain ⟨j, f, rfl⟩ := B'.exists_frame
  simpa using Tube.quad_nonneg f.q'_nonneg ξ

theorem IsSharp.eq_of_density (s : B.IsSharp) (s' : B'.IsSharp) (h : B.points ≤ B'.points) (l : B'.density < 2 * B.density) : B' = B := by
  have p := s.precedes s' h
  have r : B.rank = n := rank_of_density (by linarith [B'.density_nonneg])
  obtain ⟨d', y, hy, rfl⟩ := exists_datum (p.rank_eq r)
  obtain ⟨d, x, hx, rfl⟩ := exists_datum r
  have T : d.tors ≤ d'.tors := by simpa using p.tors
  simp only [Datum.isSharp_ball, Datum.points_ball, Datum.density_ball, hx, hy] at s s' h l
  have k (i) : ∃ u, (u, d.cell.col i) ∈ d'.atoms ∧ y.g *ᵥ pt u = x.g.col i := by
    have e : (fun k => ((Pi.single i 1 : Fin n → ℤ) k : ZMod N.size)) = Pi.single i 1 := by ext; simp [Pi.single_apply]
    obtain ⟨⟨u, a⟩, m, e⟩ := h ⟨(Pi.single i 1, d.cell.col i), by simp [Datum.mem_atoms, e], rfl⟩
    obtain rfl : a = d.cell.col i := congr($e.2)
    exact ⟨u, m, by simpa [NeZero.ne] using congr($e.1)⟩
  choose u m hu using k
  have g : x.g = y.g * ofInt (of u)ᵀ := Matrix.ext fun k i => congr($(hu i) k).symm
  obtain ⟨a, ha⟩ := AddSubgroup.card_dvd_of_le T
  have w := Coord.density_pos hx.posDef
  have e : x.density = y.density / (of u)ᵀ.det.natAbs := by
    rw [Coord.density_sharp s.1 s.2, Coord.density_sharp s'.1 s'.2, g, det_mul, det_ofInt, abs_mul, mul_inv, Nat.cast_natAbs, Int.cast_abs]; rfl
  have z : (of u)ᵀ.det.natAbs ≠ 0 := fun z => by rw [e, z] at w; simp at w
  have a0 : a ≠ 0 := right_ne_zero_of_mul (ha ▸ Nat.card_pos.ne')
  have one : a * (of u)ᵀ.det.natAbs = 1 := by
    rw [ha, e, ← mul_div_assoc, ← mul_div_assoc, lt_div_iff₀ (by positivity), Nat.cast_mul] at l
    have : (a : ℝ) * (of u)ᵀ.det.natAbs < 2 :=
      lt_of_mul_lt_mul_right (by linarith) (mul_nonneg (Nat.card d.tors).cast_nonneg (Coord.density_pos hy.posDef).le)
    norm_cast at this
    have := mul_ne_zero a0 z; omega
  rw [mul_eq_one] at one
  refine (Datum.ball_eq_iff hy hx).2 ⟨((isUnit_iff_isUnit_det _).2 (Int.isUnit_iff_natAbs_eq.2 one.2)).unit,
    Coord.ext g (by simp [s, s']) (by simp [s, s']), Datum.atoms_eq_iff.2 ⟨?_, fun i => d'.mem_atoms.1 (m i)⟩⟩
  exact AddSubgroup.eq_of_le_of_card_ge T (by rw [Datum.turn, ha, one.1, mul_one])

end AtomicBall

namespace Tube

open AtomicBall

theorem isSharp_of_z (s : c.z = 0) (N t) : (c.ball N t).IsSharp := c.ball_of_sharp N s t ▸ isSharp_sharp _

theorem mem_times_of_pos (h : 0 < c.z) (M : ℕ) [NeZero M] (t) : t ∈ c.times M := by simp [c.times_of_z_pos M h]

theorem move_ball_eq (c : Chain n) (N t a) : (c.ball N t).move a = c.ball N (t + c.z * a) := by
  rcases c.z_nonneg.eq_or_lt' with s | s
  · simp [s, (isSharp_of_z s N t).move_eq]
  obtain ⟨j, b, h⟩ := c.exists_isBlurred s
  have e (t) : c.ball N t = (b.frame N).ball.move (t / c.z) := by rw [h.ball_eq, move_ball]; rfl
  rw [e, e, move_move]; congr 1; field_simp

theorem move_mem_times {M : ℕ} [NeZero M] (a) : t + c.z * a ∈ c.times M ↔ t ∈ c.times M := by
  rcases c.z_nonneg.eq_or_lt' with s | s <;> simp [s, mem_times_of_pos]

theorem ball_eq_move (s : 0 < c.z) (N t t') : c.ball N t' = (c.ball N t).move ((t' - t) / c.z) := by
  rw [move_ball_eq, mul_div_cancel₀ _ s.ne', add_sub_cancel]

theorem points_mono (s : c.z = 0) (h : t' ∈ c.times N.mod) (l : t ≤ t') : (c.ball N t).points ≤ (c.ball N t').points := by
  rw [c.points_ball N s h, c.points_ball N s (c.isLowerSet_times _ l h)]; exact c.atoms_mono N l

theorem precedes (h : t' ∈ c.times N.mod) (l : t ≤ t') : (c.ball N t).Precedes (c.ball N t') := by
  rcases c.z_nonneg.eq_or_lt' with s | s
  · exact (isSharp_of_z s N t).precedes (isSharp_of_z s N t') (points_mono s h l)
  · rw [ball_eq_move s N t t']; exact precedes_move _ (div_nonneg (sub_nonneg.2 l) s.le)

theorem blurLE_of_density (h : c ∈ Omega N R) (l : (c.ball N t).density ≤ R) : (c.ball N t).BlurLE (4 * R ^ (n + 4)) := by
  obtain ⟨t₀, m, h⟩ := h
  have r := h.one_le
  rcases c.z_nonneg.eq_or_lt' with s | s
  · exact (isSharp_of_z s N t).blurLE (by positivity)
  rcases le_total t t₀ with a | a
  · exact ((precedes m a).blurLE h.blurLE).mono (by linarith [le_self_pow₀ (n := n + 4) r (by simp)])
  obtain ⟨f, e, h⟩ := h
  rw [ball_eq_move s N t₀ t, ← e, ← f.ball_coords, Datum.move_ball _ f.proper] at l ⊢
  have o := Real.one_le_exp (mul_nonneg zero_le_two (div_nonneg (sub_nonneg.2 a) s.le))
  generalize Real.exp _ = σ at l o ⊢
  have p := f.proper.flow (zero_lt_one.trans_le o)
  have d := (le_density_ball _).trans l
  rw [Datum.frame_forms, p.coords_forms] at d
  intro ξ
  rw [Datum.q'_ball _ p, Coord.q'_flow, quad_smul]
  exact (h.blur_flow (by linarith) (one_le_pow₀ r) (Coord.lower_of_density p.posDef r (fun t => (h.flow_le o t).trans (h.upper t)) d) ξ).trans_eq (by ring)

variable (n) in
theorem exists_shapeLE_of_density : ∃ C : ℕ, ∀ (N : Window) (R : ℝ), 2 ≤ R → N.size ≤ R → ∀ c ∈ OmegaStar (n := n) N R, ∀ t ∈ c.times N.mod,
    1 ≤ R * (c.ball N t).density → (c.ball N t).density ≤ R → (c.ball N t).ShapeLE (R ^ C) :=
  (exists_shapeLE n).imp fun _ h N R r l _ ⟨t₀, m, k⟩ t ht a b => h N _ R r <| .inr <| (le_total t t₀).imp
    (fun e => ⟨(precedes m e).spaced (by linarith) k.spaced, l, a⟩) fun e => ⟨(precedes ht e).spans k.spans, b⟩

variable (n) in
theorem exists_heightLE_of_density : ∃ C : ℕ, ∀ (N : Window) (R : ℝ), 2 ≤ R → N.size ≤ R → ∀ c ∈ Omega (n := n) N R, ∀ t ∈ c.times N.mod,
    1 ≤ R * (c.ball N t).density → (c.ball N t).density ≤ R → (c.ball N t).HeightLE (R ^ C) := by
  obtain ⟨C, h⟩ := exists_shapeLE_of_density n
  refine ⟨C + (2 + (n + 4)), fun N R r l c m t ht a b => ((h N R r l c (Omega_subset m) t ht a b).mono (pow_le_pow_two r (by omega))).heightLE
    ((blurLE_of_density m b).mono (le_trans ?_ (pow_le_pow_two r (Nat.le_add_left _ _))))⟩
  rw [pow_add R 2]; gcongr; nlinarith

theorem ball_embeds_timeChange (N N' : Window) (h : t ∈ c.times N.mod) : (c.ball N t).Embeds (c.ball N' (c.modulusChangeTime N.mod N'.mod t)) (N'.den ^ 2) := by
  rcases c.z_nonneg.eq_or_lt' with s | s
  · suffices k : _ by simpa [NeZero.ne] using (isSharp_of_z s N t).embeds (isSharp_of_z s N' (c.modulusChangeTime N.mod N'.mod t)) (NeZero.ne (N.den : ℝ)) k
    rw [c.points_ball N s h, c.points_ball N' s (c.timeChange_mem_times _ _ h), Chain.atoms, Chain.atoms, c.group_timeChange _ _ h]
    rintro x ⟨y, a, m⟩
    obtain ⟨b, hb⟩ := (N'.exists_inCell (y := N.den • y)).2 <| 𝔸.mem_lattice.2 fun i => by
      have := 𝔸.mem_lattice.1 (N.exists_inCell.1 ⟨_, a⟩) i
      rw [𝔸.mem_multiples_iff (by simp [NeZero.ne]), inv_inv, Nat.cast_smul_eq_nsmul] at this ⊢
      exact nsmul_mem this _
    exact ⟨(N.den • x.1, b), ⟨_, hb, nsmul_mem m N.den⟩, (Nat.cast_smul_eq_nsmul ..).symm⟩
  obtain ⟨j, b, k⟩ := c.exists_isBlurred s
  rw [c.timeChange_eq_of_z_pos _ _ s, k.ball_eq, k.ball_eq]
  refine ⟨j, j, _, _, rfl, rfl, 1, by simp, fun u => ?_⟩
  rw [ofInt_one, one_mulVec]
  exact le_mul_of_one_le_left (quad_nonneg (BallForms.Q_posDef _).posSemidef u) (one_le_pow₀ (Nat.one_le_cast.2 (NeZero.pos N'.den)))

theorem den_le_size (N : Window) : (N.den : ℝ) ≤ N.size := Nat.cast_le.2 (Nat.le_of_dvd (NeZero.pos _) ⟨_, N.den_mul_mod.symm⟩)

theorem mod_le_size (N : Window) : (N.mod : ℝ) ≤ N.size := Nat.cast_le.2 (Nat.le_of_dvd (NeZero.pos _) (Dvd.intro_left _ N.den_mul_mod))

variable (n) in
theorem exists_heightLE_timeChange : ∃ C : ℕ, ∀ (N N' : Window) (R : ℝ), 2 ≤ R → N.size ≤ R → N'.size ≤ R → ∀ c : Chain n, ∀ t ∈ c.times N.mod,
    (c.ball N t).HeightLE R → (c.ball N' (c.modulusChangeTime N.mod N'.mod t)).HeightLE (R ^ C) := by
  obtain ⟨C, h⟩ := exists_shapeLE n
  refine ⟨3 * C + 1, fun N N' R r l l' c t m k => ?_⟩
  have b {N : Window} (l : N.size ≤ R) : (N.den : ℝ) ^ 2 * R ≤ R ^ 3 := by rw [pow_succ R 2]; gcongr; exact (den_le_size N).trans l
  have e := ball_embeds_timeChange N' N (c.timeChange_mem_times N.mod N'.mod m)
  rw [c.timeChange_timeChange _ _ _ m, c.timeChange_self _ m] at e
  refine ((h N' _ (R ^ 3) (r.trans (le_self_pow₀ k.one_le (by simp))) (.inl ⟨(e.spaced (by linarith) k.shapeLE.spaced).mono (b l),
    ((ball_embeds_timeChange N N' m).spans (sq_nonneg _) k.shapeLE.spans).mono (b l')⟩)).mono (pow_mul R 3 C ▸ pow_le_pow_two r (by omega))).heightLE ?_
  rcases c.z_nonneg.eq_or_lt' with s | s
  · exact (isSharp_of_z s _ _).blurLE (by positivity)
  obtain ⟨j, b, w⟩ := c.exists_isBlurred s
  have := k.blurLE.mono (le_self_pow₀ (n := 3 * C + 1) k.one_le (by simp))
  simpa only [BlurLE, c.timeChange_eq_of_z_pos _ _ s, w.ball_eq, q'_ball, BlurredBall.frame] using this

variable (n) in
theorem exists_omega_subset : ∃ C : ℕ, ∀ (N N' : Window) (R : ℝ), 2 ≤ R → N.size ≤ R → N'.size ≤ R → Omega (n := n) N R ⊆ Omega N' (R ^ C) :=
  (exists_heightLE_timeChange n).imp fun _ h N N' R r l l' c ⟨t, m, k⟩ => ⟨_, c.timeChange_mem_times _ _ m, h N N' R r l l' c t m k⟩

end Tube

end Grand
