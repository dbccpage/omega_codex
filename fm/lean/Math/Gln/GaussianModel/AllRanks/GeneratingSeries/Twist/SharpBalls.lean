import Gln.GaussianModel.AllRanks.GeneratingSeries.Twist.BallImage
import Gln.GaussianModel.AllRanks.Chart.Sheets
import Gln.GaussianModel.AllRanks.LabelsAndSlopes.ChartLattices

noncomputable section

namespace Grand.Series.Twist
open Filter Topology 𝔸 Set Chain Tube Limit AtomicBall
open Matrix hiding vec

variable {n m M M' : ℕ} {N N' : Window} {c : Chain n} {t R : ℝ} {H H' : AddSubgroup (Fin n → 𝔸)} {x : Coord n} {B B' : AtomicBall n N} {d : Datum n N}

theorem quad_sharp (g : Matrix (Fin n) (Fin n) ℝ) (t) : quad (Coord.mk g 0 0).Q t = (g *ᵥ t) ⬝ᵥ (g *ᵥ t) := quad_form_sharp g t

theorem exists_dot_le (A : Matrix (Fin n) (Fin n) ℝ) : ∀ᶠ K in atTop, ∀ t, (A *ᵥ t) ⬝ᵥ (A *ᵥ t) ≤ K * (t ⬝ᵥ t) := by
  filter_upwards [eventually_ge_atTop (∑ i, A i ⬝ᵥ A i)] with K l t
  refine le_trans ?_ (mul_le_mul_of_nonneg_right l (Finset.sum_nonneg fun _ _ => mul_self_nonneg _))
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => by simpa only [sq, mulVec, dotProduct] using Finset.sum_mul_sq_le_sq_mul_sq .univ (A i) t

theorem exists_loss (a b : GL (Fin n) ℝ) : ∃ A, ∀ g R, (Coord.mk g 0 0).ShapeLE R → (Coord.mk (a.1 * g * b.1) 0 0).ShapeLE (A * R) := by
  obtain ⟨K, o, ha, hb, ha', hb'⟩ := ((eventually_ge_atTop 1).and <| (exists_dot_le a.1).and <| (exists_dot_le b.1).and <| (exists_dot_le a⁻¹.1).and (exists_dot_le b⁻¹.1)).exists
  have inv (a : GL (Fin n) ℝ) (t) : a⁻¹.1 *ᵥ a.1 *ᵥ t = t := by rw [mulVec_mulVec, a.inv_mul, one_mulVec]
  refine ⟨K * K, fun g R h => ?_⟩
  have := h.pos
  refine ⟨⟨.zero, .zero⟩, one_le_mul_of_one_le_of_one_le (by nlinarith) h.one_le, fun t => ?_, fun t => ?_⟩ <;> rw [quad_sharp, ← mulVec_mulVec, ← mulVec_mulVec]
  · have u := hb' (b.1 *ᵥ t)
    have v := ha' (a.1 *ᵥ g *ᵥ b.1 *ᵥ t)
    rw [inv] at u v
    grw [u, h.lower (b.1 *ᵥ t), quad_sharp, v]; exact le_of_eq (by ring)
  · grw [ha, ← quad_sharp, h.upper, hb]; exact le_of_eq (by ring)

theorem heightLE_sharp (g : GL (Fin n) ℝ) : ∃ R, (Coord.mk g.1 0 0).HeightLE R := by
  obtain ⟨A, h⟩ := exists_loss g 1
  replace h := h 1 1 ⟨⟨.zero, .zero⟩, le_rfl, by simp [quad_sharp], by simp [quad_sharp]⟩
  simp only [Units.val_one, mul_one] at h
  exact ⟨A, h, fun ξ => by simpa [Tube.quad] using mul_nonneg h.pos.le (show 0 ≤ ξ ⬝ᵥ ξ from Finset.sum_nonneg fun _ _ => mul_self_nonneg _)⟩

theorem proper_gl (g : GL (Fin n) ℝ) : (Coord.mk g.1 0 0).Proper := (heightLE_sharp g).choose_spec.1.proper

theorem exists_gl (p : x.Proper) (s : (d.ball x).IsSharp) : ∃ g : GL (Fin n) ℝ, x = .mk g.1 0 0 := by
  obtain ⟨q, q'⟩ := (d.isSharp_ball p).1 s
  exact ⟨.mkOfDetNeZero x.g (by simpa [Coord.density_sharp q q'] using Coord.density_pos p.posDef), Coord.ext rfl q q'⟩

theorem exists_sharp (s : B.IsSharp) (r : B.rank = n) : ∃ (d : Datum n N) (g : GL (Fin n) ℝ), B = d.ball (.mk g.1 0 0) := by
  obtain ⟨d, x, p, rfl⟩ := exists_datum r
  exact ⟨d, (exists_gl p s).imp fun _ => congrArg _⟩

theorem density_gl (d : Datum n N) (g : GL (Fin n) ℝ) : (d.ball (.mk g.1 0 0)).density = Nat.card d.tors * |g.1.det|⁻¹ := by
  rw [d.density_ball (proper_gl g), Coord.density_sharp rfl rfl, Coord.g_mk]

theorem mem_map_move {S : AddSubgroup (N.Point n)} {h : GL (Fin n) ℝ} {y : N.Point n} :
    y ∈ S.map (movePoint h 1) ↔ (WithLp.toLp 2 (h⁻¹.1 *ᵥ y.1), y.2) ∈ S := by
  rw [show (WithLp.toLp 2 (h⁻¹.1 *ᵥ y.1), y.2) = movePoint h⁻¹ 1⁻¹ y by simp [movePoint]]
  exact ⟨by rintro ⟨x, m, rfl⟩; rwa [movePoint_inv], fun m => ⟨_, m, by simpa using movePoint_inv h⁻¹ 1⁻¹ y⟩⟩

theorem ball_of_map {g h : GL (Fin n) ℝ} (s : B.IsSharp) (e : B.points = (d.ball (.mk g.1 0 0)).points.map (movePoint h 1)) : B = d.ball (.mk (h * g).1 0 0) := by
  refine s.eq_of_points ((d.isSharp_ball (proper_gl _)).2 ⟨rfl, rfl⟩) ?_
  rw [e, d.points_ball (proper_gl _), d.points_ball (proper_gl _), Datum.lattice, AddSubgroup.map_map]
  exact congrArg (AddSubgroup.map · _) (AddMonoidHom.ext fun a => by simp [movePoint, mulVec_smul])

structure Inside (M M' : ℕ) (g : GL (Fin n) 𝔸) : Prop where
  upper {y} : (finiteGL g).1 *ᵥ y ∈ lattice _ (M : ℚ)⁻¹ → y ∈ lattice _ (M' : ℚ)⁻¹
  lower {y} : y ∈ lattice _ M' → (finiteGL g).1 *ᵥ y ∈ lattice _ M

theorem eventually_inside (M : ℕ) [NeZero M] (g : GL (Fin n) 𝔸) : ∀ᶠ M' in divisible, Inside M M' g := by
  filter_upwards [eventually_subset_lattice ((isCompact_lattice (q := (M : ℚ)⁻¹)).image (f := ((finiteGL g)⁻¹.1 *ᵥ ·)) (by fun_prop)),
    eventually_lattice_subset (((isOpen_lattice (NeZero.ne (M : ℚ))).preimage (f := ((finiteGL g).1 *ᵥ ·)) (by fun_prop)).mem_nhds (by simp))] with M' a b
  exact ⟨fun m => a _ ⟨_, m, by simp only [mulVec_mulVec, Units.inv_mul, one_mulVec]⟩, b _⟩

variable [NeZero M] [NeZero M']

theorem Inside.mem_image {g : GL (Fin n) 𝔸} (i : Inside M M' g) (e : ∀ w, g.1 *ᵥ w ∈ H ↔ w ∈ H') (v : Fin n → ℝ) (a) :
    (WithLp.toLp 2 ((realGL g).1 *ᵥ v), a) ∈ (Window.sym M).image H ↔
      ∃ b, (WithLp.toLp 2 v, b) ∈ (Window.sym M').image H' ∧ (Window.sym M).InCell ((finiteGL g).1 *ᵥ (Window.sym M').lift b) a := by
  constructor
  · rintro ⟨y, h, m⟩
    obtain ⟨y, rfl⟩ := mulVec_surjective_iff_isUnit.2 (finiteGL g).isUnit y
    obtain ⟨b, k⟩ := (Window.sym M').exists_inCell.2 (i.upper h.mem)
    exact ⟨b, ⟨y, k, (e _).1 (by rwa [gl_vec])⟩, h.of_sub (mulVec_sub (finiteGL g).1 .. ▸ i.lower (sub_mem_comm_iff.1 k))⟩
  · rintro ⟨b, ⟨y, k, m⟩, h⟩
    exact ⟨(finiteGL g).1 *ᵥ y, h.of_sub (mulVec_sub (finiteGL g).1 .. ▸ i.lower k), by simpa only [gl_vec] using (e _).2 m⟩

theorem image_of_clean {V : Chart n (.sym M')} (cl : V.datum.Clean) (e : (Window.sym M').image H' = V.datum.lattice (V.g c)) (dv : m * M ∣ M')
    (a : ∀ w ∈ H, (m : ℚ) • w ∈ H') (b : ∀ w ∈ H', (m : ℚ) • w ∈ H) : (Window.sym M).image H = (Window.sym M).image H' := by
  have z : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (left_ne_zero_of_mul (ne_zero_of_dvd_ne_zero (NeZero.ne M') dv))
  have pure {w} (h : (m : ℚ) • w ∈ H') (l : finite w ∈ lattice _ (M' : ℚ)⁻¹) : ∃ u ∈ H', real u = real w ∧ (m : ℚ) • (finite u - finite w) ∈ lattice _ M' := by
    obtain ⟨r, k⟩ := (Window.sym M').exists_inCell.2 l
    have mul {y r} (k : (Window.sym M').InCell (n := n) y r) : (Window.sym M').InCell ((m : ℚ) • y) (m • r) := by
      simpa only [natCast_zsmul, Nat.cast_smul_eq_nsmul] using k.zsmul m
    obtain ⟨y, mem, eq⟩ := Label.pure_lattice (c := c) (x := ((m : ℚ) • real w, m • r)) cl ((dvd_of_mul_right_dvd dv).pow two_ne_zero) (e.le ⟨_, mul k, h⟩) ⟨r, rfl⟩
    obtain ⟨u, k', h'⟩ := e.ge mem
    refine ⟨_, h', smul_right_injective _ z ((Nat.cast_smul_eq_nsmul ..).trans congr($eq.1)), ?_⟩
    rw [smul_sub]
    exact (mul k').sub_mem ((show m • y.2 = m • r from congr($eq.2)) ▸ mul k)
  ext ⟨v, r⟩
  constructor <;> rintro ⟨y, k, h⟩
  · obtain ⟨u, h', rfl : _ = v, l⟩ := pure (a _ h) (lattice_inv_le (dvd_of_mul_left_dvd dv) (NeZero.ne _) k.mem)
    exact ⟨finite u, k.of_sub (by simpa [z] using (smul_mem_lattice_iff z).1 (lattice_le_of_dvd dv l)), h'⟩
  · obtain ⟨u, h, q, l⟩ := @pure ((m : ℚ)⁻¹ • vec v y) (by rwa [smul_inv_smul₀ z]) (lattice_inv_le dv (NeZero.ne _) (by
      simpa only [Nat.cast_mul, mul_inv, map_smul, finite_vec] using smul_mem_lattice (m : ℚ)⁻¹ k.mem))
    rw [map_smul, smul_sub, smul_inv_smul₀ z] at l
    rw [map_smul, eq_inv_smul_iff₀ z, real_vec] at q
    subst q
    exact ⟨_, k.of_sub (lattice_le_of_dvd (dvd_of_mul_left_dvd dv) l), b u ‹_›⟩

theorem exists_embeds (N N' : Window) {g : GL (Fin n) 𝔸} (r : realGL g = 1) (z : m ≠ 0) : ∃ κ ≥ 0, ∀ {c c' : Chain n} {t t'}, c.z = 0 → c'.z = 0 →
    t ∈ c.times N.mod → t' ∈ c'.times N'.mod → (∀ w ∈ c.group N.mod t, g.1 *ᵥ (m : ℚ) • w ∈ c'.group N'.mod t') → (c.ball N t).Embeds (c'.ball N' t') κ := by
  obtain ⟨D, ne, l⟩ := (divisible_ne_zero.and (eventually_subset_lattice
    ((isCompact_lattice (q := m * (N.den : ℚ)⁻¹)).image (f := ((finiteGL g).1 *ᵥ ·)) (by fun_prop)))).exists
  refine ⟨_, sq_nonneg _, fun {c c' t t'} s s' a a' h => (isSharp_of_z s N t).embeds (isSharp_of_z s' N' t') (a := D * m) (by positivity) ?_⟩
  rw [c.points_ball N s a, c'.points_ball N' s' a']
  rintro x ⟨y, k, mem⟩
  obtain ⟨b, hb⟩ := (N'.exists_inCell (y := (D : ℚ) • (finiteGL g).1 *ᵥ (m : ℚ) • y)).2 <| one_le_lattice (NeZero.ne _) <| by
    simpa [ne] using smul_mem_lattice D (l _ ⟨_, smul_mem_lattice m k.mem, rfl⟩)
  refine ⟨((D : ℚ) • (m : ℚ) • x.1, b), ⟨_, hb, ?_⟩, by simp only [mul_smul, Nat.cast_smul_eq_nsmul]⟩
  have := nsmul_mem (h _ mem) D
  rwa [← vec_smul, gl_vec, r, Units.val_one, one_mulVec, ← Nat.cast_smul_eq_nsmul ℚ] at this

variable (n) in
theorem eventually_heightLE {κ κ' : ℝ} (o : 0 ≤ κ) : ∀ᶠ C : ℕ in atTop, ∀ {B : AtomicBall n N} {B' : AtomicBall n N'} {R}, B'.IsSharp → B.Embeds B' κ → B'.Embeds B κ' →
    B.HeightLE R → B'.HeightLE (big R ^ C) := by
  obtain ⟨A, h⟩ := exists_shapeLE n
  obtain ⟨C, l⟩ := Bounded.exists_le (R := fun R : ℝ => R) (b := fun R => big (max (κ * R) (κ' * R)) ^ A) (by bounded)
  filter_upwards [eventually_ge_atTop C] with C' le B B' R s a b k
  exact ((h N' B' _ (two_le_big _) (.inl ⟨(b.spaced (by linarith [k.one_le]) k.shapeLE.spaced).mono ((le_max_right ..).trans (le_big _)),
    (a.spans o k.shapeLE.spans).mono ((le_max_left ..).trans (le_big _))⟩)).mono ((l R).trans (big_pow_le R le))).heightLE (s.blurLE (pow_pos (big_pos R) _).le)

theorem eventually_sub_mem {p : ℕ} (z : p ≠ 0) (y₀ : Fin n → 𝔸f) (q : ℚ) {r : ℚ} (ne : r ≠ 0) : ∀ᶠ e : Matrix (Fin n) (Fin n) 𝔸f in 𝓝 1,
    ∀ y, IsLocal p (y - y₀) → y ∈ lattice _ q ∨ e *ᵥ y ∈ lattice _ q → e *ᵥ y - y ∈ lattice _ r := by
  obtain ⟨D, d, l₀, l⟩ := (divisible_ne_zero.and ((eventually_mem_lattice y₀).and (eventually_subset_lattice (isCompact_lattice (ι := Fin n) (q := q))))).exists
  have near {a b : ℚ} (u : a ≠ 0) (v : b ≠ 0) : ∀ᶠ e : Matrix (Fin n) (Fin n) 𝔸f in 𝓝 1, ∀ y ∈ lattice _ a, e *ᵥ y - y ∈ lattice _ b := by
    filter_upwards [eventually_all.2 fun i => eventually_all.2 fun j => ((isOpen_multiples (div_ne_zero v u)).preimage
      (f := fun e : Matrix (Fin n) (Fin n) 𝔸f => (e - 1) i j) (by fun_prop)).eventually_mem (x := 1) (by simp)] with e h y m
    simpa only [div_mul_cancel₀ _ u, sub_mulVec, one_mulVec] using mulVec_mem_lattice (A := e - 1) h m
  have d' : (D : ℚ)⁻¹ ≠ 0 := by positivity
  filter_upwards [near d' ne, near (a := (p : ℚ)⁻¹ * (D : ℚ)⁻¹) (by positivity) d'] with e a b y loc h
  refine a y (h.elim (l _) fun h => ?_)
  obtain ⟨k, m⟩ := isLocal_iff.1 loc 1 one_ne_zero
  replace m := add_mem (one_le_lattice d m) (nsmul_mem l₀ (p ^ k))
  rw [← smul_add, sub_add_cancel] at m
  induction k with
  | zero => simpa using m
  | succ k ih =>
    rw [pow_succ', mul_smul, ← Nat.cast_smul_eq_nsmul ℚ p, smul_mem_lattice_iff (by positivity)] at m
    exact ih (by simpa only [mulVec_smul, sub_sub_cancel] using sub_mem (nsmul_mem (l _ h) (p ^ k)) (b _ m))

theorem eventually_cells (s : c.z = 0) (m : t ∈ c.times N.mod) (v a) : ∀ᶠ e : Matrix (Fin n) (Fin n) 𝔸f in 𝓝 1,
    ∀ y, vec v y ∈ c.group N.mod t → (N.InCell (e *ᵥ y) a ↔ N.InCell y a) := by
  by_cases h : ∃ y, vec v y ∈ c.group N.mod t; swap
  · exact .of_forall fun _ y k => (h ⟨y, k⟩).elim
  obtain ⟨y₀, h⟩ := h
  filter_upwards [eventually_sub_mem c.leg_prime.ne_zero y₀ (N.den : ℚ)⁻¹ (NeZero.ne (N.mod : ℚ))] with e l y k
  replace l := l y (c.isLocal_of_mem_group _ s m (sub_mem k h) (by simp))
  exact ⟨fun i => i.of_sub (sub_mem_comm_iff.1 (l (.inr i.mem))), fun i => i.of_sub (l (.inl i.mem))⟩

def Above (d : Datum n N) (y : Fin n → 𝔸f) (a : N.Cell n) : Prop := ∃ r, N.InCell y r ∧ a - d.cell *ᵥ r ∈ d.tors

theorem eventually_above (d : Datum n N) (y a) : ∀ᶠ y' in 𝓝 y, Above d y' a ↔ Above d y a := by
  filter_upwards [((isOpen_lattice (NeZero.ne (N.mod : ℚ))).preimage (continuous_sub_right y)).eventually_mem (x := y) (by simp)] with y' m
  exact exists_congr fun r => and_congr_left' ⟨(·.of_sub (sub_mem_comm_iff.1 m)), (·.of_sub m)⟩

theorem mem_lattice_above {g : Matrix (Fin n) (Fin n) ℝ} {v a} :
    (WithLp.toLp 2 v, a) ∈ d.lattice g ↔ ∃ τ : Fin n → ℚ, v = g *ᵥ (fun i => τ i) ∧ Above d (ratToFinite τ) a := by
  have e (t : Fin n → ℤ) : (N.den : ℝ)⁻¹ • g *ᵥ pt t = g *ᵥ fun i => ((N.den : ℚ)⁻¹ * t i : ℚ) := by rw [← mulVec_smul]; push_cast; rfl
  constructor
  · rintro ⟨⟨t, _⟩, m, ⟨⟩⟩
    exact ⟨_, e t, _, N.inCell_int t, d.mem_atoms.1 m⟩
  · rintro ⟨τ, rfl, r, k, m⟩
    choose t h using ratToFinite_mem_lattice.1 k.mem
    obtain rfl := funext h
    exact ⟨(t, a), d.mem_atoms.2 (k.unique (N.inCell_int t) ▸ m), by rw [Datum.point_apply, e]⟩

end Grand.Series.Twist
