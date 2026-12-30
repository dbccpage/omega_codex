import Gln.GaussianModel.AllRanks.Chart.Heights
import Gln.GaussianModel.AllRanks.Chart.CoordinateBoxes

noncomputable section

namespace Grand

open MeasureTheory Matrix Tube Set

structure Chart (n : ℕ) (N : Window) where
  box : Box n
  datum : Datum n N
  three_le : 3 ≤ N.size

namespace Chart

variable {n : ℕ} {N : Window} (U : Chart n N) {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {c : Chain n} {t t' : ℝ} {x y : Coord n} {B : AtomicBall n N} {k : ℤ}

abbrev height : ℝ := U.box.height

structure Meets (c : Chain n) (t : ℝ) (x : Coord n) : Prop where
  time : t ∈ c.times N.mod
  mem : x ∈ U.box
  ball : c.ball N t = U.datum.ball x

def patch : Set (Chain n) := {c | ∃ t x, U.Meets c t x}

open Classical in
def g (c : Chain n) : Matrix (Fin n) (Fin n) ℝ := if h : c ∈ U.patch then h.choose_spec.choose.g else U.box.center.g

open Classical in
def coords (B : AtomicBall n N) : Coord n := if h : ∃ x ∈ U.box, B = U.datum.ball x then h.choose else U.box.center

def ω : AtomicBall n N → ℝ := U.datum.sum U.box.ω

def E (F : Coord n → V) (c : Chain n) : V := ∫ t in c.times N.mod, U.ω (c.ball N t) • F (U.coords (c.ball N t))

abbrev time (c : Chain n) : ℝ := U.E (fun _ => 1) c

def density : ℝ := (U.datum.ball U.box.center).density

structure Adapted (k : ℤ) : Prop where
  lower : (11 / 10) ^ k ≤ 3 / 2 * U.density
  upper : U.density ≤ 3 / 2 * (11 / 10) ^ k

theorem density_pos : 0 < U.density := AtomicBall.density_pos (by simp)

def index : ℤ := (exists_mem_Ico_zpow U.density_pos (by norm_num : (1 : ℝ) < 11 / 10)).choose

theorem index_spec : (11 / 10) ^ U.index ≤ U.density ∧ U.density < (11 / 10) ^ U.index * (11 / 10) :=
  zpow_add_one₀ (by norm_num : (11 / 10 : ℝ) ≠ 0) U.index ▸ (exists_mem_Ico_zpow U.density_pos (by norm_num : (1 : ℝ) < 11 / 10)).choose_spec

theorem adapted (a : U.index ≤ k + 3) (b : k ≤ U.index + 4) : U.Adapted k := by
  have o : (1 : ℝ) ≤ 11 / 10 := by norm_num
  have u := zpow_le_zpow_right₀ o a
  have v := zpow_le_zpow_right₀ o b
  rw [zpow_add₀ (by norm_num)] at u v
  norm_num at u v
  constructor <;> linarith [U.index_spec.1, U.index_spec.2, U.density_pos]

theorem coords_mem (B) : U.coords B ∈ U.box := by unfold coords; split_ifs with h; exacts [h.choose_spec.1, U.box.center_mem]

theorem ω_nonneg (B) : 0 ≤ U.ω B := U.datum.sum_nonneg (fun x _ => U.box.nonneg x) B

variable {U}

theorem _root_.Grand.Tube.Box.proper {b : Box n} (h : x ∈ b) : x.Proper := (Box.heightLE h).proper

theorem density_near (h : x ∈ U.box) : (U.datum.ball x).density ≤ 101 / 100 * U.density ∧ U.density ≤ 101 / 100 * (U.datum.ball x).density := by
  have m := U.box.center_mem
  simp only [density, Datum.density_ball, Box.proper h, Box.proper m, mul_left_comm (101 / 100 : ℝ)]
  constructor <;> gcongr
  exacts [Box.density_le h m, Box.density_le m h]

theorem stepAt_eq_zero (h : x ∈ U.box) (l : k + 1 ≤ U.index) : stepAt k (U.datum.ball x).density = 0 := Tube.stepAt_eq_zero <| by
  have u := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 11 / 10) l
  rw [zpow_add_one₀ (by norm_num)] at u
  linarith [U.index_spec.1, (density_near h).2, U.density_pos]

theorem stepAt_eq_one (h : x ∈ U.box) (l : U.index + 2 ≤ k) : stepAt k (U.datum.ball x).density = 1 := Tube.stepAt_eq_one <| by
  have u := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 11 / 10) l
  rw [zpow_add₀ (by norm_num)] at u
  norm_num at u
  linarith [U.index_spec.2, (density_near h).1, U.density_pos]

namespace Meets

theorem patch (h : U.Meets c t x) : c ∈ U.patch := ⟨t, x, h⟩

theorem proper (h : U.Meets c t x) : x.Proper := Box.proper h.mem

theorem heightLE (h : U.Meets c t x) : (c.ball N t).HeightLE (2 * U.height) :=
  h.ball ▸ (Datum.heightLE_ball _ h.proper).2 ⟨1, by simpa using Box.heightLE h.mem⟩

theorem sharp (h : U.Meets c t x) (s : c.z = 0) : x.q = 0 ∧ x.q' = 0 := (U.datum.isSharp_ball h.proper).1 (h.ball ▸ isSharp_of_z s N t)

theorem clean (h : U.Meets c t x) (s : 0 < c.z) : U.datum.Clean := by
  obtain ⟨j, b, k⟩ := c.exists_isBlurred s
  have e := (k.ball_eq N t).symm.trans h.ball
  obtain rfl : j = n := by simpa using congr(AtomicBall.rank $e)
  obtain ⟨γ, -, e⟩ := FramedBall.ball_eq_iff_coords.1 e
  obtain ⟨u, hu⟩ := b.primitive
  rw [show U.datum = _ from Datum.eq_of_atoms rfl e]
  exact ⟨rfl, ((IsUnit.of_mul_eq_one_right u hu).map N.residue.mapMatrix).mul (γ.isUnit.map (Int.castRingHom _).mapMatrix)⟩

theorem ball_flow (h : U.Meets c t x) (a) : c.ball N (t + c.z * a) = U.datum.ball (x.flow (Real.exp (2 * a))) := by
  rw [← move_ball_eq, h.ball, Datum.move_ball _ h.proper]

theorem ball_eq (h : U.Meets c t x) (s : c.z = 0) (m : t' ∈ c.times N.mod) (a : U.density ≤ 19 / 10 * (c.ball N t').density)
    (b : (c.ball N t').density ≤ 19 / 10 * U.density) : c.ball N t' = c.ball N t := by
  obtain ⟨u, v⟩ := h.ball ▸ density_near h.mem
  have p := U.density_pos
  rcases le_total t t' with l | l
  · exact (isSharp_of_z s N t).eq_of_density (isSharp_of_z s N t') (points_mono s m l) (by linarith)
  · exact ((isSharp_of_z s N t').eq_of_density (isSharp_of_z s N t) (points_mono s h.time l) (by linarith)).symm

theorem eq_flow (h : U.Meets c t x) (h' : U.Meets c t' y) : y = x.flow (Real.exp (2 * ((t' - t) / c.z))) := by
  rcases c.z_nonneg.eq_or_lt' with s | s
  · obtain ⟨u, v⟩ := h'.ball ▸ density_near h'.mem
    have p := U.density_pos
    obtain ⟨γ, rfl, -⟩ := (Datum.ball_eq_iff h.proper h'.proper).1
      (((h.ball_eq s h'.time (by linarith) (by linarith)).trans h.ball).symm.trans h'.ball)
    simp [Box.rigid_sharp h.mem (h.sharp s).1 h'.mem, s]
  have e := h.ball_flow ((t' - t) / c.z)
  rw [mul_div_cancel₀ _ s.ne', add_sub_cancel, h'.ball] at e
  obtain ⟨γ, rfl, k⟩ := (Datum.ball_eq_iff (h.proper.flow (Real.exp_pos _)) h'.proper).1 e.symm
  rw [Box.rigid_blurred h.mem (Real.exp_pos _) h'.mem U.three_le
    ((h.clean s).2.mul_eq_left.1 (congrArg Datum.cell (Datum.eq_of_atoms (h.clean s).1 k.symm))), Coord.act_one]

theorem unique (h : U.Meets c t x) (h' : U.Meets c t y) : y = x := by simpa using h.eq_flow h'

theorem g_eq (h : U.Meets c t x) : U.g c = x.g := by
  rw [g, dite_eq_left h.patch, h.eq_flow h.patch.choose_spec.choose_spec, Coord.g_flow]

theorem coords_eq (h : U.Meets c t x) : U.coords (c.ball N t) = x := by
  have k : ∃ x ∈ U.box, c.ball N t = U.datum.ball x := ⟨x, h.mem, h.ball⟩
  rw [coords, dite_eq_left k]; exact h.unique ⟨h.time, k.choose_spec.1, k.choose_spec.2⟩

theorem eq_mk (h : U.Meets c t x) (s : c.z = 0) : x = .mk (U.g c) 0 0 := Coord.ext h.g_eq.symm (h.sharp s).1 (h.sharp s).2

theorem sum_eq (h : U.Meets c t x) {F : Coord n → ℝ} (hF : ∀ y : Coord n, y.Valid → F y ≠ 0 → y ∈ U.box) : U.datum.sum F (c.ball N t) = F x := by
  classical
  rw [h.ball, Datum.ball, Datum.sum_ball, Datum.frame_forms, h.proper.coords_forms, finsum_eq_single _ 1]
  · simp
  refine fun γ z => ite_eq_right_iff.2 fun e => by_contra fun w => z ?_
  have m := hF _ (h.mem.1.act γ) w
  rcases c.z_nonneg.eq_or_lt' with s | s
  · exact Box.rigid_sharp h.mem (h.sharp s).1 m
  · exact Box.rigid_blurred h.mem one_pos (by simpa) U.three_le ((h.clean s).2.mul_eq_left.1 (congrArg Datum.cell (Datum.eq_of_atoms (h.clean s).1 e)))

theorem ω_eq (h : U.Meets c t x) : U.ω (c.ball N t) = U.box.ω x := h.sum_eq fun _ => U.box.mem_of_ne

end Meets

theorem exists_meets (m : t ∈ c.times N.mod) (h : U.ω (c.ball N t) ≠ 0) : ∃ x, U.Meets c t x :=
  (Datum.exists_of_sum_ne h).imp fun _ ⟨p, e, z⟩ => ⟨m, U.box.mem_of_ne p.1 z, e⟩

theorem clean_of_pos (h : c ∈ U.patch) (s : 0 < c.z) : U.datum.Clean := h.choose_spec.choose_spec.clean s

variable (U)

theorem patch_subset : U.patch ⊆ Omega N (2 * U.height) := fun _ ⟨t, _, h⟩ => ⟨t, h.time, h.heightLE⟩

theorem exists_g (c) : ∃ x ∈ U.box, U.g c = x.g := by
  by_cases h : c ∈ U.patch
  · obtain ⟨t, x, h⟩ := h; exact ⟨x, h.mem, h.g_eq⟩
  · exact ⟨_, U.box.center_mem, dite_eq_right h⟩

variable {F F' : Coord n → V}

theorem E_congr (h : ∀ t x, U.Meets c t x → U.box.ω x ≠ 0 → F x = F' x) : U.E F c = U.E F' c := by
  refine setIntegral_congr_fun (c.isOpen_times _).measurableSet fun t m => ?_
  rcases eq_or_ne (U.ω (c.ball N t)) 0 with z | z
  · simp [z]
  obtain ⟨x, k⟩ := exists_meets m z
  simp only [k.coords_eq, h t x k (k.ω_eq ▸ z)]

@[simp] theorem E_zero (c) : U.E (fun _ => (0 : V)) c = 0 := by simp [E]

theorem E_of_notMem (h : c ∉ U.patch) (F : Coord n → V) : U.E F c = 0 := (U.E_congr fun _ _ k => (h k.patch).elim).trans (U.E_zero c)

theorem mem_patch (h : U.E F c ≠ 0) : c ∈ U.patch := by_contra fun z => h (U.E_of_notMem z F)

theorem E_smul {𝕜 : Type} [RCLike 𝕜] [NormedSpace 𝕜 V] (a : 𝕜) (F : Coord n → V) (c) : U.E (fun x => a • F x) c = a • U.E F c := by
  simp only [E, smul_comm _ a, integral_smul]

theorem E_label {𝕜 : Type} [RCLike 𝕜] [NormedSpace 𝕜 V] (w : Matrix (Fin n) (Fin n) ℝ → 𝕜) (F : Coord n → V) (c) :
    U.E (fun x => w x.g • F x) c = w (U.g c) • U.E F c := (U.E_congr fun _ _ k _ => by rw [k.g_eq]).trans (U.E_smul _ F c)

theorem E_ofReal (F : Coord n → ℝ) (c) : U.E (fun x => (F x : ℂ)) c = (U.E F c : ℝ) := by
  rw [E, E, ← integral_complex_ofReal]; simp

theorem E_nonneg {F : Coord n → ℝ} (h : ∀ x ∈ U.box, 0 ≤ F x) (c) : 0 ≤ U.E F c :=
  integral_nonneg fun _ => mul_nonneg (U.ω_nonneg _) (h _ (U.coords_mem _))

theorem time_nonneg (c) : 0 ≤ U.time c := U.E_nonneg (fun _ _ => zero_le_one) c

theorem E_const [CompleteSpace V] (v : V) (c) : U.E (fun _ => v) c = U.time c • v := by simp [E, integral_smul_const]

theorem E_comp_g [CompleteSpace V] (w : Matrix (Fin n) (Fin n) ℝ → V) (c) : U.E (fun x => w x.g) c = U.time c • w (U.g c) :=
  (U.E_congr fun _ _ k _ => by rw [k.g_eq]).trans (U.E_const _ c)

theorem E_sharp [CompleteSpace V] (s : c.z = 0) (F : Coord n → V) : U.E F c = U.time c • F (.mk (U.g c) 0 0) :=
  (U.E_congr fun _ _ k _ => congrArg F (k.eq_mk s)).trans (U.E_const _ c)

theorem _root_.Grand.Tube.total_eq {W : AtomicBall n N → ℝ} (h : W 0 = 0) (c : Chain n) : c.total N W = ∫ t in c.times N.mod, W (c.ball N t) := by
  simp [Chain.total, h, integral_indicator (c.isOpen_times _).measurableSet]

theorem E_eq_total (F : Coord n → ℝ) (c) : U.E F c = c.total N (U.datum.sum fun x => U.box.ω x * F x) := by
  rw [total_eq (Datum.sum_of_rank _ _ (by simpa using c.dim_ne_zero.symm))]
  refine setIntegral_congr_fun (c.isOpen_times _).measurableSet fun t m => (Datum.sum_mul ..).symm.trans (Datum.sum_congr fun x p e => ?_)
  rcases eq_or_ne (U.box.ω x) 0 with z | z
  · simp [z]
  · rw [Meets.coords_eq ⟨m, U.box.mem_of_ne p.1 z, e⟩]

theorem E_ball (W : AtomicBall n N → ℝ) (c) : U.E (fun x => W (U.datum.ball x)) c = c.total N fun B => U.ω B * W B := by
  rw [E_eq_total]; congr 1; ext B; exact Datum.sum_mul_ball ..

variable {U}

open Classical in
theorem Meets.integrand (h : U.Meets c t x) (s : 0 < c.z) (F : Coord n → V) (a : ℝ) :
    U.ω (c.ball N (t + c.z * a)) • F (U.coords (c.ball N (t + c.z * a))) = U.box.ω (x.flow (Real.exp (2 * a))) • F (x.flow (Real.exp (2 * a))) := by
  have m := mem_times_of_pos s N.mod (t + c.z * a)
  by_cases k : x.flow (Real.exp (2 * a)) ∈ U.box
  · have k : U.Meets c _ _ := ⟨m, k, h.ball_flow a⟩
    rw [k.ω_eq, k.coords_eq]
  have z : ¬∃ y, U.Meets c (t + c.z * a) y := fun ⟨y, e⟩ => k (by simpa [h.eq_flow e, s.ne'] using e.mem)
  rw [not_not.1 (mt (U.box.mem_of_ne (h.mem.1.flow (Real.exp_pos _).le)) k), not_not.1 (mt (exists_meets m) z), zero_smul, zero_smul]

theorem Meets.E_eq (h : U.Meets c t x) (s : 0 < c.z) (F : Coord n → V) :
    U.E F c = c.z • ∫ a, U.box.ω (x.flow (Real.exp (2 * a))) • F (x.flow (Real.exp (2 * a))) := by
  simp only [← h.integrand s]
  rw [Measure.integral_comp_mul_left (fun u => U.ω (c.ball N (t + u)) • F (U.coords (c.ball N (t + u)))), abs_of_pos (inv_pos.2 s),
    smul_inv_smul₀ s.ne', integral_add_left_eq_self fun u => U.ω (c.ball N u) • F (U.coords (c.ball N u)), E, c.times_of_z_pos _ s, setIntegral_univ]

theorem _root_.Grand.Tube.forms_ne_zero {d : Datum n N} (s : 0 < c.z) (p : x.Proper) (h : c.ball N t = d.ball x) : x.q ≠ 0 ∧ x.q' ≠ 0 := by
  obtain ⟨j, b, k⟩ := c.exists_isBlurred s
  have e := h.symm.trans (k.ball_eq N t)
  obtain rfl : n = j := by simpa using congr(AtomicBall.rank $e)
  obtain ⟨γ, e, -⟩ := FramedBall.ball_eq_iff_coords.1 e
  rw [Datum.frame_forms, p.coords_forms] at e
  replace e := (b.coords_flow _).symm.trans e
  refine ⟨fun z => ?_, fun z => k.q'_ne_zero (by simpa [z] using congrArg Coord.q' e)⟩
  have : b.q = 0 := by simpa [z] using congrArg Coord.q e
  simpa [BallForms.quad, this] using k.quad_pos (t := 1) fun z => one_ne_zero (congrFun z ⟨0, Nat.pos_of_ne_zero c.dim_ne_zero⟩)

theorem _root_.Grand.Tube.Coord.exists_flow_le (q : x.q ≠ 0) (q' : x.q' ≠ 0) (R : ℝ) : ∃ a b, ∀ u, ‖x.flow (Real.exp (2 * u))‖ ≤ R → u ∈ Icc a b := by
  have k {A : Matrix (Fin n) (Fin n) ℝ} (z : A ≠ 0) : ∃ b, ∀ u, (∀ i j, |Real.exp u * A i j| ≤ R) → u ≤ b := by
    obtain ⟨i, j, z⟩ : ∃ i j, A i j ≠ 0 := by simpa [← Matrix.ext_iff] using z
    refine ⟨R / |A i j|, fun u h => ?_⟩
    have := h i j
    rw [abs_mul, Real.abs_exp, ← le_div_iff₀ (by positivity)] at this; linarith [Real.add_one_le_exp u]
  obtain ⟨a, ha⟩ := k q
  obtain ⟨b, hb⟩ := k q'
  refine ⟨-a / 2, b / 2, fun u l => ⟨?_, ?_⟩⟩
  · linarith [ha (-(2 * u)) fun i j => by rw [Real.exp_neg]; exact (Coord.abs_q_le _ i j).trans l]
  · linarith [hb (2 * u) fun i j => (Coord.abs_q'_le _ i j).trans l]

theorem Meets.integrable (h : U.Meets c t x) (s : 0 < c.z) (k : ContinuousOn F {x | x ∈ U.box}) :
    Integrable fun a => U.box.ω (x.flow (Real.exp (2 * a))) • F (x.flow (Real.exp (2 * a))) := by
  have v (a) := h.mem.1.flow (Real.exp_pos (2 * a)).le
  have f : Continuous fun a => x.flow (Real.exp (2 * a)) := by
    have e (a) : x.flow (Real.exp (2 * a)) = .mk x.g 0 0 + Real.exp (-(2 * a)) • Coord.mk 0 x.q 0 + Real.exp (2 * a) • Coord.mk 0 0 x.q' := by
      ext1 <;> simp [Real.exp_neg]
    simp only [e]; fun_prop
  obtain ⟨a, b, l⟩ := Coord.exists_flow_le (forms_ne_zero s h.proper h.ball).1 (forms_ne_zero s h.proper h.ball).2 (3 * U.height)
  have C : IsCompact {a | x.flow (Real.exp (2 * a)) ∈ U.box} := (isCompact_Icc (a := a) (b := b)).of_isClosed_subset
    (by simpa [Box.mem_iff, v] using isClosed_le (f.sub continuous_const).norm continuous_const) fun u m => l u (U.box.norm_le m.2)
  refine (((U.box.smooth.continuous.comp f).continuousOn.smul (k.comp f.continuousOn fun _ m => m)).integrableOn_compact C).integrable_of_forall_notMem_eq_zero
    fun a m => ?_
  simp [not_not.1 (mt (U.box.mem_of_ne (v a)) m)]

end Chart

end Grand
