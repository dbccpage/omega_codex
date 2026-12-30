import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Patch.HighDifferenceUnit
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Patch.GoodScale
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Patch.ConvexSupremum
import Gln.GaussianModel.AllRanks.EntryTimes.StoppingTime

noncomputable section

namespace FormsAsCovers.Infinity.Patch

open Real MeasureTheory Grand Grand.Entry Grand.Limit Grand.𝔸 Filter Set Topology
open Grand.BallForms (gauss)
open Matrix hiding vec
open scoped SchwartzMap

variable {n k : ℕ} (S : Stencil k) {c : Chain n} {w r τ R : ℝ} {u : Fin n → 𝔸} {D : ℕ}

structure Clear (B : Blurred c) (w τ : ℝ) (u : Fin n → 𝔸) : Prop where
  pos : 0 < w
  spread : spread c τ ≤ w
  apart : B.Apart τ 1 w 1
  far (i t) : B.Far τ 1 w 1 (S.m i • u) t

namespace Stencil

theorem hasTotal (hk : k ≠ 0) {B : Blurred c} (h : Clear S B w τ u) :
    HasTotal (fun r => ∑ i, S.c i * c.mass 1 r (gap (round _ w) 1 (S.m i • u))) 1
      (S.time c w u - ∑ i, S.c i * c.late (gap (round _ w) 1 (S.m i • u))) := by
  have b := isBump_round (E := Euc (Fin n)) h.pos
  have z (i) : bump (round _ w) 1 (S.m i • u) 0 = 0 := by_contra fun ne => by
    have := (b.lives 1 _).near ne
    obtain l | l := h.far i 0 (by rw [map_zero]; exact (b.lives 1 _).mem ne)
    · linarith [B.size_zero τ]
    · rw [map_zero] at l; nlinarith [h.pos]
  exact (HasTotal.sum Finset.univ fun i => (hasTotal_gap c 1 b (z i)).mul (S.c i)).congr (fun _ => rfl)
    (by simp [S.sum_eq hk]) (by simp only [time, mul_sub, Finset.sum_sub_distrib])

theorem exists_early (hk : k ≠ 0) (n : ℕ) : ∃ C ≥ 0, ∀ {c : Chain n} {B : Blurred c} {w τ u}, Clear S B w τ u →
    ∀ r ≤ τ, |∑ i, S.c i * c.mass 1 r (gap (round _ w) 1 (S.m i • u)) - 1| ≤ C * exp ((r - τ) / c.z) := by
  obtain ⟨C, hC, H⟩ := exists_tail n
  obtain ⟨K, hK, one⟩ := exists_one_sub_le n
  refine ⟨∑ i, |S.c i| * (2 * C + K), by positivity, fun {c B w τ u} h r l => ?_⟩
  have b := isBump_round (E := Euc (Fin n)) h.pos
  have hw := h.pos
  rw [← S.sum_eq hk, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← mul_sub_one, abs_mul, mul_assoc]
  gcongr
  have h₁ := H B ∅ h.pos (b.lives 1 _) h.spread h.apart le_rfl (fun t _ => h.far i t) l
  have h₂ := H B {0} h.pos (b.lives 1 0) h.spread h.apart le_rfl (fun t m => h.apart t (by simpa using m)) l
  rw [Finset.sum_singleton, B.share_zero, smear_bump, abs_le] at h₂
  rw [Finset.sum_empty, abs_le] at h₁
  have h₃ : 1 - ∫ v, round _ w v ∂gauss (blur c r) ≤ K * exp ((r - τ) / c.z) := by
    grw [one (blur_nonneg c r) hw, ← Entry.spread, spread_eq c r τ, h.spread, mul_div_cancel_right₀ _ hw.ne']
  have h₄ := b.mean_le_one (·) (blur c r)
  rw [gap_eq, map_sub, abs_le]
  constructor <;> linarith

theorem mirror_nonneg (hk : k ≠ 0) (hw : 0 < w) (u ξ : Fin n → 𝔸) :
    0 ≤ Test.mirror (∑ i, S.c i • gap (round _ w) 1 (S.m i • u)) ξ := by
  have h := isBump_round (E := Euc (Fin n)) hw
  have p : 0 ≤ Test.mirror (bump (round _ w) 1 0) ξ := by
    rw [mirror_cell h.even]
    exact mul_nonneg (by positivity) (by split_ifs; exacts [h.definite _, le_rfl])
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective (psi (ξ ⬝ᵥ u))
  have e (m : ℤ) : Test.mirror (gap (round _ w) 1 (m • u)) ξ =
      (1 - cos (m * θ)) * Test.mirror (bump (round _ w) 1 0) ξ := by
    have e := Chain.mirror_translate_add (bump (round _ w) 1 0) (m • u) ξ
    rw [← bump_add, ← bump_add, add_zero, add_zero, Chain.mirror_of_neg (bump_neg h.even)] at e
    have : (psi (ξ ⬝ᵥ m • u) : ℂ).re = cos (m * θ) := by
      rw [dotProduct_smul, AddChar.map_zsmul_eq_zpow, ← hθ, ← Circle.exp_zsmul, Circle.coe_exp,
        Complex.exp_ofReal_mul_I_re, zsmul_eq_mul]
    rw [this] at e
    rw [gap_eq, map_sub, Test.sub_apply]
    linarith
  refine (mul_nonneg (S.nonneg θ) p).trans_eq ?_
  rw [← S.sum_eq hk, ← Finset.sum_sub_distrib, Finset.sum_mul]
  simp only [map_sum, map_smul, Test.sum_apply, Test.smul_apply, e, smul_eq_mul]
  congr! 1; ring

theorem exists_le_time (hk : k ≠ 0) (n : ℕ) : ∃ C, ∀ {c : Chain n} {B : Blurred c} {w τ u},
    Clear S B w τ u → τ - C * c.z ≤ S.time c w u := by
  obtain ⟨C, hC, H⟩ := S.exists_early hk n
  refine ⟨2 * C, fun {c B w τ u} h => ?_⟩
  have p := S.mirror_nonneg hk h.pos u
  have l := c.tailPart_nonneg (φ := ∑ i, S.c i • gap (round _ w) 1 (S.m i • u))
    (by rw [← Test.mirror_apply_zero]
        simp only [map_sum, map_smul, Test.sum_apply, Test.smul_apply, Test.mirror_apply_zero, integral_gap]
        simp) fun ξ _ => p ξ
  simp only [map_sum, map_smul, smul_eq_mul] at l
  have := (hasTotal_step τ).le (τ := τ) (K := C) (S.hasTotal hk h) B.z_pos (fun r l => ?_) fun r l => ?_
  · linarith
  · rw [indicator_of_mem (mem_Iic.2 l), Pi.one_apply]; linarith [(abs_le.1 (H h r l)).1]
  · have := c.mass_nonneg_of_mirror 1 r p
    simp only [map_sum, map_smul, smul_eq_mul] at this
    rw [indicator_of_notMem (by simpa)]; positivity

theorem exists_time_le (S : Stencil (n + n + 2 + 1)) {L : ℝ} (hL : 0 < L) : ∃ C, ∀ {c : Chain n}
    {B : Blurred c} {w τ u}, Clear S B w τ u → Enters B L τ u → S.time c w u ≤ τ + C * c.z := by
  have hk := (n + n + 2).succ_ne_zero
  obtain ⟨C, hC, H⟩ := S.exists_early hk n
  obtain ⟨A, hA, late⟩ := S.exists_mass_diff_le_exp_pow_mul_mass n hL
  obtain ⟨G, hG, grow⟩ := exists_growth n
  refine ⟨max C (A * G * 2 ^ (n + n + 2)) * 2, fun {c B w τ u} h en => ?_⟩
  have p := B.z_pos
  have core : u ∈ c.core := by
    obtain @⟨t, -⟩ | @⟨A, y, e, -⟩ := en
    · exact B.mem_core t
    obtain ⟨j, b, h⟩ := c.exists_isBlurred p
    have : LinearMap.range (Aᵀ * A).mulVecLin = LinearMap.range Aᵀ.mulVecLin :=
      Submodule.eq_of_le_of_finrank_eq (by rw [mulVecLin_mul]; exact LinearMap.range_comp_le_range ..)
        ((rank_transpose_mul_self A).trans (rank_transpose A).symm)
    obtain ⟨v, hv⟩ := this.ge (LinearMap.mem_range_self _ y.ofLp)
    rw [mulVecLin_apply, mulVecLin_apply, ← e, blur_of_blurred h, smul_mulVec, ← mulVec_smul] at hv
    have := h.blur_mem_core (exp (2 * (τ / c.z)) • v)
    rwa [hv] at this
  have T := S.hasTotal hk h
  simp only [tailPart_gap_eq_zero_of_mem_core (zsmul_mem core _), mul_zero, Finset.sum_const_zero, sub_zero] at T
  rw [mul_assoc _ 2]
  refine T.le (τ := τ) (hasTotal_step τ) p (fun r l => ?_) fun r l => ?_
  · grw [indicator_of_mem (mem_Iic.2 l), Pi.one_apply, ← le_max_left]; linarith [(abs_le.1 (H h r l)).2]
  have e : exp ((r + c.z * log 2 - τ) / c.z) = 2 * (exp ((τ - r) / c.z))⁻¹ := by
    nth_rw 2 [← exp_double p r]; rw [← exp_neg, ← exp_add]; ring_nf
  grw [indicator_of_notMem (by simpa), ← le_max_right, ← S.mass_diff hk h.pos,
    late B en l.le ((isBump_round h.pos).bump_nonneg 0),
    grow B h.pos h.spread h.apart (le_add_of_le_of_nonneg l.le (by positivity)), e, mul_pow, inv_pow, pow_succ _ (n + n + 2)]
  exact le_of_eq (by field_simp; ring)

def levelPointsAwayFromOrigin (n D : ℕ) (w R : ℝ) : Set (Fin n → 𝔸) :=
  {u | finite (D • u) ∈ lattice (Fin n) 1 ∧ ‖real u‖ ≤ R ∧
    ∀ i, finite (S.m i • u) ∈ lattice (Fin n) 1 → 2 * w ≤ ‖real (S.m i • u)‖}

end Stencil

def wt (B : Blurred c) : (Fin B.j → ℤ) →+ Euc (Fin B.j) := B.root.toAddMonoidHom.comp B.int

def addr (B : Blurred c) : (Fin B.j → ℤ) →+ Euc (Fin n) :=
  .mk' (fun m => real (B.atom (B.int m))) (by simp)

theorem size_int (B : Blurred c) (τ m) : B.size τ (B.int m) = ‖wt B m‖ / exp (τ / c.z) := by
  rw [Blurred.size, neg_div, exp_neg, inv_mul_eq_div]; rfl

theorem Free.far {B : Blurred c} {K : ℝ} (h : Free (wt B) (addr B) (K * exp (τ / c.z)) R) {t} (ne : t ≠ 0)
    (hm : finite (B.atom t) ∈ lattice (Fin n) 1) : K ≤ B.size τ t ∨ R ≤ ‖real (B.atom t)‖ := by
  obtain ⟨m, rfl⟩ : ∃ m, t = B.int m := (B.mem_lattice.1 hm).imp fun m e => by ext; simp [e, Blurred.int]
  rw [size_int, le_div_iff₀ (exp_pos _)]
  exact h m (ne_zero_of_map ne)

theorem Free.apart {B : Blurred c} (h : Free (wt B) (addr B) (exp (τ / c.z)) (2 * w)) (M : ℕ) :
    B.Apart τ M w 1 := fun t ne m => by
  obtain ⟨a, e⟩ := B.mem_lattice.1 (by simpa using m)
  simpa using Free.far (K := 1) (by rwa [one_mul]) ne (B.mem_lattice.2 ⟨fun i => M * a i, by simp [e]⟩)

theorem Free.clear {B : Blurred c} (hD : 0 < D) (hm : ∀ i, |S.m i| < D) (hw : 0 < w) (hR : 2 * w ≤ R)
    (h : Free (wt B) (addr B) (D * exp (τ / c.z)) (R * (D * (D + 1)))) (sp : spread c τ ≤ w)
    (hu : u ∈ S.levelPointsAwayFromOrigin n D w R) : Clear S B w τ u := by
  have o : (1 : ℝ) ≤ D := mod_cast hD
  have pR : 0 < R := by linarith
  refine ⟨hw, sp, (h.mono (le_mul_of_one_le_left (exp_nonneg _) o) (by grw [← o]; nlinarith)).apart 1, fun i t m => ?_⟩
  obtain rfl | ne := eq_or_ne t 0
  · simp only [map_zero, zero_sub, neg_mem_iff, Nat.cast_one, norm_neg, one_mul] at m ⊢
    exact .inr (hu.2.2 i m)
  have l : ‖real (S.m i • u)‖ ≤ D * R := by
    rw [map_zsmul, norm_zsmul ℝ, norm_eq_abs]; gcongr; exacts [mod_cast (hm i).le, hu.2.1]
  have := h.far (t := D • t) (by simpa [← Nat.cast_smul_eq_nsmul ℚ, hD.ne'] using ne) (by
    convert add_mem (nsmul_mem (Nat.cast_one (R := ℚ) ▸ m) D) (zsmul_mem hu.1 (S.m i)) using 1
    simp only [map_nsmul, map_zsmul]; module)
  rw [B.size_nsmul, map_nsmul, map_nsmul, RCLike.norm_nsmul ℝ, nsmul_eq_mul] at this
  refine this.imp (fun h => by nlinarith) fun h => ?_
  have : R * (D + 1) ≤ ‖real (B.atom t)‖ := le_of_mul_le_mul_left (a := (D : ℝ)) (by linarith) (by linarith)
  linarith [norm_sub_norm_le (real (B.atom t)) (real (S.m i • u))]

open MatrixOrder in
theorem exists_enters (B : Blurred c) (hw : 0 < w) {L : ℝ} (l : w ≤ L * spread c τ) :
    ∃ u ∈ S.levelPointsAwayFromOrigin n D w (2 * w), Enters B (2 * L * √n) τ u := by
  have p := spread_pos B.z_pos τ
  obtain ⟨v, h₁, h₂⟩ := exists_axis p le_rfl
  obtain ⟨A, e⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 (blur_nonneg c τ).nonneg
  change _ = Aᵀ * A at e
  let y : Euc (Fin n) := .toLp 2 (A *ᵥ v)
  have hy : ‖y‖ ≤ √n := le_sqrt_of_sq_le (by
    rw [e, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose] at h₁; rwa [norm_sq_eq_dot])
  have : ‖toEuclideanLin Aᵀ ((2 * w / spread c τ) • y)‖ = 2 * w := by
    rw [e, ← mulVec_mulVec] at h₂
    rw [map_smul, norm_smul, show ‖toEuclideanLin Aᵀ y‖ = _ from h₂, norm_of_nonneg (by positivity)]; field_simp
  refine ⟨_, ⟨?_, by rw [real_vec]; exact this.le, fun i _ => ?_⟩, .axis (y := (2 * w / spread c τ) • y) e ?_⟩
  · rw [map_nsmul, finite_vec, smul_zero]; exact zero_mem _
  · rw [map_zsmul, real_vec, norm_zsmul ℝ, this, norm_eq_abs]
    exact le_mul_of_one_le_left (by positivity) (mod_cast Int.one_le_abs (S.ne_zero i))
  · grw [norm_smul, norm_of_nonneg (by positivity), hy, mul_div_assoc, (div_le_iff₀ p).2 l]

def Runs (B : Blurred c) (w R τ : ℝ) : Prop := spread c τ ≤ w ∧ Free (wt B) (addr B) (exp (τ / c.z)) R

theorem Runs.mono {B : Blurred c} (h : Runs B w R τ) (l : r ≤ τ) : Runs B w R r :=
  ⟨(spread_mono c l).trans h.1, h.2.mono (by have := B.z_pos; gcongr) le_rfl⟩

variable (n) in
theorem exists_stop' [NeZero n] {R : ℝ} (hR : 0 < R) :
    ∃ w > 0, 2 * w ≤ R ∧ ∃ C : ℝ, ∀ {P : Type} [Divisors P] {chain : P → Chain n}, HasUnits chain → ∃ T : P → ℝ,
    (IsConvex fun p => -T p) ∧ ∀ (p : P) (B : Blurred (chain p)), (∀ R, ∃ θ > 0, Free (wt B) (addr B) θ R) →
      (∀ τ, Runs B w R τ → τ - C * (chain p).z ≤ T p) ∧ Runs B w (2 * w) (T p - C * (chain p).z) := by
  obtain ⟨S⟩ : Nonempty (Stencil (n + n + 2 + 1)) := inferInstance
  obtain ⟨D, hD, hm⟩ : ∃ D : ℕ, 0 < D ∧ ∀ i, |S.m i| < D := ((eventually_gt_atTop 0).and
    (eventually_all.2 fun i => tendsto_natCast_atTop_atTop.eventually_gt_atTop _)).exists
  have o : (1 : ℝ) ≤ D := mod_cast hD
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = D * (D + 1) := ⟨_, rfl⟩
  have oκ : 1 ≤ κ := by nlinarith
  obtain ⟨w, hw, rfl⟩ : ∃ w > 0, R = 2 * w * κ ^ (n + 1 + 1) := ⟨R / 2 / κ ^ (n + 1 + 1), by positivity, by field_simp⟩
  have mono : Monotone fun l : ℕ => 2 * w * κ ^ l := fun a b l => by dsimp; gcongr
  have base (l : ℕ) : 2 * w ≤ 2 * w * κ ^ l := by simpa using mono l.zero_le
  obtain ⟨K, oK, scale⟩ := exists_scale (Euc (Fin n)) (n := n) (by simp) _ mono (by simpa)
  obtain ⟨C₁, lower⟩ := S.exists_le_time (by simp) n
  have hn : 1 ≤ √n := one_le_sqrt.2 (mod_cast NeZero.pos n)
  obtain ⟨C₂, upper⟩ := S.exists_time_le (L := 2 * (2 * K * D) * √n) (by positivity)
  let U := S.levelPointsAwayFromOrigin n D w (2 * w * κ ^ (n + 1))
  have : NeZero D := ⟨hD.ne'⟩
  refine ⟨w, hw, base _, max (C₁ + log D) C₂, fun {P} _ chain hc => ?_⟩
  refine ⟨fun p => sInf (S.time (chain p) w '' U),
    (hc.gaps S.c S.m _ 1 D (U := U) fun u h => ⟨?_, h.2.1⟩).1, fun p B fin => ?_⟩
  · have := h.1
    rwa [map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ, smul_mem_lattice_iff (NeZero.ne _), mul_one] at this
  dsimp only
  generalize chain p = c at B fin
  have z := B.z_pos
  have early (R : ℝ) : ∃ τ, Runs B w R τ := by
    obtain ⟨θ, pθ, h⟩ := fin R
    obtain ⟨t, e⟩ := exists_spread_eq z hw
    refine ⟨min t (c.z * log θ), e ▸ spread_mono c (min_le_left ..), h.mono ?_ le_rfl⟩
    grw [min_le_right, mul_div_cancel_left₀ _ z.ne', exp_log pθ]
  have low (τ) (h : Runs B w (2 * w * κ ^ (n + 1 + 1)) τ) : ∀ u ∈ U, τ - (C₁ + log D) * c.z ≤ S.time c w u := by
    intro u hu
    have := lower (Free.clear S (B := B) (τ := τ - c.z * log D) hD hm hw (base _) (h.2.mono ?_ (le_of_eq (by rw [← hκ]; ring)))
      (h.mono (sub_le_self _ (by positivity))).1 hu)
    · linarith
    · rw [sub_div, exp_sub, mul_div_cancel_left₀ _ z.ne', exp_log (by positivity), mul_div_cancel₀ _ (by positivity)]
  have bdd : BddBelow (S.time c w '' U) := (early _).elim fun τ h => ⟨_, forall_mem_image.2 (low τ h)⟩
  have sub {l} (hl : l ≤ n + 1) : S.levelPointsAwayFromOrigin n D w (2 * w * κ ^ l) ⊆ U := fun u h => ⟨h.1, h.2.1.trans (mono hl), h.2.2⟩
  constructor
  · intro τ h
    obtain ⟨t, e⟩ := exists_spread_eq z hw
    obtain ⟨u, hu, -⟩ := exists_enters S (D := D) B hw (L := 1) (τ := t) (by simp [e])
    grw [← le_max_left]
    exact le_csInf ⟨_, u, sub (l := 0) (by simp) (by simpa), rfl⟩ (forall_mem_image.2 (low τ h))
  have step (τ) (h : Runs B w (2 * w) τ) (stop : ¬Runs B w (2 * w) (τ + c.z * log 2)) :
      sInf (S.time c w '' U) ≤ τ + C₂ * c.z := by
    have use {l} (hl : l ≤ n + 1) {θ r : ℝ} (le : θ ≤ exp (τ / c.z)) (e : θ = K * D * exp (r / c.z))
        (free : Free (wt B) (addr B) (θ / K) (2 * w * κ ^ (l + 1))) {u} (hu : u ∈ S.levelPointsAwayFromOrigin n D w (2 * w * κ ^ l))
        (en : Enters B (2 * (2 * K * D) * √n) r u) : sInf (S.time c w '' U) ≤ τ + C₂ * c.z := by
      have : r ≤ τ := by
        rw [← div_le_div_iff_of_pos_right z, ← exp_le_exp]; grw [← le, e, ← o]
        exact le_mul_of_one_le_left (exp_nonneg _) (by simpa)
      grw [← this, csInf_le bdd ⟨u, sub hl hu, rfl⟩]
      exact upper (Free.clear S hD hm hw (base l) (free.mono (le_of_eq (by rw [e]; field_simp))
        (le_of_eq (by rw [← hκ]; ring))) (h.mono this).1 hu) en
    have when {θ : ℝ} (p : 0 < θ) : ∃ r, θ = K * D * exp (r / c.z) :=
      ⟨c.z * log (θ / (K * D)), by rw [mul_div_cancel_left₀ _ z.ne', exp_log (by positivity)]; field_simp⟩
    have atom {l} (hl : l ≤ n + 1) {θ : ℝ} (p : 0 < θ) (le : θ ≤ exp (τ / c.z))
        (free : Free (wt B) (addr B) (θ / K) (2 * w * κ ^ (l + 1))) {a} (ne : a ≠ 0)
        (h₁ : ‖addr B a‖ ≤ 2 * w * κ ^ l) (h₂ : ‖wt B a‖ ≤ 2 * θ) : sInf (S.time c w '' U) ≤ τ + C₂ * c.z := by
      obtain ⟨r, e⟩ := when p
      obtain ⟨d, a, pd, prim, rfl⟩ := exists_primitive ne
      rw [map_nsmul, RCLike.norm_nsmul ℝ, nsmul_eq_mul] at h₁ h₂
      replace h₁ := (le_mul_of_one_le_left (norm_nonneg _) (mod_cast pd)).trans h₁
      replace h₂ := (le_mul_of_one_le_left (norm_nonneg _) (mod_cast pd)).trans h₂
      obtain ⟨t, ht⟩ : ∃ t, D • t = B.int a := ⟨(D : ℚ)⁻¹ • B.int a, by simp [← Nat.cast_smul_eq_nsmul ℚ, hD.ne']⟩
      refine use hl le e free (u := B.atom t) ⟨?_, le_trans ?_ h₁, fun i m => ?_⟩ (.atom ?_)
      · rw [← map_nsmul, ht]; exact B.mem_lattice.2 ⟨a, by ext; simp [Blurred.int]⟩
      · change _ ≤ ‖real (B.atom (B.int a))‖
        rw [← ht, map_nsmul, map_nsmul, RCLike.norm_nsmul ℝ, nsmul_eq_mul]
        exact le_mul_of_one_le_left (norm_nonneg _) o
      · rw [← map_zsmul, B.mem_lattice] at m
        obtain ⟨m, hm'⟩ := m
        have := prim.dvd (a := (S.m i).natAbs) (k := D) fun j => by
          have e₁ := congrFun ht j
          have e₂ := congrFun hm' j
          simp [Blurred.int] at e₁ e₂
          have : (D : ℤ) ∣ S.m i * a j := ⟨m j, Int.cast_injective (α := ℚ) (by push_cast; rw [← e₁, ← e₂]; ring)⟩
          exact this.trans (mul_dvd_mul_right (Int.dvd_natAbs.2 dvd_rfl) _)
        have := Nat.le_of_dvd (Int.natAbs_pos.2 (S.ne_zero i)) this
        have := abs_lt.1 (hm i)
        omega
      · have : D * B.size r t ≤ 2 * K * D := by
          rw [← B.size_nsmul, ht, size_int, div_le_iff₀ (exp_pos _)]; linarith
        grw [← hn]; nlinarith [B.size_nonneg r t]
    obtain free | ⟨l, hl, a, ne, h₁, h₂, free⟩ := scale (wt B) (addr B) _ (by simpa using h.2)
    · obtain sp | sp := le_or_gt (spread c (τ + c.z * log 2)) w
      · have := not_and.1 stop sp
        simp only [Free, not_forall, not_or, not_le] at this
        obtain ⟨a, ne, h₁, h₂⟩ := this
        rw [add_div, exp_add, mul_div_cancel_left₀ _ z.ne', exp_log two_pos] at h₁
        exact atom (l := 0) (by simp) (exp_pos _) le_rfl free ne (by simpa using h₂.le) (by linarith)
      obtain ⟨r, e⟩ := when (exp_pos (τ / c.z))
      obtain ⟨u, hu, en⟩ := exists_enters S (D := D) B hw (L := 2 * K * D) (τ := r) (sp.le.trans_eq (by
        rw [spread_eq c _ τ, Stencil.exp_double z, spread_eq c τ r, sub_div, exp_sub, e]; field_simp))
      exact use (l := 0) (by simp) le_rfl e free (by simpa) en
    · obtain ⟨θ, pθ, f⟩ := fin (‖addr B a‖ + 1)
      have := pθ.trans_le ((f a ne).resolve_right (by simp))
      exact atom hl this h₂ free ne h₁ (by linarith)
  by_contra stop
  obtain ⟨τ, h⟩ := early (2 * w)
  have all (i : ℕ) : Runs B w (2 * w) (τ + i * (c.z * log 2)) := by
    induction i with
    | zero => simpa
    | succ i ih =>
      by_contra no
      refine stop (ih.mono ?_)
      grw [← le_max_right, step _ ih (by simpa [add_mul, add_assoc] using no)]; simp
  obtain ⟨i, hi⟩ := Archimedean.arch (sInf (S.time c w '' U) - max (C₁ + log D) C₂ * c.z - τ)
    (show 0 < c.z * log 2 by positivity)
  exact stop ((all i).mono (by rw [nsmul_eq_mul] at hi; linarith))

theorem exists_stop {P : Type} [Divisors P] {chain : P → Chain n} (hc : HasUnits chain) {R : ℝ} (hR : 0 < R) :
    ∃ w > 0, 2 * w ≤ R ∧ ∃ (T : P → ℝ) (C : ℝ),
    (IsConvex fun p => -T p) ∧ ∀ (p : P) (B : Blurred (chain p)), (∀ R, ∃ θ > 0, Free (wt B) (addr B) θ R) →
      (∀ τ, Runs B w R τ → τ - C * (chain p).z ≤ T p) ∧ Runs B w (2 * w) (T p - C * (chain p).z) :=
  have : NeZero n := ⟨(chain (Divisors.nonempty P).some).dim_ne_zero⟩
  have ⟨w, a, b, C, h⟩ := exists_stop' n hR
  ⟨w, a, b, (h hc).imp fun _ h => ⟨C, h⟩⟩

end FormsAsCovers.Infinity.Patch
