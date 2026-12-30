import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Patch.PatchDivisor

namespace FormsAsCovers.Infinity.Patch

open Real MeasureTheory Grand Grand.Entry Grand.Limit Grand.𝔸 Filter Set Topology
open Grand.BallForms (gauss)
open Matrix hiding vec
open scoped SchwartzMap

variable {n k D : ℕ} {c : Chain n} {w τ R ε : ℝ}

def AtomicNoShortPointBefore (c : Chain n) (D : ℕ) (τ : ℝ) : Prop := ∀ t < τ, t ∈ c.times 1 ∧
  ∀ x ∈ c.group 1 t, finite (D • x) ∈ lattice (Fin n) 1 → D * ‖real x‖ < 2⁻¹ → real x = 0 ∧ finite x ∈ lattice (Fin n) 1

theorem Stencil.le_time_of_sharp (S : Stencil k) (hk : k ≠ 0) (hw : 0 < w) (s : c.z = 0) (hm : ∀ i, |S.m i| < D) (small : D * (D * R + w) < 2⁻¹)
    (q : AtomicNoShortPointBefore c D τ) {u} (m : u ∈ S.levelPointsAwayFromOrigin n D w R) : τ ≤ S.time c w u := by
  have h := isBump_round (E := Euc (Fin n)) hw
  have miss i t (l : t < τ) x (g : x ∈ c.group 1 t) : bump (round _ w) 1 (S.m i • u) x = 0 := by
    by_contra ne
    have a : finite x - finite (S.m i • u) ∈ lattice (Fin n) 1 := by simpa using (h.lives 1 _).mem ne
    have b := (h.lives 1 _).near ne
    have le : ‖real (S.m i • u)‖ ≤ D * R := by
      rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℝ, norm_smul, norm_eq_abs]
      exact mul_le_mul (mod_cast (hm i).le) m.2.1 (norm_nonneg _) D.cast_nonneg
    obtain ⟨e, f⟩ := (q t l).2 x g (by convert add_mem (nsmul_mem a D) (zsmul_mem m.1 (S.m i)) using 1; simp only [map_nsmul, map_zsmul]; module)
      (by grw [norm_le_norm_add_norm_sub' (real x) (real (S.m i • u)), le, b]; exact small)
    rw [e, zero_sub, norm_neg] at b
    linarith [m.2.2 i (by simpa only [sub_sub_cancel] using sub_mem f a)]
  refine le_of_forall_lt_imp_le_of_dense fun r lt => ?_
  have p := S.mirror_nonneg hk hw u
  have l := c.tailPart_nonneg (φ := ∑ i, S.c i • gap (round _ w) 1 (S.m i • u))
    (by rw [← Test.mirror_apply_zero]
        simp only [map_sum, map_smul, Test.sum_apply, Test.smul_apply, Test.mirror_apply_zero, integral_gap]
        simp) fun ξ _ => p ξ
  have := (hasTotal_step r).mono (HasTotal.sum .univ fun i => (hasTotal_gap c 1 h (miss i r lt 0 (zero_mem _))).mul (S.c i)) (by simp [S.sum_eq hk]) fun t => ?_
  · simp only [map_sum, map_smul, smul_eq_mul, mul_sub, Finset.sum_sub_distrib] at l this
    rw [time]; linarith
  obtain le | le := le_or_gt t r
  · have zero i : c.mass 1 t (bump (round _ w) 1 (S.m i • u)) = 0 := integral_eq_zero_of_ae ((c.ae_mem_group 1 s t).mono (miss i t (le.trans_lt lt)))
    simpa only [indicator_of_mem (mem_Iic.2 le), gap_eq, map_sub, zero, sub_zero, ← Finset.sum_mul, S.sum_eq hk, one_mul, Pi.one_apply] using
      one_le_mass_bump s h (q t (le.trans_lt lt)).1
  · simpa only [indicator_of_notMem (notMem_Iic.2 le), map_sum, map_smul, smul_eq_mul] using c.mass_nonneg_of_mirror 1 t p

theorem exists_stop_both {P : Type} [Divisors P] {chain : P → Chain n} (hc : HasUnits chain) {R : ℝ} (hR : 0 < R) :
    ∃ w > 0, 2 * w ≤ R ∧ ∃ (T : P → ℝ) (C : ℝ),
    (IsConvex fun p => -T p) ∧ (∃ d ≠ 0, ∀ p τ, (chain p).z = 0 → R ≤ 2⁻¹ → AtomicNoShortPointBefore (chain p) d τ → τ ≤ T p) ∧
    ∀ (p : P) (B : Blurred (chain p)), (∀ R, ∃ θ > 0, Free (wt B) (addr B) θ R) →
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
  have hn : 1 ≤ √n := one_le_sqrt.2 (mod_cast Nat.pos_of_ne_zero (chain (Divisors.nonempty P).some).dim_ne_zero)
  obtain ⟨C₂, upper⟩ := S.exists_time_le (L := 2 * (2 * K * D) * √n) (by positivity)
  let U := S.levelPointsAwayFromOrigin n D w (2 * w * κ ^ (n + 1))
  have : NeZero D := ⟨hD.ne'⟩
  refine ⟨w, hw, base _, fun p => sInf (S.time (chain p) w '' U), max (C₁ + log D) C₂,
    (hc.gaps S.c S.m _ 1 D (U := U) fun u h => ⟨?_, h.2.1⟩).1, ⟨D, hD.ne', fun p τ z l q => ?_⟩, fun p B fin => ?_⟩
  · have := h.1
    rwa [map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ, smul_mem_lattice_iff (NeZero.ne _), mul_one] at this
  · obtain ⟨v, e⟩ := exists_norm (chain p) (w := 2 * w) (by positivity)
    refine le_csInf (.image _ ⟨vec v 0, by rw [map_nsmul]; simp, by simpa [e] using base _, fun i _ => ?_⟩) (forall_mem_image.2 fun u m =>
      S.le_time_of_sharp (by simp) hw z hm ?_ q m)
    · rw [map_zsmul, real_vec, ← Int.cast_smul_eq_zsmul ℝ, norm_smul, e, norm_eq_abs]
      exact le_mul_of_one_le_left (by positivity) (mod_cast Int.one_le_abs (S.ne_zero i))
    · have := base (n + 1)
      rw [pow_succ, ← mul_assoc] at l
      generalize 2 * w * κ ^ (n + 1) = R at this l ⊢
      rw [hκ] at l; nlinarith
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

theorem exists_divisor_le_neg_mul_log_rho {P : Type} [Divisors P] {c : P → Chain n} (hc : HasUnits c) (hε : 0 < ε) :
    ∃ δ > 0, 2 * δ ≤ 2⁻¹ ∧ ∃ d ≠ 0, ∃ (C B : ℝ) (k : ℕ), ∀ (M : ℕ) [NeZero M] (y : Fin n → Fin n → 𝔸f), (∀ i, y i ∈ lattice (Fin n) 1) →
      ∃ D H : P → ℝ, Dominates H D ∧ SizeLE D (B * M ^ k) ∧ SizeLE H (B * M ^ k) ∧
      (∀ p a τ, (c p).z = 0 → AtomicNoShortPointBefore (c p) d τ → (∀ i, ∃ u, (finite u - y i ∈ lattice (Fin n) M ∧ ‖real u - EuclideanSpace.single i 1‖ ≤ δ) ∧
        (c p).G (gap (round _ δ) M u) ≤ a) → τ - a ≤ D p) ∧
      (∀ p b, InPatch (c p) δ b → HasCells b M y → -((c p).z * log (rho b)) - C * (c p).z ≤ D p) ∧
      ∀ p, 0 < (c p).z → (c p).mirror.z ≤ 3 / 2 * (c p).z → 0 ≤ D p →
        ∃ b, InPatch (c p) ε b ∧ HasCells b M y ∧ D p ≤ -((c p).z * log (rho b)) := by
  obtain ⟨ε₀, p₀, basis⟩ := exists_inPatch n
  obtain ⟨η, pη, l₁, l₂, l₃⟩ : ∃ η > 0, η ≤ ε ∧ η ≤ ε₀ ∧ η ≤ 1 := ⟨min ε (min ε₀ 1), by positivity, by simp, by simp, by simp⟩
  have : NeZero n := ⟨(c (Divisors.nonempty P).some).dim_ne_zero⟩
  have hn : (1 : ℝ) ≤ n := mod_cast NeZero.one_le
  obtain ⟨w, hw, lw, T, C₁, conv, ⟨d, hd, quiet⟩, stop⟩ := exists_stop_both hc (R := η / (2 * n)) (by positivity)
  have lR : η / (2 * n) ≤ 2⁻¹ := by rw [div_le_iff₀ (by positivity)]; linarith
  have lw' := lw.trans lR
  rw [le_div_iff₀ (by positivity)] at lw
  obtain ⟨C₂, -, lower⟩ := exists_le_G_round n
  obtain ⟨C₃, upper⟩ := exists_entry_le_patch n
  obtain ⟨k, A, pA, size⟩ := hc.size_gap (round _ w) (1 + w)
  obtain ⟨A₁, s₁⟩ := conv.exists_size
  obtain ⟨A₂, s₂⟩ := hc.convex_z.exists_size
  refine ⟨w, hw, lw', d, hd, C₁ - log w + C₃ + (C₁ + C₂ + 1), A₁ + (1 + 2 * n) * A + |C₁ + C₂ + 1| * A₂, k, fun M _ a ha => ?_⟩
  let U (i : Fin n) := {u : Fin n → 𝔸 | finite u - a i ∈ lattice (Fin n) M ∧ ‖real u - EuclideanSpace.single i 1‖ ≤ w}
  let Y (i p) := sInf ((fun u => (c p).G (gap (round _ w) M u)) '' U i)
  have hU (i : Fin n) : ∀ u ∈ U i, finite u ∈ lattice (Fin n) ((1 : ℕ) : ℚ)⁻¹ ∧ ‖real u‖ ≤ 1 + w := fun u h =>
    ⟨by simpa using add_mem (lattice_nat_le h.1) (ha i), (norm_le_norm_add_norm_sub' ..).trans (add_le_add (by simp) h.2)⟩
  have nU (i : Fin n) : (U i).Nonempty := ⟨vec (EuclideanSpace.single i 1) (a i), by simp [U, hw.le]⟩
  have hY (i) := hc.gaps (ι := Unit) 1 1 (round _ w) M 1 (hU i)
  simp only [Finset.univ_unique, Finset.sum_singleton, Pi.one_apply, one_mul, one_smul] at hY
  have sY (i : Fin n) : SizeLE (Y i) (A * M ^ k) := fun p => abs_le.2
    ⟨le_csInf ((nU i).image _) (forall_mem_image.2 fun u m => (size M u (hU i u m)).neg_le p),
      (nU i).elim fun u m => (csInf_le ((hY i).2 p) ⟨u, m, rfl⟩).trans ((size M u (hU i u m)).le p)⟩
  have sM : SizeLE (fun p => Finset.univ.sup' Finset.univ_nonempty (Y · p)) (A * M ^ k) := fun p => by
    obtain ⟨i, -, e⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (Y · p)
    simpa only [e] using sY i p
  have dom := (IsConvex.sum (s := .univ) (f := fun i p => -Y i p) fun i _ => (hY i).1).dominates_of_add
    (w := fun p => Finset.univ.sup' Finset.univ_nonempty (Y · p)) <|
    (IsConvex.sup' Finset.univ_nonempty fun (i : Fin n) _ =>
      IsConvex.sum (s := Finset.univ.erase i) (f := fun i p => -Y i p) fun j _ => (hY j).1).congr fun p => by
        rw [Finset.add_sup']; congr! 1; simp; ring
  have oM : (1 : ℝ) ≤ M ^ k := one_le_pow₀ (mod_cast NeZero.one_le)
  have b₁ := le_mul_of_one_le_right s₁.nonneg oM
  have b₂ := le_mul_of_one_le_right (mul_nonneg (abs_nonneg (C₁ + C₂ + 1)) s₂.nonneg) oM
  have b₃ : 0 ≤ n * A * M ^ k := by positivity
  refine ⟨_, _, (conv.dominates.neg.sub dom).sub (hc.convex_z.dominates.mul (c := C₁ + C₂ + 1) le_rfl),
    ((s₁.neg.sub sM).sub (s₂.mul_left _)).mono (by rw [norm_eq_abs]; linarith),
    ((s₁.add (sM.add ((SizeLE.sum fun i _ => (sY i).neg).const_mul two_pos.le))).add (s₂.const_mul (abs_nonneg _))).mono
      (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; linarith),
    fun p x τ z q first => ?_, fun p b h cells => ?_, fun p z hz pos => ?_⟩
  · have h₂ : Finset.univ.sup' Finset.univ_nonempty (Y · p) ≤ x := Finset.sup'_le _ _ fun i _ =>
      let ⟨_, m, l⟩ := first i; (csInf_le ((hY i).2 p) ⟨_, m, rfl⟩).trans l
    rw [z]
    linarith [quiet p τ z lR q]
  · have z := h.1.z_pos
    have l : n * w ≤ 2⁻¹ := by linarith
    have r := rho_pos h.1
    obtain ⟨τ, e⟩ : ∃ τ, exp (τ / (c p).z) = √b.q.trace :=
      ⟨(c p).z * log _, by rw [mul_div_cancel_left₀ _ z.ne', exp_log (sqrt_pos.2 (trace_pos h.1))]⟩
    have sp : spread (c p) τ = rho b := by rw [spread_of h.1, e, rho]
    have h₁ := (stop p _ (exists_free h.1)).1 (τ + (c p).z * log (w / rho b))
      ⟨by rw [spread_add z (by positivity), sp, div_mul_cancel₀ _ r.ne'], (h.free l _).mono le_rfl lR⟩
    have h₂ : Finset.univ.sup' Finset.univ_nonempty (Y · p) ≤ τ + C₃ * (c p).z := Finset.sup'_le _ _ fun i _ =>
      (csInf_le ((hY i).2 p) ⟨_, ⟨cells i, by rw [real_atom, cast_single]; exact h.near i⟩, rfl⟩).trans
        (upper h l hw lw' (sp.trans_le h.small) e i)
    rw [log_div hw.ne' r.ne'] at h₁
    linarith
  obtain ⟨j, b, h⟩ := (c p).exists_isBlurred z
  obtain ⟨y, hy⟩ : ∃ y, Finset.univ.sup' Finset.univ_nonempty (Y · p) = y := ⟨_, rfl⟩
  have le (i) := (Finset.le_sup' (Y · p) (Finset.mem_univ i)).trans hy.le
  rw [hy] at pos
  have runs := (stop p _ (exists_free h)).2
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = y + (C₂ + 1) * (c p).z := ⟨_, rfl⟩
  have runs' := runs.mono (r := τ) (by linarith)
  have sn : √n * w ≤ η := by nlinarith [sqrt_le_self_iff.2 (.inr hn)]
  obtain ⟨b', k, cells, r⟩ := basis (M := M) ha h hz (exp_pos (τ / (c p).z)) l₂ (by grw [← spread_of h, runs'.1, sn]) fun i => by
    obtain ⟨_, ⟨u, hu, rfl⟩, lt⟩ := exists_lt_of_csInf_lt ((nU i).image _)
      ((le i).trans_lt (lt_add_of_pos_right _ z))
    have := mt (lower (toBlurred h) (u := u) hw runs'.1 (runs'.2.apart M)) (not_le.2 (by linarith))
    simp only [Blurred.Far, not_forall, not_or, not_le] at this
    obtain ⟨t, m, h₁, h₂⟩ := this
    rw [Blurred.size, norm_root, neg_div, Real.exp_neg, inv_mul_lt_one₀ (exp_pos _)] at h₁
    refine ⟨t, sub_add_sub_cancel (b.fin t) .. ▸ add_mem m hu.1, h₁.le, (norm_sub_le_norm_sub_add_norm_sub _ (real u) _).trans ?_⟩
    rw [real_atom] at h₂
    nlinarith [hu.2]
  refine ⟨b', k.mono l₁, cells, ?_⟩
  grw [← spread_of h, spread_eq _ τ (T p - C₁ * (c p).z), runs.1, mul_left_comm, sn, l₃, mul_one,
    ← log_le_iff_le_exp (rho_pos k.1), le_div_iff₀ z] at r
  linarith

end FormsAsCovers.Infinity.Patch
