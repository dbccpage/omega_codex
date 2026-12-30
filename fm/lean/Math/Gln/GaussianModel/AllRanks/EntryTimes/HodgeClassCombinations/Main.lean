import Gln.GaussianModel.AllRanks.EntryTimes.HodgeClassCombinations.ConvexMinimum
import Gln.GaussianModel.AllRanks.EntryTimes.HodgeClassCombinations.AverageDensity

noncomputable section

namespace Grand.Entry

open Real Filter Tube MeasureTheory Limit Set

variable {n : ℕ} {c : Chain n} {N : Window} {φ : Test (Fin n) ℝ} {C : ℕ} {X Y h s t y k e H : ℝ}

theorem Atoms.theta_le (A : Atoms c N) (NX : N.size ≤ X) (ht : t ∈ c.times N.mod) (m : Moderate X (c.ball N t)) (pos : ∀ x, 0 ≤ φ x) :
    HasSum (fun a => φ (N.point (A.addr a)) * A.jump t a) (A.theta φ t) ∧
      |A.theta φ t| ≤ φ.seminorm (n + n + 2) * 2 ^ (n + n + 2) * (X ^ n * (2 * (2 * X + 1) ^ (n + n))) := by
  classical
  have p (a) : 0 ≤ φ (N.point (A.addr a)) * A.jump t a := mul_nonneg (pos _) (by unfold jump; positivity)
  suffices H : ∀ S : Finset A, ∑ a ∈ S, φ (N.point (A.addr a)) * A.jump t a ≤ _ from
    ⟨(summable_of_sum_le p H).hasSum, (abs_of_nonneg (tsum_nonneg p)).trans_le (Real.tsum_le_of_sum_le p H)⟩
  intro S
  have := φ.seminorm_nonneg (n + n + 2)
  grw [← A.sum_length_le NX ht m (s := {a ∈ S | a ≠ 0 → A.time a ≤ t}) fun a h _ => (Finset.mem_filter.1 h).2, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_le_sum fun a _ => ?_
  unfold jump
  split_ifs with l
  · have := A.length_nonneg t a
    have len : 1 + A.length t a ≤ 2 * (1 + ‖(A.addr a).1‖) := by
      linarith [A.length_le (τ := t) (a := a) zero_le_one (by simpa using A.quad_le_one l), norm_nonneg (A.addr a).1]
    grw [len, ← φ.le_seminorm _ (N.point (A.addr a)), ← le_norm_self (φ _), Window.point, 𝔸.real_vec, mul_pow]
    exact le_of_eq (by field_simp)
  · simp

theorem Estimates.le_before (E : Estimates c C h) (A : Atoms c N) (hX : 2 ≤ X) (NX : N.size ≤ X) (hy : y ∈ c.times N.mod) (m : Moderate X (c.ball N y))
    (fits : N.Fits φ) (pos : ∀ x, 0 ≤ φ x) (hs : s ≤ y) (ht : t ≤ y) :
    c.before N.mod t φ + A.theta φ t * (s - t) ≤ c.before N.mod s φ + 2 * X ^ C * φ.seminorm C * c.z := by
  classical
  have mem {s} (l : s ≤ y) := c.isLowerSet_times _ l hy
  have mod {s} (l : s ≤ y) := m.of_le hy l (by linarith) le_rfl
  have near {s} (l : s ≤ y) := abs_le.1 (E.before_sub_le A (ε := 0) (F := fun x => φ (N.point x)) hX NX (mem l) (mod l) fits (by simp))
  have sum {s} (l : s ≤ y) := (E.summable A hX NX (mem l) (mod l) φ).hasSum
  have := hasSum_le (fun a => ?_) ((sum ht).add (((A.theta_le NX (mem ht) (mod ht) pos).1.sub (hasSum_ite_eq 0 (φ 0))).mul_right (s - t))) (sum hs)
  · linarith [(near hs).1, (near ht).2]
  obtain rfl | ne := eq_or_ne a 0
  · simp [Atoms.age, Atoms.jump]
  rw [ite_eq_right ne, sub_zero, mul_assoc, ← mul_add]
  exact mul_le_mul_of_nonneg_left (by unfold Atoms.age Atoms.jump; split_ifs <;> grind) (pos _)

theorem abs_sub_le_of_slopes {g θ : ℝ → ℝ} {t₀ e' J D : ℝ} (he : 0 ≤ e) (hD : 0 ≤ D) (late : t₀ ≤ y + e) (le : ∀ s ≤ y, H ≤ g s + e) (ge : ∃ s ≤ y, g s ≤ H + e)
    (sub : ∀ s ≤ max y t₀, ∀ t ≤ max y t₀, g t + θ t * (s - t) ≤ g s + e') (hJ : ∀ t ≤ t₀, |θ t| ≤ J)
    (up : ∀ t ≤ t₀, 0 < θ t → t₀ - t < D) (down : ∀ t ≤ y, θ t < 0 → t - t₀ < D) : |H - g t₀| ≤ e + 2 * e' + J * (e + D) := by
  have J0 := (abs_nonneg _).trans (hJ t₀ le_rfl)
  have e0 := sub t₀ (by simp) t₀ (by simp)
  have mul {t x d} (l : t ≤ t₀) (h : |x| ≤ d) : -(J * d) ≤ θ t * x := neg_le_of_abs_le (by grw [abs_mul, hJ t l, h])
  refine abs_le.2 ⟨?_, ?_⟩
  · obtain ⟨s, l, h⟩ := ge
    obtain ⟨t, l', near, sign⟩ : ∃ t ≤ max y t₀, |t - t₀| ≤ D ∧ 0 ≤ θ t * (s - t) := by
      obtain a | a := le_total s (t₀ - D)
      · exact ⟨t₀ - D, by grind, by grind, mul_nonneg_of_nonpos_of_nonpos (le_of_not_gt fun h => by simpa using up _ (by linarith) h) (by linarith)⟩
      obtain b | b := le_total (t₀ + D) s
      · exact ⟨t₀ + D, by grind, by grind, mul_nonneg (le_of_not_gt fun h => by simpa using down _ (by linarith) h) (by linarith)⟩
      · exact ⟨s, by grind, by grind, by simp⟩
    linarith [sub s (by simp [l]) t l', sub t l' t₀ (by simp), mul le_rfl near, mul_nonneg J0 he]
  · linarith [le _ (min_le_left y t₀), sub t₀ (by simp) (min y t₀) (by simp), mul (x := t₀ - min y t₀) (d := e) (min_le_right y t₀) (by grind), mul_nonneg J0 hD]

theorem HasTotal.exists_near {g g' f : ℝ → ℝ} {a b T : ℝ} (h : HasTotal g a T) (hf : HasTotal f b e) (hb : b = 0) (m : Measurable g')
    (l : ∀ t, |g' t - g t| ≤ f t) : ∃ T', HasTotal g' a T' ∧ |T' - T| ≤ e := by
  obtain ⟨i, eq⟩ := hf
  simp only [hb, zero_mul, sub_zero] at i eq
  have mg : AEStronglyMeasurable g := (h.1.1.add ((measurable_one.indicator (measurableSet_Iic (a := 0))).const_mul a).aestronglyMeasurable).congr (.of_forall (by simp))
  exact ⟨_, (h.add (hasTotal_integral (i.mono' (f := fun t => g' t - g t) (m.aestronglyMeasurable.sub mg) (.of_forall l)))).congr (by simp) (add_zero a) rfl,
    by rw [add_sub_cancel_left, ← eq]; exact norm_integral_le_of_norm_le (f := fun t => g' t - g t) i (.of_forall l)⟩

theorem IsMinimum.hasTotal (M : IsMinimum c N φ X k e H y) (sharp : c.z = 0) (fits : N.Fits φ) (pos : ∀ x, 0 ≤ φ x) (hk : φ 0 < k) (he : 0 < e)
    (mod : ∀ t ∈ c.times N.mod, c.mass N.mod t φ < k → Moderate X (c.ball N t)) :
    ∃ T, HasTotal ((c.times N.mod).indicator fun t => max (k - c.mass N.mod t φ) 0) (k - φ 0) T ∧ |H + T| ≤ (1 + k) * e := by
  classical
  obtain ⟨A⟩ : Nonempty (Atoms c N) := inferInstance
  have mem {s} (l : s ≤ y) := c.isLowerSet_times _ l M.mem
  have mono {s t} (l : s ≤ t) (ht : t ∈ c.times N.mod) : c.mass N.mod s φ ≤ c.mass N.mod t φ :=
    hasSum_le (fun a => mul_le_mul_of_nonneg_left (by grind [Atoms.jump]) (pos _)) (A.hasSum_of_sharp sharp (c.isLowerSet_times _ l ht) fits)
      (A.hasSum_of_sharp sharp ht fits)
  obtain ⟨s₀, l₀, lt₀⟩ : ∃ s ≤ y, c.mass N.mod s φ < k := by
    by_contra! h
    have : IntegrableOn (fun _ => k - φ 0) (Iic y) := (c.integrableOn_Iic N.mod M.mem φ).mono' aestronglyMeasurable_const
      (ae_restrict_of_forall_mem measurableSet_Iic fun s l => by grw [norm_of_nonneg (by linarith), h s l])
    simp [sub_eq_zero, hk.ne'] at this
  have bdd : BddAbove {s | s ≤ y ∧ c.mass N.mod s φ < k} := ⟨y, fun _ h => h.1⟩
  obtain ⟨s, l, lt, last⟩ : ∃ s ≤ y, c.mass N.mod s φ < k ∧ ∀ t ∈ c.times N.mod, c.mass N.mod t φ < k → t ≤ s + e := by
    obtain lt | ge := lt_or_ge (c.mass N.mod y φ) k
    · exact ⟨y, le_rfl, lt, fun t ht h => M.late t ht (mod t ht h)⟩
    obtain ⟨s, m, near⟩ := exists_lt_of_lt_csSup (s := {s | s ≤ y ∧ c.mass N.mod s φ < k}) ⟨s₀, l₀, lt₀⟩ (sub_lt_self _ he)
    exact ⟨s, m.1, m.2, fun t ht h => by linarith [le_csSup bdd ⟨le_of_not_ge fun l => by linarith [mono l ht], h⟩]⟩
  have part {s} (l : s ≤ y) : HasTotal ((Iic s).indicator fun t => k - c.mass N.mod t φ) (k - φ 0) (k * s - c.before N.mod s φ) :=
    (((hasTotal_step s).mul (k - φ 0)).sub (hasTotal_integral ((c.integrableOn_Iic N.mod (mem l) φ).integrable_indicator measurableSet_Iic))).congr
      (fun t => by by_cases h : t ≤ s <;> simp [h]) (by simp) (by rw [integral_indicator measurableSet_Iic, Chain.before]; ring)
  obtain ⟨T, hT, near⟩ := (part l).exists_near (g' := (c.times N.mod).indicator fun t => max (k - c.mass N.mod t φ) 0)
    (((hasTotal_step (s + e)).sub (hasTotal_step s)).mul k) (by simp)
    ((((c.measurable_mass N.mod φ).const_sub k).max measurable_const).indicator (c.isOpen_times _).measurableSet) fun t => by
      have : 0 ≤ c.mass N.mod t φ := integral_nonneg pos
      have k0 := (pos 0).trans hk.le
      have h₁ := last t
      have h₂ (h : t ≤ s) := And.intro (mem (h.trans l)) ((mono h (mem l)).trans_lt lt)
      simp only [indicator, mem_Iic, Pi.one_apply]
      clear * - this k0 h₁ h₂ he
      split_ifs <;> grind
  obtain ⟨s', l', ge⟩ := M.ge
  have := (part l').mono hT rfl fun t => by
    have (h : t ≤ s') := mem (h.trans l')
    simp only [indicator, mem_Iic]
    clear * - this
    grind
  exact ⟨T, hT, abs_le.2 ⟨by linarith [mul_nonneg ((pos 0).trans hk.le) he.le], by linarith [le_of_abs_le near, M.le s l]⟩⟩

theorem IsMinimum.abs_le (M : IsMinimum c N φ X k e H y) (E : Estimates c C h) (hX : 2 ≤ X) (XY : X ≤ Y) (NX : N.size ≤ X) (m : Moderate Y (c.ball N y))
    (fits : N.Fits φ) (hk : k - φ 0 ∈ Icc 0 2) (he : 0 ≤ e) : |H| ≤ 3 * e + (Y ^ C * φ.seminorm C * (C + 1) + 2 * (Y ^ C + C + 1)) * h := by
  obtain ⟨A⟩ : Nonempty (Atoms c N) := inferInstance
  have hh := E.pos
  have Y0 : 0 < Y := by linarith
  have := φ.seminorm_nonneg C
  have small {s} (l : s ≤ y) : |c.before N.mod s φ - φ 0 * s| ≤ Y ^ C * (φ.seminorm C * (C * h) + φ.seminorm C * h) := by
    grw [← E.z_le]
    simpa using E.before_sub_le A (F := 0) (ε := φ.seminorm C) (by linarith) (by linarith) (c.isLowerSet_times _ l M.mem) (m.of_le M.mem l Y0 le_rfl) fits
      fun x => by simpa [Window.point] using φ.le_seminorm C (N.point x)
  have pC : 0 ≤ C * h := by positivity
  have pY : 0 ≤ Y ^ C * h := by positivity
  refine _root_.abs_le.2 ⟨?_, ?_⟩
  · obtain ⟨s, l, ge⟩ := M.ge
    have : (k - φ 0) * s ≤ 2 * (Y ^ C * h) := by have := hk.1; grw [l, E.moderate_le (by linarith) (by linarith) M.mem m, hk.2]
    linarith [neg_le_of_abs_le (small l)]
  have ht : -((Y ^ C + C + 1) * h) ∈ c.times N.mod := c.isLowerSet_times _ (by linarith) (E.early_times (R := Y) (by linarith) (by linarith))
  have := M.late _ ht (Atoms.Misses.moderate (A := A) (τ := -(Y ^ C * h)) (w := 1)
    (fun a ne near => E.le_time A (by linarith) (by linarith) ne (le_trans (by simp) (near.2.trans (by linarith)))) ht (by linarith)
    ((spread_mono c (by linarith)).trans (E.early_spread.trans (by linarith))) NX (by linarith))
  have : (k - φ 0) * -y ≤ 2 * ((Y ^ C + C + 1) * h + e) := (mul_le_mul_of_nonneg_left (by linarith) hk.1).trans (mul_le_mul_of_nonneg_right hk.2 (by positivity))
  linarith [le_of_abs_le (small le_rfl), M.le y le_rfl]

variable {P : Type} [Places n P]

variable (N) in
structure IsHodge (φ : Test (Fin n) ℝ) (C : ℕ) (r J η k : ℝ) (H : P → ℝ) : Prop where
  convex : IsConvex H
  size : SizeLE H (J * (1 + η))
  sharp {p : P} : z p = 0 → chain p ∈ Omega N r →
    ∃ T, HasTotal (((chain p).times N.mod).indicator fun t => max (k - (chain p).mass N.mod t φ) 0) (k - φ 0) T ∧ |H p + T| ≤ J * η * majorant p
  thin {p : P} {s t : ℝ} : s ≤ r → t ∈ (chain p).times N.mod → Ample.Central s ((chain p).ball N t) →
    |H p - ((chain p).before N.mod t φ - k * t)| ≤ J * (z p + stay N (big s ^ C) (chain p) + η * majorant p)

variable (P N) in
theorem exists_isHodge : ∃ D : ℕ, ∀ {φ : Test (Fin n) ℝ} {C : ℕ} {r X η : ℝ}, Averages N φ C r X → 96 ≤ X → N.size ≤ X → exp (-X) ≤ η → φ.seminorm D ≤ X →
    (∀ x, X ≤ ‖𝔸.real x‖ → (1 + ‖𝔸.real x‖) ^ D * φ x ≤ η) → ∀ k ∈ Icc 2⁻¹ 2, ∃ H : P → ℝ, IsHodge N φ C r (X ^ D) η k H := by
  obtain ⟨K, E⟩ := (estimates P).exists
  obtain ⟨L, min⟩ := exists_minimum P
  obtain ⟨D, le, p₁, p₂, p₃⟩ := ((eventually_ge_atTop (K + L + (n + n + 2))).and <|
    (eventually_le_pow fun X => 3 * X ^ L * (K + 1) + ((X ^ L + X) ^ K * X * (K + 1) + 2 * ((X ^ L + X) ^ K + K + 1))).and <|
    (eventually_le_pow fun X => (1 + 2) * X ^ L).and <| eventually_le_pow fun X => X ^ L + 4 * (X ^ L + X) ^ K * X +
      (X * 2 ^ (n + n + 2) * ((X ^ L + X) ^ n * (2 * (2 * (X ^ L + X) + 1) ^ (n + n))) + 2) * (X ^ L + X)).exists
  refine ⟨D, fun {φ C r X η} V hX NX hη semi tail k hk => ?_⟩
  replace semi {j} (l : j ≤ D) := (φ.seminorm_mono l).trans semi
  have X2 : 2 ≤ X := by linarith
  have lt := V.zero_lt.trans_le hk.1
  have k0 := (V.nonneg 0).trans_lt lt
  have η0 := (exp_pos _).trans_le hη
  have XY : X ≤ X ^ L + X := le_add_of_nonneg_left (by positivity)
  obtain ⟨H, cvx, min⟩ := min N hX NX hη V.fits V.nonneg (semi (by omega))
    (fun x l => (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by simp) (by omega)) (V.nonneg x)).trans (tail x l)) lt (hk.2.trans X2)
  choose y mod M using min
  replace mod (p) := (mod p).of_le (R' := X ^ L + X) (M p).mem le_rfl (by positivity) (by linarith)
  refine ⟨H, cvx, fun p => ?_, fun {p} s m => ?_, fun {p s t} sr ht cen => ?_⟩ <;> have hh := majorant_pos p <;> have hz : 0 ≤ z p := (chain p).z_nonneg
  · grw [norm_eq_abs, (M p).abs_le (E p) X2 XY NX (mod p) V.fits ⟨by linarith, by linarith [V.nonneg 0, hk.2]⟩ (by positivity), semi (by omega), z, (E p).z_le,
      ← p₁ X X2]
    linarith [show 0 ≤ (3 * X ^ L * (1 + K * η) + ((X ^ L + X) ^ K * X * (K + 1) + 2 * ((X ^ L + X) ^ K + K + 1)) * η) * majorant p by positivity]
  · refine ((M p).hasTotal s V.fits V.nonneg lt (by positivity) fun t ht l => V.moderate s m ht (l.trans_le hk.2)).imp fun T h => ⟨h.1, ?_⟩
    grw [h.2, hk.2, s, ← p₂ X X2]
    linarith
  obtain ⟨A⟩ : Nonempty (Atoms (chain p) N) := inferInstance
  have hs := Tube.stay_nonneg N (big s ^ C) (chain p)
  have pos := mul_pos η0 hh
  obtain ⟨mem, mod⟩ : max (y p) t ∈ (chain p).times N.mod ∧ Moderate (X ^ L + X) ((chain p).ball N (max (y p) t)) := by
    obtain e | e := max_choice (y p) t <;> rw [e]
    exacts [⟨(M p).mem, mod p⟩, ⟨ht, cen.moderate.of_le ht le_rfl cen.pos (by linarith [V.le])⟩]
  have θ {u} (l : u ≤ max (y p) t) := A.theta_le (NX.trans XY) ((chain p).isLowerSet_times _ l mem) (mod.of_le mem l (by positivity) le_rfl) V.nonneg
  refine (abs_sub_le_of_slopes (θ := fun u => A.theta φ u - k) (e' := 2 * (X ^ L + X) ^ K * X * z p)
    (D := X * z p + stay N (big s ^ C) (chain p) + η * majorant p)
    (J := X * 2 ^ (n + n + 2) * ((X ^ L + X) ^ n * (2 * (2 * (X ^ L + X) + 1) ^ (n + n))) + 2) (by positivity) (by positivity)
    ((M p).late t ht (cen.moderate.of_le ht le_rfl cen.pos (sr.trans V.le))) (M p).le (M p).ge (fun u hu v hv => ?_) (fun u l => ?_)
    (fun u l h => by linarith [V.early A sr cen ht l (by linarith [hk.1]), show 0 ≤ X * z p by positivity])
    fun u l h => (V.late A sr cen ((chain p).isLowerSet_times _ l (M p).mem) ((spread_mono _ l).trans (M p).spread_le) (θ (le_max_of_le_left l)).1
      (by linarith [hk.2])).trans_lt (lt_add_of_pos_right _ pos)).trans ?_
  · have := (E p).le_before A (X2.trans XY) (NX.trans XY) mem mod V.fits V.nonneg hu hv
    grw [semi (by omega)] at this
    linarith
  · grw [abs_sub, (θ (le_max_of_le_right l)).2, semi (by omega), abs_of_pos k0, hk.2]
  obtain ⟨W, e⟩ : ∃ W, z p + stay N (big s ^ C) (chain p) + η * majorant p = W := ⟨_, rfl⟩
  have W0 : 0 ≤ W := by linarith
  have w₁ : z p + η * majorant p ≤ W := by linarith
  have w₂ : X * z p + stay N (big s ^ C) (chain p) + η * majorant p ≤ X * W := by rw [← e]; nlinarith only [X2, hs, pos]
  grw [e, w₂, w₁, show z p ≤ W by linarith, ← p₃ X X2]
  exact le_of_eq (by ring)

end Grand.Entry
