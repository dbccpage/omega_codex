import Gln.GaussianModel.AllRanks.Chart.Divisors
import Gln.GaussianModel.AllRanks.Chart.Multiplier

noncomputable section

namespace Grand

open MeasureTheory Tube Limit AtomicBall
open Entry (IsBump isBump_round)
open HodgeSignConclusion (Pol)
open scoped SchwartzMap

variable {n M : ℕ} [NeZero M] {c : Chain n} {R S t : ℝ} {k k' : ℤ} {P ι : Type} [Places n P]

namespace Tube

theorem zeroMass_add_smul {N : Window} (B : AtomicBall n N) (φ β : 𝓢(Euc (Fin n), ℝ)) (a : ℝ) : B.zeroMass ⇑(φ + a • β) = B.zeroMass φ + a * B.zeroMass β :=
  (integral_add (φ.toBoundedContinuousFunction.integrable _) ((β.toBoundedContinuousFunction.integrable _).const_mul a)).trans (congrArg _ (integral_const_mul ..))

variable (n) in
theorem exists_narrow_le : ∃ (l C : ℕ) (D : ℝ), ∀ {M} [NeZero M] {R A : ℝ} {c : Chain n} {w : ℝ → ℝ} {β} (φ : 𝓢(Euc (Fin n), ℝ)), IsBump (2 * R ^ 2)⁻¹ β →
    (Window.sym M).size ≤ R → (∀ t, |w t| ≤ A) → (∀ t, w t ≠ 0 → (c.ball (.sym M) t).Spaced R) →
    |∫ t, w t * (φ 0 * (c.ball (.sym M) t).mass (Test.cell β 0 M) - (c.ball (.sym M) t).zeroMass φ)| ≤
      A * (2 * |φ 0| * big R ^ C + 4 * D * Schwartz.size l (φ + -φ 0 • β)) * c.z := by
  obtain ⟨l, D, D0, h⟩ := HodgeSignConclusion.zeroMass_le n
  obtain ⟨C, hC⟩ := HodgeSignConclusion.narrow_le n
  refine ⟨l, C, D, fun {M _ R A c w β} φ b le a sp => ?_⟩
  have A0 := (abs_nonneg _).trans (a 0)
  have y := big_pos R
  have k {t a} (z : w t ≠ 0) (e : a ≤ 0) :
      |((c.ball (.sym M) t).move a).mass (Test.cell β 0 M) - ((c.ball (.sym M) t).move a).zeroMass β| ≤ big R ^ C * Real.exp a := by
    refine (hC (sp t z) le e (fun u => (abs_of_nonneg (b.nonneg u)).trans_le (b.le_one u)) fun u z => ?_).trans (by grw [bellMass_le_one]; simp)
    linarith [mul_inv 2 (R ^ 2) ▸ lt_of_not_ge (mt b.support z)]
  rcases c.z_nonneg.eq_or_lt' with s | s
  · rw [s, mul_zero, abs_nonpos_iff]
    refine integral_eq_zero_of_ae (.of_forall fun t => mul_eq_zero.2 (or_iff_not_imp_left.2 fun z => ?_))
    have := ge_of_tendsto (Real.tendsto_exp_atBot.const_mul _) ((Filter.eventually_le_atBot 0).mono fun a e => (isSharp_of_z s (.sym M) t).move_eq a ▸ k z e)
    rw [mul_zero, abs_nonpos_iff, sub_eq_zero] at this
    simp [this, zeroMass_sharp (isSharp_of_z s ..), b.zero]
  obtain ⟨τ, u⟩ := exists_peak (f := fun t => w t * ((c.ball (.sym M) t).mass (Test.cell β 0 M) - (c.ball (.sym M) t).zeroMass β)) (K := A * big R ^ C) s
    (by positivity) fun t t₀ e z => by
      rw [mul_assoc, ball_eq_move s _ t₀ t]
      exact norm_mul_le_of_le (α := ℝ) (a t) (k (left_ne_zero_of_mul z) (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 e) s.le))
  have v (t) : |(c.ball (.sym M) t).zeroMass ⇑(φ + -φ 0 • β)| ≤ D * Schwartz.size l (φ + -φ 0 • β) * HodgeSignConclusion.twoSidedDecay c t := by
    have h := h (c.ball (.sym M) t) (φ + -φ 0 • β)
    rw [HodgeSignConclusion.sqrt_trace, show (φ + -φ 0 • β) 0 = 0 by simp [b.zero], sub_zero] at h
    exact (le_total 1 (Entry.spread c t)).elim (HodgeSignConclusion.abs_le_of_sqrt_one_add_spread_mul_le h.1) fun e => h.2.trans
      (mul_le_mul_of_nonneg_left (by simpa using HodgeSignConclusion.spread_le_sq_mul_of_spread_le le_rfl e) (mul_nonneg D0.le (Schwartz.size_nonneg ..)))
  obtain ⟨i, e⟩ := ((Entry.hasTotal_peak s τ).mul (|φ 0| * (A * big R ^ C))).add
    ((Entry.hasTotal_integral (HodgeSignConclusion.integral_twoSidedDecay c).1).mul (A * (D * Schwartz.size l (φ + -φ 0 • β))))
  refine (norm_integral_le_of_norm_le (G := ℝ) i (.of_forall fun t => ?_)).trans_eq (by rw [e, (HodgeSignConclusion.integral_twoSidedDecay c).2]; ring)
  convert norm_sub_le_of_le (norm_mul_le_of_le (le_refl |φ 0|) (u t)) (norm_mul_le_of_le (α := ℝ) (a t) (v t)) using 1
  · rw [zeroMass_add_smul]; congr 1; ring
  · ring

theorem spaced_flip (M) [NeZero M] (c : Chain n) :
    ∀ᵐ t, t ∈ c.fullTimes M → ∀ R, (c.ball (.sym M) t).ShapeLE R → (c.mirror.ball (.sym M) (c.flip M t)).Spaced R := by
  rcases c.z_nonneg.eq_or_lt' with s | s
  · exact (HodgeSignConclusion.points_flip M s).mono fun t e m R h => (HodgeSignConclusion.minima_dual (isSharp_of_z s ..) (HodgeSignConclusion.isSharp_flip s m) (e m) h).1
  · exact .of_forall fun t _ R h => (HodgeSignConclusion.shapeLE_flip_of_pos s h).spaced

theorem cut_of_le {N : Window} (l : (11 / 10 : ℝ) ^ k.natAbs ≤ R) : HodgeSignConclusion.Cut (2 * R) (exactCut (n := n) N k 0) :=
  (HodgeSignConclusion.cut_exact n N k).mono (by rw [_root_.zpow_neg]; gcongr; exact (max_le_iff.2 (zpow_le_abs k)).trans l)

variable (n) in
theorem exists_mirror_cut : ∃ J, Pol J ∧ (∀ R, 2 ≤ J R) ∧ ∀ {M} [NeZero M] {R : ℝ} {k : ℤ} {c : Chain n}, (Window.sym M).size ≤ R → (11 / 10 : ℝ) ^ k.natAbs ≤ R →
    c ∈ OmegaStar (.sym M) R → HodgeSignConclusion.Cut (J R) (exactCut (n := n) (.sym M) (-k) 0) ∧ (Window.sym M).size ≤ J R ∧ c.mirror ∈ OmegaStar (.sym M) (J R) ∧
      ∀ t ∈ c.mirror.times M, exactCut (.sym M) (-k) 0 (c.mirror.ball _ t) ≠ 0 → (c.mirror.ball (.sym M) t).Spaced (J R) := by
  obtain ⟨J, a, h⟩ := HodgeSignConclusion.omegaStar_mirror n
  obtain ⟨J', b, l, h'⟩ := HodgeSignConclusion.shapeLE_of_cut n
  refine ⟨_, b.app (a.max ((Bounded.const 2).mul .self)).big, fun R => (two_le_big _).trans (l _), fun {M _ R k c} s e m => ?_⟩
  obtain ⟨u, v⟩ := max_le_iff.1 (le_big (max (J R) (2 * R)))
  have cut := (cut_of_le (n := n) (N := .sym M) (k := -k) (by simpa using e)).mono v
  have w := (s.trans (le_mul_of_one_le_left ((Nat.cast_nonneg _).trans s) one_le_two)).trans v
  obtain ⟨τ, m, sh⟩ := OmegaStar_mono u (h s m)
  exact ⟨cut.mono (l _), w.trans (l _), ⟨τ, m, sh.mono (l _)⟩, fun t e z => (le_total t τ).elim
    (fun o => ((precedes m o).spaced (big_pos _).le sh.spaced).mono (l _)) fun o => (h' cut w sh e o z).spaced⟩

variable (n) in
theorem hodge'_narrow : ∃ J J', Pol J ∧ Pol J' ∧ ∀ {M} [NeZero M] {R K : ℝ} {k : ℤ} {c : Chain n} {β : 𝓢(Euc (Fin n), ℝ)}, (Window.sym M).size ≤ R →
    (11 / 10 : ℝ) ^ k.natAbs ≤ R → c ∈ OmegaStar (.sym M) R → (∀ u, |β u| ≤ K) → (∀ u, β u ≠ 0 → J R * ‖u‖ ≤ 1) →
    |c.G (Test.cell β 0 M).mirror - half (exactCut (.sym M) k 0) (Test.cell β 0 M).mirror c - hodge' (.sym M) k β c| ≤ J' R * K * min c.mirror.z c.z := by
  obtain ⟨I, a, -, h⟩ := exists_mirror_cut n
  obtain ⟨J, J', b, b', h'⟩ := HodgeSignConclusion.half_sub_hodge n
  refine ⟨_, _, b.app a, b'.app a, fun {M _ R K k c β} s e m u v => ?_⟩
  have := h' (h s e m).1 (h s e m).2.1 (h s e m).2.2.1 u v
  rwa [HodgeSignConclusion.half_mirror (inTube_of_mem m) _ (Test.level_cell_dvd _ (zero_mem _) dvd_rfl), neg_neg, Chain.mirror_mirror] at this

theorem hodge'_sharp (m : c.InTube) (s : c.z = 0) (N k) (φ : Euc (Fin n) → ℝ) {β : Euc (Fin n) → ℝ} (o : β 0 = 1) : hodge' N k φ c = φ 0 * hodge' N k β c := by
  simp only [hodge', hodge, ← total_mul]
  exact total_congr (by simp [zeroMass_sharp isSharp_zero, o, mul_comm]) fun t _ => by
    simp [zeroMass_sharp (isSharp_of_z ((c.mirror_z_eq_zero m).2 s) N t), o, mul_comm]

theorem hodge'_sub {p : P} (m : (chain p).InTube) (k k') (φ : 𝓢(Euc (Fin n), ℝ)) : hodge' (.sym M) k φ (chain p) - hodge' (.sym M) k' φ (chain p) =
    (chain p).total (.sym M) fun B => (exactCut _ k' 0 B - exactCut _ k 0 B) * B.dualMass φ := by
  have v (k) := converges_exact_hodge (p := mirrored p) (by simpa) (.sym M) k 0 φ
  rw [chain_mirrored] at v
  rw [hodge', hodge', ← hodge_sub_cut (v _) (v _), hodge, HodgeSignConclusion.total_full (fun B r => by simp only [exactCut_of_rank r, sub_self, zero_mul]),
    HodgeSignConclusion.total_full (fun B r => by simp only [exactCut_of_rank r, sub_self, zero_mul]), Chain.integral_fullTimes]
  refine setIntegral_congr_ae HodgeSignConclusion.isOpen_fullTimes.measurableSet ((HodgeSignConclusion.density_flip M (chain p)).mono fun t e m => ?_)
  simp only [exactCut_zero, e m, stepAt_inv (density_pos (HodgeSignConclusion.rank_of_full m)), dualMass_flip m]; ring

theorem InReach.hodge'_step {p : P} (h : InReach n (.sym M) R k 0) (h' : InReach n (.sym M) R k' 0) (three : 3 ≤ (Window.sym M).size)
    (m : chain p ∈ Omega (.sym M) (reach n (.sym M) R)) (l : coverHeight n (.sym M) R ≤ S) (φ : 𝓢(Euc (Fin n), ℝ)) :
    hodge' (.sym M) k φ (chain p) - hodge' (.sym M) k' φ (chain p) = ∑ i ∈ indices n (.sym M) S,
      (Chart.of three i).weightedDivisor (fun x => exactCut _ k' 0 (i.2.1.ball x) - exactCut _ k 0 (i.2.1.ball x)) (·.dualMass φ) (chain p) := by
  rw [hodge'_sub (inTube_of_mem (Omega_subset m)), h.total_step h' three m l]
  · exact Finset.sum_congr rfl fun i _ => by simpa only [Chart.step, mul_assoc] using! ((Chart.of three i).E_ball (fun B => (exactCut _ k' 0 B - exactCut _ k 0 B) * B.dualMass φ) _).symm
  intro i
  generalize Chart.of three i = U
  have s (k) := (smooth_exactCut (R := id) (b := fun _ => U.box) (k := fun _ => k) (a := fun _ => 0) (.const _) (.const _) (.const _) (.const _) fun _ => U.datum).continuousOn 0
  have o := ((chain p).isOpen_times M).measurableSet
  simp only [Ample.Converges, Chart.step, exactCut_origin (chain p).dim_ne_zero, sub_self, mul_zero, zero_mul, Set.indicator_zero, sub_zero]
  refine (((U.bears_dualMass φ).integrableOn ((s k').sub (s k)) (chain p)).congr_fun (fun t e => congrArg (· * _) ?_) o).integrable_indicator o
  simpa only [one_mul, mul_one] using! U.ω_mul_ball e 1 fun B => exactCut _ k' 0 B - exactCut _ k 0 B

end Tube

variable {R r : ι → ℝ} {M : ι → ℕ} [∀ i, NeZero (M i)] {φ : ι → 𝓢(Euc (Fin n), ℝ)}

namespace Tube

theorem bounded_round (h : Bounded R r) (o : ∀ i, 1 ≤ r i) (l) : Bounded R fun i => Schwartz.size l (Entry.round (Euc (Fin n)) (r i)⁻¹) := by
  refine ((((Bounded.const (1 + 1)).mul ((Bounded.const 1).add h)).pow l).mul (.const (Schwartz.size l (Entry.round (Euc (Fin n)) 1)))).of_nonneg
    (fun _ => Schwartz.size_nonneg ..) fun i => ?_
  have p := o i
  have := Schwartz.size_nonneg l (Entry.round (Euc (Fin n)) 1)
  grw [Entry.size_stretch_le (w := (r i)⁻¹) (a := 0) (by positivity) (fun u => by rw [sub_zero, Entry.round_apply (by positivity)]), inv_inv, norm_zero, add_zero,
    inv_le_one_of_one_le₀ p]

theorem bounded_mirror_cell (hM : Bounded R fun i => (M i : ℝ)) (h : ∀ l, Bounded R fun i => Schwartz.size l (φ i)) (k) :
    Bounded R fun i => (Test.cell (φ i) 0 (M i)).mirror.seminorm k := by
  obtain ⟨l, C, o, g⟩ := Test.gauge_mirror_le (Fin n) k
  refine ((Bounded.const C).mul ((hM.pow l).mul (h l))).of_nonneg (fun _ => Test.seminorm_nonneg ..) fun i => ?_
  grw [Test.seminorm_le_gauge, g, Test.gauge_le (Test.level_cell_dvd _ (zero_mem _) dvd_rfl) (NeZero.ne _) (Test.seminorm_cell_le ..)]

theorem fits_mirror_cell (M : ℕ) [NeZero M] (φ : 𝓢(Euc (Fin n), ℝ)) : (Window.sym M).Fits (Test.cell φ 0 M).mirror :=
  fits_sym ((Test.level_mirror_dvd _).trans (Test.level_cell_dvd _ (zero_mem _) dvd_rfl))

theorem bounded_value (h : ∀ l, Bounded R fun i => Schwartz.size l (φ i)) : Bounded R fun i => φ i 0 :=
  (h 0).of_le fun i => by simpa using Schwartz.apply_le_size (φ i) 0 0

theorem bounded_rest {β : ι → 𝓢(Euc (Fin n), ℝ)} (h : ∀ l, Bounded R fun i => Schwartz.size l (φ i)) (b : ∀ l, Bounded R fun i => Schwartz.size l (β i)) (l) :
    Bounded R fun i => Schwartz.size l (φ i + -φ i 0 • β i) :=
  ((h l).add ((bounded_value h).neg.norm.mul (b l))).of_nonneg (fun _ => Schwartz.size_nonneg ..) fun i => by grw [Schwartz.size_add_le, Schwartz.size_smul]

theorem HasRapidDecayBound.uniform {I : Type} {e : I → ι × ℕ} {M : I → ℕ} {S : I → Set P} {u}
    (h : HasRapidDecayBound (fun q => big (R (e q).1) * big (e q).2) (fun q => big (e q).2) (fun q => Test.cell (φ (e q).1) 0 (M q)) S u)
    (hφ : ∀ l, Bounded R fun i => Schwartz.size l (φ i)) (K : ℕ) : ∃ b : ι → ℝ, Bounded R b ∧ (∀ i, 0 ≤ b i) ∧
      ∀ q, ∀ p ∈ S q, big (e q).2 ^ K * |u q p| ≤ b (e q).1 * majorant p := by
  obtain ⟨C, h⟩ := h
  obtain ⟨l, A, o, h⟩ := h (C + K)
  refine ⟨_, ((Bounded.const A).mul (Bounded.self.big.pow C)).mul (hφ l), fun i => mul_nonneg (mul_pos o (pow_pos (big_pos _) C)).le (Schwartz.size_nonneg ..),
    fun q p m => le_of_mul_le_mul_left ?_ (pow_pos (big_pos (e q).2) C)⟩
  have a := two_le_big (R (e q).1)
  have b := two_le_big (e q).2
  have c := majorant_pos p
  have := h q p m
  rw [big_eq (r := _ * _) (by nlinarith), pow_add, mul_assoc] at this
  grw [this, Test.seminorm_cell_le]; apply le_of_eq; ring

theorem exists_levels (hM : Bounded R fun i => (M i : ℝ)) (hr : Bounded R r) : ∃ (L : ι × ℕ → ℕ) (_ : ∀ x, NeZero (L x)),
    (Bounded (fun x : ι × ℕ => big (R x.1) * big x.2) fun x => (L x : ℝ)) ∧ ∀ x, M x.1 ∣ L x ∧ r x.1 * big x.2 ≤ L x ^ 2 := by
  refine ⟨fun x => M x.1 * (⌈r x.1 * big x.2⌉₊ + 1), inferInstance, ?_, fun x => ⟨dvd_mul_right .., ?_⟩⟩
  · push_cast
    exact ((hM.comp _).trans Multiplier.bounded_fst).mul ((((hr.comp _).trans Multiplier.bounded_fst).mul Multiplier.bounded_snd.big).ceil.add (.const 1))
  · rw [← Nat.cast_pow, ← Nat.ceil_le]
    exact (Nat.le_succ _).trans ((Nat.le_mul_of_pos_left _ (NeZero.pos _)).trans (Nat.le_self_pow two_ne_zero _))

variable (P) in
theorem multiplier_hodge' {k : ι → ℤ} (hM : Bounded R fun i => (M i : ℝ)) (hk : Bounded R fun i => (11 / 10 : ℝ) ^ (k i).natAbs) (hr : Bounded R r)
    (hφ : ∀ l, Bounded R fun i => Schwartz.size l (φ i)) :
    Multiplier R (fun i => {p : P | chain p ∈ Omega (.sym (M i)) (r i)}) fun i p => hodge' (.sym (M i)) (k i) (φ i) (chain p) := by
  obtain ⟨s, hs, le⟩ : ∃ s : ι → ℝ, Bounded R s ∧ ∀ i, r i ≤ s i ∧ (Window.sym (M i)).size ≤ s i ∧ (11 / 10 : ℝ) ^ (k i).natAbs ≤ s i :=
    ⟨_, hr.max ((bounded_sym hM).max hk), fun i => by simp only [le_max_iff, le_refl, true_or, or_true, and_self]⟩
  obtain ⟨J, J', a, a', h₁⟩ := hodge'_narrow n
  obtain ⟨l, C, h₂⟩ := HodgeSignConclusion.hodge_sub_le n
  obtain ⟨I, b, two, h₃⟩ := exists_mirror_cut n
  obtain ⟨L, _, hL, large⟩ := exists_levels hM (b.app hs)
  have star {i c} (m : c ∈ Omega (n := n) (.sym (M i)) (r i)) := Omega_subset (Omega_mono (le i).1 m)
  have up {f : ι → ℝ} (h : Bounded R f) : Bounded (fun x : ι × ℕ => big (R x.1) * big x.2) fun x => f x.1 := (h.comp _).trans Multiplier.bounded_fst
  have B {κ : Type} {X : κ → ℝ} (e : κ → ι) {L : κ → ℕ} [∀ i, NeZero (L i)] {φ : κ → 𝓢(Euc (Fin n), ℝ)} (x : Bounded X fun q => R (e q)) (hL : Bounded X fun i => (L i : ℝ))
      (hφ : ∀ l, Bounded X fun i => Schwartz.size l (φ i)) :=
    (boundedTame_G (P := P) (φ := fun i => (Test.cell (φ i) 0 (L i)).mirror) (((hL.pow (order P)).mul (bounded_mirror_cell hL hφ (order P))).of_nonneg
      (fun _ => Test.gauge_nonneg ..) fun _ => Test.gauge_le ((Test.level_mirror_dvd _).trans (Test.level_cell_dvd _ (zero_mem _) dvd_rfl)) (NeZero.ne _) le_rfl)).multiplier.sub
      (multiplier_half P (a := fun _ => 0) (bounded_sym hL) (((bounded_sym hM).comp e).trans x) ((hr.comp e).trans x) ((hk.comp e).trans x) (.const _)
        (fun i => fits_mirror_cell (L i) (φ i)) (bounded_mirror_cell hL hφ))
  have β := bounded_round (n := n) (a.app hs).big fun _ => one_le_big _
  obtain ⟨o, ho, sub⟩ := exists_omega_level n (bounded_sym hL) (up (bounded_sym hM)) (up hr)
  have F := fades_half (P := Mirrored P) (ψ := fun x => Test.cell (φ x.1) 0 (L x)) (k := fun x => -k x.1)
    (S := fun x => {p | 0 < (chain p).z ∧ (chain p).mirror ∈ Omega (.sym (M x.1)) (r x.1)}) hL (by simpa using up hk) (ho.max (up (b.app hs)))
    (fun _ => Test.level_cell_dvd _ (zero_mem _) dvd_rfl) (fun x => two_le_big x.2) (fun x p m => .inr (Omega_mono (le_max_left ..) (sub x m.2))) fun x p ⟨z, m⟩ t _ w => by
      have u := (h₃ (le _).2.1 (le _).2.2 (star m)).2.2.2
      rw [Chain.mirror_mirror] at u
      have v : ((chain p).ball (.sym (L x)) t).Spaced (I (s x.1)) := by
        obtain ⟨j, b, e⟩ := (chain p).exists_isBlurred z
        simpa only [e.ball_eq, spaced_ball, BlurredBall.frame] using u t (mem_times_of_pos z ..) ((exactCut_level z ..).trans_ne w)
      exact ⟨v.mono (le_max_right ..), misses_cell z v (two_pos.trans_le (two _)) (large x).2 _⟩
  refine .glue ((B id .self hM β).mul (bounded_value hφ))
    ((tame_z' (P := P)).bounded.mul (((bounded_value hφ).abs.mul (a'.app hs).abs).add (((Bounded.const C).mul (bounded_rest hφ β l)).mul (.const 4))))
    (fun i p m => ?_) (B Prod.fst (up .self) hL fun l => up (hφ l)) fun K => (F.uniform (e := id) hφ K).elim fun b ⟨u, _, v⟩ =>
      ⟨_, u, fun i m p e z => ?_⟩
  · have b := isBump_round (E := Euc (Fin n)) (inv_pos.2 (big_pos (J (s i))))
    have u := h₁ (le i).2.1 (le i).2.2 (star m) (fun u => (abs_of_nonneg (b.nonneg u)).trans_le (b.le_one u)) fun u z =>
      (mul_le_mul (le_big _) (le_of_not_ge (mt b.support z)) (norm_nonneg _) (big_pos _).le).trans mul_inv_le_one
    replace u := u.trans (mul_le_mul ((mul_one _).trans_le (le_abs_self _)) (min_le_left ..) (le_min (Chain.z_nonneg _) (Chain.z_nonneg _)) (abs_nonneg _))
    have v := h₂ (HodgeSignConclusion.cut_exact n (.sym (M i)) (-k i)) (inTube_of_mem (h₃ (le i).2.1 (le i).2.2 (star m)).2.2.1) (φ i) _ b.zero
    exact le_of_eq_of_le (congrArg abs (by simp only [hodge', id]; ring))
      ((norm_sub_le_of_le (E := ℝ) (norm_mul_le_of_le (a₁ := φ i 0) (le_refl |φ i 0|) u) v).trans_eq (by ring))
  replace z : 0 < (chain p).mirror.z := (Chain.z_nonneg _).lt_of_ne' (right_ne_zero_of_mul z)
  have := v (i, m) (mirrored p) ⟨z, e⟩
  rwa [chain_mirrored, HodgeSignConclusion.half_mirror (HodgeSignConclusion.inTube_of_omega e) _ (Test.level_cell_dvd _ (zero_mem _) dvd_rfl), neg_neg, slice_cell_zero,
    hodge_level z (.sym (M i))] at this

end Tube

namespace Chart.IsBounded

variable (P) {U : ∀ i, Chart n (.sym (M i))} {F : ι → Coord n → ℝ} (h : IsBounded R U) (s : Smooth R (fun i => (U i).box) F)

include h s

theorem boundedTame_weightedDivisor_mass {ψ : ι → Test (Fin n) ℝ} (f : ∀ i, (Window.sym (M i)).Fits (ψ i)) (b : ∀ l, Bounded R fun i => (ψ i).seminorm l) :
    BoundedTame R fun i (p : P) => (U i).weightedDivisor (F i) (·.mass (ψ i)) (chain p) :=
  ((h.exceptional s).basic.bounded_half P f b).congr fun _ _ => total_weight_mul ..

variable (hφ : ∀ l, Bounded R fun i => Schwartz.size l (φ i))

include hφ

theorem tame_zero : BoundedTame R fun i (p : P) => (U i).weightedDivisor (F i) (·.zeroMass (φ i)) (chain p) :=
  ((h.exceptional s).basic.bounded_hodge P hφ).congr fun _ _ => total_weight_mul ..

theorem exists_narrow : ∃ (β : ι → 𝓢(Euc (Fin n), ℝ)) (b : ι → ℝ), (∀ l, Bounded R fun i => Schwartz.size l (β i)) ∧ Bounded R b ∧ ∀ i c,
    |φ i 0 * (U i).weightedDivisor (F i) (·.mass (Test.cell (β i) 0 (M i)).mirror) c - (U i).weightedDivisor (F i) (·.dualMass (φ i)) c| ≤ b i * c.mirror.z := by
  classical
  obtain ⟨r, hr, le⟩ : ∃ r : ι → ℝ, Bounded R r ∧ ∀ i, 2 * (U i).height ≤ r i ∧ (Window.sym (M i)).size ≤ r i :=
    ⟨_, ((Bounded.const 2).mul h.height).max h.size, fun _ => max_le_iff.1 le_rfl⟩
  obtain ⟨l, C, D, k⟩ := exists_narrow_le n
  obtain ⟨A, a, ha⟩ := exists_weight_le h.exceptional_ω.weight
  obtain ⟨B, b, hb⟩ := s.exists_le
  have o (i) : 1 ≤ 2 * r i ^ 2 := by nlinarith [(le i).1, (U i).box.one_le]
  have β := bounded_round (n := n) ((Bounded.const 2).mul (hr.pow 2)) o
  refine ⟨_, _, β, (a.mul b).mul ((((Bounded.const 2).mul (bounded_value hφ).abs).mul (hr.big.pow C)).add ((Bounded.const (4 * D)).mul (bounded_rest hφ β l))), fun i c => ?_⟩
  let w (t) := (U i).ω (c.ball _ t) * F i ((U i).coords (c.ball _ t))
  have H {t} (z : w t ≠ 0) := ((U i).box.heightLE_of_sum (left_ne_zero_of_mul z)).shapeLE.mono (le i).1
  refine le_of_eq_of_le (congrArg abs ?_) (k (c := c.mirror)
    (w := (c.mirror.fullTimes (M i)).indicator ({t | (c.mirror.ball (.sym (M i)) t).Spaced (r i)}.indicator fun t => w (c.mirror.flip (M i) t))) (φ i)
    (isBump_round (inv_pos.2 (one_pos.trans_le (o i)))) (le i).2
    (fun t => (norm_indicator_le_norm_self (E := ℝ) ..).trans ((norm_indicator_le_norm_self ..).trans (norm_mul_le_of_le (ha i _) (hb i _ (coords_mem ..)))))
    fun t z => Set.mem_of_indicator_ne_zero (Set.indicator_apply_ne_zero.1 z).2)
  rw [← (bears_mass _ (fits_mirror_cell ..)).weightedDivisor_sub (bears_dualMass _ _) (s.continuousOn i), weightedDivisor_eq_integral,
    setIntegral_eq_of_subset_of_ae_sdiff_eq_zero (s := c.fullTimes (M i)) (c.isOpen_times _).nullMeasurableSet (fun _ => And.left)
      ((HodgeSignConclusion.ae_full (M i) c).mono fun t f m => mul_eq_zero_of_left (by_contra fun z => m.2 (f m.1 (H z).rank_eq)) _)]
  conv_rhs => rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := c.mirror.fullTimes (M i)) fun t m => by rw [Set.indicator_of_notMem m, zero_mul], c.integral_fullTimes]
  refine setIntegral_congr_ae HodgeSignConclusion.isOpen_fullTimes.measurableSet ?_
  filter_upwards [c.mass_flip (M i), spaced_flip (M i) c] with t u v m
  rw [Set.indicator_of_mem (c.flip_mem _ m), Set.indicator_apply_eq_self.2 fun z => by rw [c.flip_flip _ m]; exact by_contra fun e => z (v m _ (H e)), c.flip_flip _ m,
    ← c.mass_eq_ball (.sym (M i)) m.1 (fits_mirror_cell ..), u m, dualMass_flip m,
    c.mirror.mass_eq_ball (.sym (M i)) (c.flip_mem _ m).1 (fits_sym (Test.level_cell_dvd _ (zero_mem _) dvd_rfl))]
  ring

theorem tame_dual : BoundedTame R fun i (p : P) => (U i).weightedDivisor (F i) (·.dualMass (φ i)) (chain p) := by
  have hM := bounded_of_sym h.size
  obtain ⟨β, b, hβ, hb, near⟩ := h.exists_narrow s hφ
  obtain ⟨L, _, hL, large⟩ := exists_levels hM (h.height.mul (.const 2))
  let I := Σ x : ι × ℕ, (U x.1).sheets (.sym (L x))
  have up {f : ι → ℝ} (h : Bounded R f) : Bounded (fun q : I => big (R q.1.1) * big q.1.2) fun q => f q.1.1 := ((h.comp _).trans Multiplier.bounded_fst).comp Sigma.fst
  have sh (q : I) := mem_sheets.1 q.2.2
  have h' := (h.reindex _ (up .self)).sheet ((bounded_sym hL).comp Sigma.fst) sh
  have s' : Smooth (fun q : I => big (R q.1.1) * big q.1.2) (fun q => q.2.1.box) fun q => F q.1.1 := funext (fun q => (sh q).box) ▸ s.reindex _ (up .self)
  have t := h'.boundedTame_weightedDivisor_mass P s' (fun q => fits_mirror_cell _ (φ q.1.1)) (bounded_mirror_cell (hL.comp Sigma.fst) fun l => up (hφ l))
  have f := h'.fades_weightedDivisor_sub_dualMass P s' (fun q => (sh q).clean) (fun q => big_pos q.1.2) (fun q => Test.level_cell_dvd (φ q.1.1) (zero_mem _) dvd_rfl)
    fun q => dualMisses_cell (by rw [(sh q).height, ← mul_assoc]; exact (large _).2) _
  suffices Multiplier R (fun _ => .univ) fun i (p : P) => (U i).weightedDivisor (F i) (·.dualMass (φ i)) (chain p) from this.elim fun _ e => e.1.congr fun i p => e.2 i p trivial
  refine .glue ((h.boundedTame_weightedDivisor_mass P s (fun _ => fits_mirror_cell ..) (bounded_mirror_cell hM hβ)).mul (bounded_value hφ)).multiplier (tame_z'.bounded.mul hb) (fun i p _ => near i _)
    (BoundedTame.sum_finset (s := fun x => (U x.1).sheets (.sym (L x))) (u := fun x V p => V.weightedDivisor (F x.1) (·.mass (Test.cell (φ x.1) 0 (L x)).mirror) (chain p))
      (((bounded_sym hL).pow (n * n)).of_nonneg (fun _ => by positivity) fun _ => by exact_mod_cast card_sheets ..) t).multiplier
    fun K => (f.uniform (e := Sigma.fst) hφ K).imp fun b ⟨u, o, v⟩ => ⟨u, fun i m p _ z => ?_⟩
  by_cases e : chain p ∈ (U i).patch
  · replace z := (chain p).z_nonneg.lt_of_ne' (mt ((chain p).mirror_z_eq_zero (inTube e)).2 (right_ne_zero_of_mul z))
    obtain ⟨V, a, b⟩ := exists_sheet (divides_sym (large (i, m)).1) e z
    rw [Finset.sum_eq_single_of_mem V (mem_sheets.2 a) fun V' a' w => V'.E_of_notMem (fun b' => w ((mem_sheets.1 a').unique a z b' b)) _]
    simpa only [weightedDivisor, a.dualMass, a.E_eq b z, slice_cell_zero] using v ⟨(i, m), V, mem_sheets.2 a⟩ p trivial
  rw [Finset.sum_eq_zero fun V a => V.E_of_notMem (fun b => e ((mem_sheets.1 a).patch_subset b)) _, weightedDivisor, E_of_notMem _ e]
  simpa using mul_nonneg (o i) (majorant_pos p).le

end Chart.IsBounded

end Grand
