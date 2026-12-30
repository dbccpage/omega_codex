import Gln.GaussianModel.AllRanks.Ample.Labels
noncomputable section
namespace Grand.Ample.Inner
open Limit MeasureTheory Set

section
variable {f : ℝ → ℝ} {a b c η : ℝ}
theorem intervalIntegrable_of_le (l : a ≤ b) (hf : Measurable f) (h : ∀ r ∈ Ioo a b, |f r - c| ≤ η) : IntervalIntegrable f volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le l).2 <| Measure.integrableOn_of_bounded (M := η + |c|) (by simp) hf.aestronglyMeasurable <|
    ae_restrict_of_forall_mem measurableSet_Ioo fun r m => sub_le_iff_le_add.1 ((abs_sub_abs_le_abs_sub _ _).trans (h r m))

theorem abs_integral_le (l : a ≤ b) (h : ∀ r ∈ Ioo a b, |f r| ≤ η) : |∫ r in a..b, f r| ≤ η * (b - a) := by
  rw [intervalIntegral.integral_of_le l, integral_Ioc_eq_integral_Ioo, ← Real.volume_real_Ioo_of_le l]
  exact norm_setIntegral_le_of_norm_le_const (f := f) (by simp) h

theorem riemann (hf : Measurable f) {N : ℕ} (hN : 0 < N) (h : ∀ s ∈ Ioo 0 1, ∀ t ∈ Ioo 0 1, |t - s| ≤ (N : ℝ)⁻¹ → |f t - f s| ≤ η) :
    |(∫ t in 0..1, f t) - ∑ l : Fin N, (N : ℝ)⁻¹ * f ((l + 1 / 2) * (N : ℝ)⁻¹)| ≤ η := by
  have p : 0 < (N : ℝ)⁻¹ := by positivity
  have e : N * (N : ℝ)⁻¹ = 1 := by field_simp
  generalize (N : ℝ)⁻¹ = d at *
  have H (l : ℕ) (k : l < N) : ∀ r ∈ Ioo (l * d) ((l + 1 : ℕ) * d), |f r - f ((l + 1 / 2) * d)| ≤ η := fun r ⟨a, b⟩ => by
    have h1 : (l + 1 : ℕ) * d ≤ 1 := by rw [← e]; gcongr; exact k
    have h0 : 0 ≤ l * d := by positivity
    push_cast at b h1
    exact h _ ⟨by linarith, by linarith⟩ _ ⟨by linarith, by linarith⟩ (abs_le.2 ⟨by linarith, by linarith⟩)
  have le (l : ℕ) : l * d ≤ (l + 1 : ℕ) * d := by gcongr; omega
  have I (l k) := intervalIntegrable_of_le (le l) hf (H l k)
  have := intervalIntegral.sum_integral_adjacent_intervals (a := fun l : ℕ => l * d) I
  rw [e, Nat.cast_zero, zero_mul] at this
  rw [← this, Finset.sum_range, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ => d * η) fun l _ => ?_).trans (by simp [← mul_assoc, e]))
  have := abs_integral_le (le l) (H l l.2)
  rw [intervalIntegral.integral_sub (I l l.2) (by simp), intervalIntegral.integral_const, show (l.1 + 1 : ℕ) * d - l * d = d by push_cast; ring] at this
  exact this.trans (mul_comm _ _).le

def rampFunction (a b r : ℝ) : ℝ := if r < a then 0 else if b ≤ r then 1 else (r - a) / (b - a)

theorem rampFunction_mem_Icc (a b r : ℝ) : rampFunction a b r ∈ Icc 0 1 := by
  unfold rampFunction; split_ifs
  · simp
  · simp
  · exact ⟨div_nonneg (by linarith) (by linarith), div_le_one_of_le₀ (by linarith) (by linarith)⟩

theorem ramp_trichotomy_on_interval {s E : ℝ} (hE : 0 < E) (ha : a ≤ s ∨ s + E ≤ a) (hb : b ≤ s ∨ s + E ≤ b) :
    (s + E ≤ a ∧ ∀ θ ∈ Ioo 0 1, rampFunction a b (s + θ * E) = 0) ∨ (b ≤ s ∧ ∀ θ ∈ Ioo 0 1, rampFunction a b (s + θ * E) = 1) ∨
      a ≤ s ∧ s + E ≤ b ∧ ∀ θ ∈ Ioo 0 1, rampFunction a b (s + θ * E) = (s + θ * E - a) / (b - a) := by
  refine ha.symm.imp (fun h => ⟨h, fun θ ⟨_, _⟩ => ite_eq_left (by nlinarith)⟩) fun h =>
    hb.imp (fun k => ⟨k, fun θ ⟨_, _⟩ => ?_⟩) fun k => ⟨h, k, fun θ ⟨_, _⟩ => ?_⟩
  · rw [rampFunction, ite_eq_right (by nlinarith), ite_eq_left (by nlinarith)]
  · rw [rampFunction, ite_eq_right (by nlinarith), ite_eq_right (by nlinarith)]
end

def window {ι X : Type} (W : ι → X → ℝ) (i : ι) : Set (X × ℝ) := {p | p.2 ∈ Ioo (-W i p.1) 0}

namespace Regime
variable {ι X : Type} [Divisors X] {S : Regime ι X} {E W f : ι → X → ℝ} {J : ι → Type} {t : ∀ i, J i → X → ℝ}

theorem Mem.mul_integral (hE : S.Mem E) {G : ι → X → ℝ → ℝ} (meas : ∀ i x, Measurable (G i x))
    (lab : ∀ θ : ι → ℝ, (∀ i, θ i ∈ Ioo 0 1) → S.Mem fun i x => E i x * G i x (θ i))
    (lip : AuxOrderCondition S.R fun i M => ∀ x, E i x ≠ 0 → ∀ s ∈ Ioo 0 1, ∀ t ∈ Ioo 0 1, |t - s| ≤ S.ε i → |G i x t - G i x s| ≤ M * (S.ε i + S.ε i)) :
    S.Regular fun i x => E i x * ∫ θ in 0..1, G i x θ := by
  choose N hN l using fun i => Real.exists_nat_pos_inv_lt (S.ε_pos i)
  have _ne (i) : Nonempty (Fin (N i)) := ⟨⟨0, hN i⟩⟩
  obtain ⟨b, hb, b1, H⟩ := (lip.and (hE.2.trans S.e_le)).out
  refine (Regular.mean (t := fun i (_ : Fin (N i)) => (N i : ℝ)⁻¹) (u := fun i l x => E i x * G i x ((l.1 + 1 / 2) * (N i : ℝ)⁻¹))
    (fun _ _ => by positivity) ((Bounded.const 1).congr fun i => by simp [(hN i).ne']) fun s => (lab _ fun i => ?_).1).close
    (.of_le S.εh_nonneg (b := fun i => 2 * b i ^ 2) (by fun_prop) fun i x => ?_)
  · have := hN i
    have : ((s i).1 + 1 : ℝ) ≤ N i := mod_cast (s i).2
    exact ⟨by positivity, (mul_inv_lt_iff₀ (by positivity)).2 (by linarith)⟩
  have := S.εh_nonneg i x
  by_cases e : E i x = 0
  · simp [e]; positivity
  simp only [mul_left_comm _ (E i x)]
  rw [← Finset.mul_sum, ← mul_sub, abs_mul]
  exact (mul_le_mul ((H i).2 x) (riemann (meas i x) (hN i) fun s hs t ht k => (H i).1 x e s hs t ht (k.trans (l i).le)) (abs_nonneg _)
    ((abs_nonneg _).trans ((H i).2 x))).trans (by linarith)

theorem exists_sorted [∀ i, Fintype (J i)] [∀ i, Nonempty (J i)] (hJ : Bounded S.R fun i => (Fintype.card (J i) : ℝ))
    (ht : ∀ s : ∀ i, J i, S.Mem fun i => t i (s i)) (t0 : ∀ i j x, t i j x ≤ 0) :
    ∃ s : ι → ℕ → X → ℝ, (∀ k : ι → ℕ, S.Mem fun i => s i (k i)) ∧
      ∀ i x, Monotone (s i · x) ∧ (∀ k ≥ Fintype.card (J i), s i k x = 0) ∧ ∀ j, ∃ k, s i k x = t i j x := by
  have this (i x) : ∃ e : Fin (Fintype.card (J i)) ≃ J i, Monotone fun k => t i (e k) x :=
    ⟨(Tuple.sort _).trans (Fintype.equivFin _).symm, Tuple.monotone_sort fun k => t i ((Fintype.equivFin _).symm k) x⟩
  choose e he using this
  let s (i k x) : ℝ := if h : k < Fintype.card (J i) then t i (e i x ⟨k, h⟩) x else 0
  have mono (i x) : Monotone (s i · x) := fun a b l => by
    dsimp only [s]; split_ifs
    exacts [he i x l, t0 .., by omega, le_rfl]
  have val (i j x) : s i ((e i x).symm j) x = t i j x := by simp [s]
  let c (i) (k : ℕ) (x j) : ℝ := if ((e i x).symm j).1 < k then 1 else 0
  have c1 (i k x j) : |c i k x j| ≤ 1 := by dsimp only [c]; split_ifs <;> simp
  have L (k : ι → ℕ) : S.Mem fun i x => ∑ j, c i (k i) x j * -t i j x := by
    refine Up.mem (.of_subgradient hJ (fun i j x => -t i j x) (fun s => (ht s).neg.1) (.const 1) fun i x => ⟨_, c1 i (k i) x, le_rfl, fun y => ?_⟩)
      (.sum hJ fun s => (ht s).2.mono fun i x => by grw [abs_mul, c1]; simp)
    have h1 : ∑ j, c i (k i) x j = ∑ j, c i (k i) y j := by rw [← (e i x).sum_comp, ← (e i y).sum_comp]; simp [c]
    have h2 : ∑ j, c i (k i) x j * (s i (k i) y + -t i j y) ≤ ∑ j, c i (k i) y j * (s i (k i) y + -t i j y) := Finset.sum_le_sum fun j _ => by
      rw [← val]; dsimp only [c]; split_ifs with a b b
      exacts [le_rfl, by linarith [mono i y (not_lt.1 b)], by linarith [mono i y b.le], le_rfl]
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, h1] at h2
    linarith [S.εh_nonneg i y]
  refine ⟨s, fun k => ((L k).sub (L fun i => k i + 1)).congr fun i x => ?_, fun i x => ⟨mono i x, fun k l => dite_eq_right (by omega), fun j => ⟨_, val i j x⟩⟩⟩
  rw [← Finset.sum_sub_distrib, ← (e i x).sum_comp]
  trans ∑ l ∈ Finset.range (Fintype.card (J i)), if l = k i then s i l x else 0
  · rw [Finset.sum_range]; refine Finset.sum_congr rfl fun l _ => ?_
    rw [← val]; simp only [c, Equiv.symm_apply_apply]; split_ifs <;> first | omega | ring
  · simp only [Finset.sum_ite_eq', Finset.mem_range, s]; split_ifs <;> rfl

variable (S W t) in
structure Piece where
  a : ι → X → ℝ
  E : ι → X → ℝ
  ha : S.Mem a
  hE : S.Mem E
  E0 (i x) : 0 ≤ E i x
  lower (i x) : -W i x ≤ a i x
  upper (i x) : a i x + E i x ≤ 0
  whole (i j x) : t i j x ≤ a i x ∨ a i x + E i x ≤ t i j x

theorem Piece.mem (P : Piece S W t) {i x θ} (e : P.E i x ≠ 0) (h : θ ∈ Ioo 0 1) : (x, P.a i x + θ * P.E i x) ∈ window W i :=
  have := (P.E0 i x).lt_of_ne' e
  ⟨by dsimp only; nlinarith [P.lower i x, h.1], by dsimp only; nlinarith [P.upper i x, h.2]⟩

def Piece.lipschitz (P : Piece S W t) := Alg.lipschitz S.R (fun i => {p : X × ℝ | P.E i p.1 ≠ 0 ∧ p.2 ∈ Ioo 0 1})
  (fun i => (S.ε_pos i).le) S.ε_le fun p q t => p.1 = q.1 ∧ |q.2 - p.2| ≤ t

variable (S W t) in
def processes : Alg S.R S.ε (window W) where
  Mem F := Bdd S.R (window W) F ∧ ∀ P : Piece S W t, (P.lipschitz.Mem fun i p => F i (p.1, P.a i p.1 + p.2 * P.E i p.1)) ∧
    ∀ θ : ι → ℝ, (∀ i, θ i ∈ Ioo 0 1) → (P.hE.labels P.E0).Mem fun i x => F i (x, P.a i x + θ i * P.E i x)
  ε_nonneg i := (S.ε_pos i).le
  ε_le := S.ε_le
  zero := ⟨.of_forall fun _ _ _ _ _ => by simp; linarith, fun _ => ⟨Alg.zero _, fun _ _ => Alg.zero _⟩⟩
  add h h' := ⟨h.1.add h'.1, fun P => ⟨(h.2 P).1.add (h'.2 P).1, fun θ m => ((h.2 P).2 θ m).add ((h'.2 P).2 θ m)⟩⟩
  bdd := And.left
  mild hJ h H := ⟨H.bdd, fun P => ⟨Alg.mild _ hJ (fun s => by exact ((h s).2 P).1) (H.comp _ fun _ _ m => P.mem m.1 m.2),
    fun θ m => Alg.mild _ hJ (fun s => by exact ((h s).2 P).2 θ m) (H.comp _ fun i _ e => P.mem e (m i))⟩⟩

theorem mem_integral [∀ i, Fintype (J i)] [∀ i, Nonempty (J i)] (hJ : Bounded S.R fun i => (Fintype.card (J i) : ℝ))
    (ht : ∀ s : ∀ i, J i, S.Mem fun i => t i (s i)) (hW : S.Mem W) (W0 : ∀ i x, 0 ≤ W i x) {F} (hF : (S.processes W t).Mem F)
    (meas : ∀ i x, Measurable fun r => F i (x, r)) : S.Mem fun i x => ∫ r in -W i x..0, F i (x, r) := by
  obtain ⟨s, hs, H⟩ := exists_sorted hJ (t := fun i j x => min (t i j x) 0) (fun s => (ht s).min .zero) fun _ _ _ => min_le_right _ _
  have s0 (i k x) : s i k x ≤ 0 := ((H i x).1 (le_max_left k _)).trans ((H i x).2.1 _ (le_max_right _ _)).le
  let a (i) (k : ℕ) (x) : ℝ := if k = 0 then -W i x else max (-W i x) (s i (k - 1) x)
  have ha (k : ι → ℕ) : S.Mem fun i => a i (k i) := ((((hW.neg.max (hs fun i => k i - 1)).add hW).smul
    (b := fun i => if k i = 0 then 0 else 1) (.ite (.const _) (.const _))).sub hW).congr fun i x => by dsimp only [a]; split_ifs <;> ring
  let P (k : ι → ℕ) : Piece S W t := ⟨_, _, ha k, (ha fun i => k i + 1).sub (ha k),
    fun i x => by have : s i (k i - 1) x ≤ s i (k i) x := (H i x).1 (Nat.sub_le _ _); simp only [a, Nat.add_sub_cancel]; grind,
    fun i x => by simp only [a]; split_ifs <;> simp, fun i x => by simp [a, s0, W0], fun i j x => by
      obtain ⟨l, e⟩ := (H i x).2.2 j
      have h1 : l ≤ k i - 1 → s i l x ≤ s i (k i - 1) x := fun h => (H i x).1 h
      have h2 : k i ≤ l → s i (k i) x ≤ s i l x := fun h => (H i x).1 h
      have h3 := s0 i (k i) x
      simp only [a, Nat.add_sub_cancel]; clear * - e h1 h2 h3; grind⟩
  obtain ⟨b, hb, -, B⟩ := hF.1.out
  refine ⟨(Regular.sum (J := fun i => Fin (Fintype.card (J i) + 1)) (u := fun i k x => ∫ r in a i k x..a i (k + 1) x, F i (x, r))
    (by simpa using hJ.add (.const 1)) fun k => ?_).congr fun i x => ?_,
    (hW.2.smul hb).le fun i x => by simpa using abs_integral_le (neg_nonpos.2 (W0 i x)) fun r m => B i (x, r) m⟩
  · obtain ⟨lip, lab⟩ := hF.2 (P fun i => k i)
    refine ((P fun i => k i).hE.mul_integral (G := fun i x θ => F i (x, a i (k i) x + θ * (a i (k i + 1) x - a i (k i) x)))
      (fun i x => (meas i x).comp (by fun_prop)) (fun θ m => (lab θ m).2)
      (lip.2.mono fun i M _ h x e s hs t ht l => h (x, s) ⟨e, hs⟩ (x, t) ⟨e, ht⟩ _ (S.ε_pos i).le ⟨rfl, l⟩)).congr fun i x => ?_
    simpa [P, mul_comm] using intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1) (fun r => F i (x, r)) (a i (k i + 1) x - a i (k i) x) (a i (k i) x)
  rw [← Finset.sum_range fun k => ∫ r in a i k x..a i (k + 1) x, F i (x, r), intervalIntegral.sum_integral_adjacent_intervals (a := (a i · x))]
  · simp [a, (H i x).2.1 _ le_rfl, W0]
  exact fun k _ => intervalIntegrable_of_le (c := 0) (η := b i) (sub_nonneg.1 ((P fun _ => k).E0 i x)) (meas i x) fun r m => by
    simpa using B i (x, r) ⟨((P fun _ => k).lower i x).trans_lt m.1, m.2.trans_le (by simpa [P] using (P fun _ => k).upper i x)⟩

theorem processes_mem_ramp_mul (ht : ∀ s : ∀ i, J i, S.Mem fun i => t i (s i)) (a b : ∀ i, J i) (le : ∀ i x, t i (a i) x ≤ t i (b i) x)
    {hE : S.Mem E} {E0} (e : ∀ i x, -E i x ≤ t i (a i) x) (hf : (hE.labels E0).Mem f) :
    (S.processes W t).Mem fun i p => rampFunction (t i (a i) p.1) (t i (b i) p.1) p.2 * f i p.1 := by
  have zero {i x r} (m : (x, r) ∈ window W i) (h : E i x = 0) : rampFunction (t i (a i) x) (t i (b i) x) r = 0 := ite_eq_left (by linarith [e i x, m.2])
  have B : Bdd S.R (window W) fun i p => rampFunction (t i (a i) p.1) (t i (b i) p.1) p.2 * f i p.1 := hf.1.mono fun i M _ h p m => by
    by_cases k : E i p.1 = 0
    · simp [zero m k]; linarith
    · grw [abs_mul, h _ k, abs_of_nonneg (rampFunction_mem_Icc ..).1, (rampFunction_mem_Icc ..).2, one_mul]
  refine ⟨B, fun P => ?_⟩
  have C {i x} (h : P.E i x ≠ 0) := ramp_trichotomy_on_interval ((P.E0 i x).lt_of_ne' h) (P.whole i (a i) x) (P.whole i (b i) x)
  refine ⟨⟨B.mono fun i M _ h p m => h _ (P.mem m.1 m.2), hf.1.mono ?_⟩, fun θ m => ⟨B.mono fun i M _ h x k => h _ (P.mem k (m i)), ?_⟩⟩
  · rintro i M _ h ⟨x, r⟩ ⟨k, m⟩ ⟨_, r'⟩ ⟨-, m'⟩ d d0 ⟨rfl, l⟩
    dsimp only at *
    have := S.ε_pos i
    by_cases z : E i x = 0
    · simp [zero (P.mem k m) z, zero (P.mem k m') z]; positivity
    obtain ⟨-, c⟩ | ⟨-, c⟩ | ⟨_, _, c⟩ := C k <;> rw [c r m, c r' m']
    iterate 2 simp; positivity
    have : |P.E i x / (t i (b i) x - t i (a i) x)| ≤ 1 := by
      rw [abs_of_nonneg (div_nonneg (P.E0 i x) (sub_nonneg.2 (le i x)))]; exact div_le_one_of_le₀ (by linarith) (sub_nonneg.2 (le i x))
    calc _ = |f i x * ((r' - r) * (P.E i x / (t i (b i) x - t i (a i) x)))| := by congr 1; ring
      _ ≤ _ := by grw [abs_mul, abs_mul, h x z, l, this]; nlinarith
  have cl {r} (h : S.Mem r) := (ht a).max (h.min (ht b))
  have hb := P.ha.add P.hE
  have D := Ord.refl (R := S.R) fun i x => sub_nonneg.2 (le i x)
  have h1 := ((ht b).sub (ht a)).label_div ((cl (P.ha.add (P.hE.smul ((Bounded.const 1).of_nonneg (fun i => (m i).1.le) fun i => (m i).2.le)))).sub (ht a))
    (D.le fun i x => by have := le i x; clear * - this; grind)
  have h2 := ((hb.max (ht b)).sub (P.ha.max (ht b))).add (((cl hb).sub (cl P.ha)).mul_label (D.le fun i x => by have := le i x; clear * - this; grind) h1)
  have h3 : S.Mem fun i x => P.E i x * rampFunction (t i (a i) x) (t i (b i) x) (P.a i x + θ i * P.E i x) := h2.congr fun i x => by
    by_cases k : P.E i x = 0
    · simp [k]
    beta_reduce
    have l := le i x
    have l1 := mul_nonneg (m i).1.le (P.E0 i x)
    have l2 := mul_le_of_le_one_left (P.E0 i x) (m i).2.le
    obtain ⟨_, c⟩ | ⟨_, c⟩ | ⟨_, _, c⟩ := C k <;> rw [c _ (m i)] <;>
      (repeat (first | rw [min_eq_left (by linarith)] | rw [min_eq_right (by linarith)])) <;>
      (repeat (first | rw [max_eq_left (by linarith)] | rw [max_eq_right (by linarith)])) <;> ring
  refine (h3.mul_label ((Ord.refl E0).le fun i x => ?_) hf).congr fun _ _ => mul_assoc ..
  by_cases k : P.E i x = 0
  · simp [k, E0]
  obtain h | h := P.whole i (a i) x
  · rw [abs_of_nonneg (mul_nonneg (P.E0 i x) (rampFunction_mem_Icc ..).1)]
    exact (mul_le_of_le_one_right (P.E0 i x) (rampFunction_mem_Icc ..).2).trans (by linarith [P.upper i x, e i x])
  · rw [rampFunction, ite_eq_left (by linarith [mul_lt_of_lt_one_left ((P.E0 i x).lt_of_ne' k) (m i).2])]; simp [E0]
end Regime
end Grand.Ample.Inner
