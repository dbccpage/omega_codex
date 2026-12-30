import Gln.GaussianModel.AllRanks.Ample.WindowIntegrals
import Gln.GaussianModel.AllRanks.Ample.Smooth
noncomputable section
namespace Grand.Ample.Inner
open Limit MeasureTheory Set Real

def dec (z t : ℝ) : ℝ := if t < 0 then 1 else if z = 0 then 0 else exp (-2 * (t / z))

section
variable {z t L M Y ℓ η : ℝ} {g : ℝ → ℝ → ℝ}
theorem dec_nonneg (z t) : 0 ≤ dec z t := by unfold dec; positivity

theorem dec_le (hz : 0 ≤ z) (hL : 0 ≤ L) (h : L * z ≤ t) : dec z t ≤ exp (-2 * L) := by
  unfold dec; split_ifs with a b
  exacts [by nlinarith, by positivity, exp_le_exp.2 (by linarith [(le_div_iff₀ (hz.lt_of_ne' b)).2 h])]

theorem dec_mem (hz : 0 ≤ z) (t) : dec z t ∈ Icc 0 1 :=
  ⟨dec_nonneg z t, (lt_or_ge t 0).elim (fun h => (ite_eq_left h).le) fun h => by simpa using dec_le hz le_rfl (t := t) (by simpa)⟩

@[fun_prop] theorem measurable_dec (z) : Measurable (dec z) := .ite measurableSet_Iio (by fun_prop) (.ite (.const _) (by fun_prop) (by fun_prop))

theorem abs_dec_sub_exp_ramp_le (hz : 0 ≤ z) (hL : 0 < L) (a r) : |dec z (r - a) - exp (-2 * L * rampFunction a (a + L * z) r)| ≤ exp (-2 * L) := by
  unfold rampFunction; split_ifs with h k
  · simp [dec, h, exp_nonneg]
  · exact abs_sub_le_of_nonneg_of_le (dec_nonneg ..) (dec_le hz hL.le (by linarith)) (exp_nonneg _) (by simp)
  have : z ≠ 0 := by rintro rfl; linarith
  rw [dec, ite_eq_right (by linarith), ite_eq_right this, show -2 * L * ((r - a) / (a + L * z - a)) = -2 * ((r - a) / z) by rw [add_sub_cancel_left]; field_simp]
  simp [exp_nonneg]

theorem abs_dec_neg_sub_exp_ramp_le (hz : 0 ≤ z) (hL : 0 < L) {r} (l : r < 0) :
    |dec z (-r) - exp (-2 * L * (1 - rampFunction (-(L * z)) 0 r)) * rampFunction (-(L * z)) (-(L * z)) r| ≤ exp (-2 * L) := by
  rcases lt_or_ge r (-(L * z)) with h | h
  · simpa [rampFunction, h, abs_of_nonneg (dec_nonneg ..)] using dec_le hz hL.le (t := -r) (by linarith)
  have : z ≠ 0 := by rintro rfl; linarith
  simp only [rampFunction, dec, h, h.not_gt, l.not_ge, this, (neg_pos.2 l).not_gt, ↓reduceIte]
  rw [show -2 * L * (1 - (r - -(L * z)) / (0 - -(L * z))) = -2 * (-r / z) by rw [zero_sub]; field_simp; ring]
  simp [exp_nonneg]

theorem integral_dec (hz : 0 ≤ z) (hL : 0 ≤ L) :
    IntegrableOn (fun r => dec z (-r)) (Iic (-(L * z))) ∧ ∫ r in Iic (-(L * z)), dec z (-r) = z * exp (-2 * L) / 2 := by
  rcases hz.eq_or_lt with rfl | p
  · have e : EqOn (fun r => dec 0 (-r)) 0 (Iic (-(L * 0))) := fun r h => by simpa [dec] using h
    exact ⟨(integrableOn_congr_fun e measurableSet_Iic).2 integrableOn_zero, by rw [setIntegral_congr_fun measurableSet_Iic e]; simp⟩
  have e : EqOn (fun r => dec z (-r)) (fun r => exp (2 / z * r)) (Iic (-(L * z))) := fun r (h : r ≤ _) => by
    beta_reduce; rw [dec, ite_eq_right (by nlinarith), ite_eq_right p.ne']; ring_nf
  refine ⟨(integrableOn_congr_fun e measurableSet_Iic).2 (integrableOn_exp_mul_Iic (by positivity) _), ?_⟩
  rw [setIntegral_congr_fun measurableSet_Iic e, integral_exp_mul_Iic (by positivity)]; field_simp

namespace OnSquare
theorem nonneg (h : OnSquare M g) : 0 ≤ M := by
  simpa using (abs_nonneg _).trans (h (a := 1) (b := 0) (a' := 0) (b' := 0) (by simp) (by simp) (by simp) (by simp))

theorem le (h : OnSquare M g) {a b} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) :
    |g a b - g 0 0| ≤ M * (a + b) ∧ |g a b - g a 0| ≤ M * b ∧ |g a b - g 0 b| ≤ M * a :=
  have o : (0 : ℝ) ∈ Icc 0 1 := by simp
  by simpa [abs_of_nonneg ha.1, abs_of_nonneg hb.1] using And.intro (h ha hb o o) (And.intro (h ha hb ha o) (h ha hb o hb))

theorem integrable (h : OnSquare M g) {a b : ℝ → ℝ} (ha : Measurable a) (hb : Measurable b) (a1 : ∀ t, a t ∈ Icc 0 1)
    (b1 : ∀ t, b t ∈ Icc 0 1) (s t) : IntervalIntegrable (fun t => g (a t) (b t)) volume s t := by
  have H {s t : ℝ} (l : s ≤ t) := intervalIntegrable_of_le l (h.measurable ha hb a1 b1) fun r _ =>
    (h.le (a1 r) (b1 r)).1.trans (mul_le_mul_of_nonneg_left (add_le_add (a1 r).2 (b1 r).2) h.nonneg)
  exact (le_total s t).elim H fun l => (H l).symm

theorem apart (h : OnSquare M g) (hz : 0 ≤ z) (l0 : 0 ≤ ℓ) (H : ∀ t ≥ ℓ, dec z t ≤ η) (l : 2 * ℓ ≤ Y) :
    |(∫ r in -Y..0, g (dec z (r + Y)) (dec z (-r)) - g 0 0) - ∫ r in -(2 * ℓ)..0, g (dec z (r + 2 * ℓ)) (dec z (-r)) - g 0 0| ≤ 4 * M * η * Y := by
  have o : (0 : ℝ) ∈ Icc 0 1 := by simp
  have D := dec_mem hz
  have H' (t) (k : ℓ ≤ t) := mul_le_mul_of_nonneg_left (H t k) h.nonneg
  have I1 {a : ℝ → ℝ} (m : Measurable a) (s t) : IntervalIntegrable (fun r => g (dec z (a r)) 0 - g 0 0) volume s t :=
    (h.integrable (by fun_prop) measurable_const (fun _ => D _) (fun _ => o) s t).sub (by simp)
  have I2 {a : ℝ → ℝ} (m : Measurable a) (s t) : IntervalIntegrable (fun r => g 0 (dec z (a r)) - g 0 0) volume s t :=
    (h.integrable measurable_const (by fun_prop) (fun _ => o) (fun _ => D _) s t).sub (by simp)
  let G (t : ℝ) := (g (dec z t) 0 - g 0 0) + (g 0 (dec z t) - g 0 0)
  have K {Y} (l : 2 * ℓ ≤ Y) : |(∫ r in -Y..0, g (dec z (r + Y)) (dec z (-r)) - g 0 0) - ∫ t in 0..Y, G t| ≤ 2 * M * η * (0 - -Y) := by
    have : ∫ t in 0..Y, G t = ∫ r in -Y..0, (g (dec z (r + Y)) 0 - g 0 0) + (g 0 (dec z (-r)) - g 0 0) := by
      rw [intervalIntegral.integral_add (I1 (by fun_prop) ..) (I2 (by fun_prop) ..), intervalIntegral.integral_add (I1 (by fun_prop) ..) (I2 (by fun_prop) ..),
        intervalIntegral.integral_comp_add_right fun t => g (dec z t) 0 - g 0 0, intervalIntegral.integral_comp_neg fun t => g 0 (dec z t) - g 0 0]
      simp
    rw [this, ← intervalIntegral.integral_sub ((h.integrable (by fun_prop) (by fun_prop) (fun _ => D _) (fun _ => D _) _ _).sub (by simp))
      ((I1 (by fun_prop) ..).add (I2 (by fun_prop) ..))]
    refine abs_integral_le (by linarith) fun r _ => ?_
    obtain ⟨-, a, b⟩ := h.le (D (r + Y)) (D (-r))
    have c := (h.le (D (r + Y)) o).1
    have d := (h.le o (D (-r))).1
    rw [abs_le] at *
    rcases le_total ℓ (-r) with k | k
    · have := H' _ k; constructor <;> linarith
    · have := H' (r + Y) (by linarith); constructor <;> linarith
  have IG (s t) : IntervalIntegrable G volume s t := (I1 (by fun_prop) ..).add (I2 (by fun_prop) ..)
  have c := abs_integral_le (f := G) (η := 2 * M * η) l fun r m => (abs_add_le _ _).trans (by
    linarith [(h.le (D r) o).1, (h.le o (D r)).1, H' r (by linarith [m.1])])
  rw [← intervalIntegral.integral_interval_sub_left (IG 0 _) (IG 0 _)] at c
  have a := K l
  have b := K le_rfl
  rw [abs_le] at *; constructor <;> linarith
end OnSquare
end

namespace Regime
variable {ι X : Type} [Divisors X] {n : ℕ} (S : Regime ι X) (z : X → ℝ) (u : ι → X → EuclideanSpace ℝ (Fin n)) (Y : ι → X → ℝ)
  (q : ι → X → Matrix (Fin n) (Fin n) ℝ)

structure Fibre : Prop where
  nonneg (x) : 0 ≤ z x
  mem : S.Mem fun _ => z
  log : Bounded S.R fun i => log (S.ε i)

structure Blur : Prop extends S.Fibre z where
  psd (i x) : (q i x).PosSemidef
  bdd (k l) : AuxOrderCondition S.R fun i M => ∀ x, |q i x k l| ≤ M
  label (k l) : S.Mem fun i x => z x * q i x k l

structure Horocycle : Prop where
  nonneg (i x) : 0 ≤ Y i x
  size : Ord S.R (fun _ => majorant) Y
  bdd : AuxOrderCondition S.R fun i M => ∀ x, ‖u i x‖ ≤ M
  regular {ω} : SmoothAddr S.R ω → S.Regular fun i x => ω i (u i x) * Y i x

structure IsTimeFunction : Prop where
  nonneg (i x) : 0 ≤ Y i x
  regular : S.Regular Y
  label {E} (hE : S.Mem E) (E0) : (∀ i x, E i x ≤ Y i x) → ∀ k, (hE.labels E0).Mem fun i x => u i x k

variable {S z u Y q} {W : ι → X → ℝ} {f : ι → Profile n} {B : ι → ℝ}

theorem Fibre.exists_length (h : S.Fibre z) : ∃ L : ι → ℝ, Bounded S.R L ∧ (∀ i, 0 < L i) ∧ ∀ i, exp (-2 * L i) ≤ S.ε i :=
  have l (i) := log_nonpos (S.ε_pos i).le (S.ε_le i)
  ⟨_, (Bounded.const 1).sub h.log, fun i => by linarith [l i], fun i => (le_log_iff_exp_le (S.ε_pos i)).1 (by linarith [l i])⟩

theorem small_of_size (h : Ord S.R (fun _ => majorant) W) : S.Small fun i x => S.ε i * W i x := (Ord.refl fun i _ => (S.ε_pos i).le).mul h

theorem Horocycle.isTimeFunction_of_horocycle (h : S.Horocycle u Y) : S.IsTimeFunction u Y := by
  have hY : S.Regular Y := by simpa using h.regular (ω := fun _ _ => 1) fun _ _ _ _ _ _ _ _ => .const (.const 1)
  refine ⟨h.nonneg, hY, fun {E} hE E0 le k => ?_⟩
  have bdd : AuxOrderCondition S.R fun i M => ∀ x, |u i x k| ≤ M := h.bdd.mono fun i _ _ h x => (PiLp.norm_apply_le _ k).trans (h x)
  obtain ⟨b, hb, -, l⟩ := bdd.out
  have d (i x) : |E i x / Y i x| ≤ 1 := by rw [abs_of_nonneg (div_nonneg (E0 i x) (h.nonneg i x))]; exact div_le_one_of_le₀ (le i x) (h.nonneg i x)
  have e (i x) : E i x / Y i x * Y i x = E i x := div_mul_cancel_of_imp fun e => le_antisymm (e ▸ le i x) (E0 i x)
  have K {f : ι → X → ℝ} (l : ∀ i x, |f i x| ≤ b i) (h1 : S.Regular fun i x => f i x * Y i x) (h2 : S.Regular fun i x => f i x ^ 2 * Y i x) :
      S.Mem fun i x => E i x * (E i x / Y i x + 2 * f i x) := by
    refine Up.mem ?_ (hE.2.mul_one ((Ord.one (.const 1) d).add ((Ord.one hb l).smul (.const 2))))
    have c (i x) : |E i x / Y i x + f i x| ≤ 1 + b i := (abs_add_le _ _).trans (add_le_add (d i x) (l i x))
    refine (((((hE.1.add h1).smul (.const 2)).all (by fun_prop) c).add (hY.neg.all (b := fun i => (1 + b i) ^ 2) (by fun_prop)
      (t := fun i x => (E i x / Y i x + f i x) ^ 2) fun i x => by grw [abs_pow, c])).add h2.down.all).attained (fun i a x => ?_) fun i x => ⟨x, ?_⟩
    · have := mul_nonneg (h.nonneg i x) (sq_nonneg (E i a / Y i a + f i a - E i x / Y i x - f i x))
      have e := e i x
      generalize E i x / Y i x = t at *
      rw [← e]; linarith
    · linear_combination -(E i x / Y i x) * e i x
  have h1 := h.regular (ω := fun _ u => u k) fun _ _ _ _ _ _ _ a => a.addr k
  have h2 := h.regular (ω := fun _ u => u k ^ 2) fun _ _ _ _ _ _ _ a => (a.addr k).sq
  exact ⟨bdd.mono fun _ _ _ h x _ => h x, (((K l h1 h2).sub (K (f := fun i x => -u i x k) (by simpa using l) (by simpa using h1.neg)
    (by simpa using h2))).smul (.const (1 / 4))).congr fun _ _ => by ring⟩

theorem IsTimeFunction.mem_min (h : S.IsTimeFunction u Y) (hW : S.Mem W) (W0 : ∀ i x, 0 ≤ W i x) : S.Mem fun i x => min (Y i x) (W i x) :=
  ((h.regular.down.max hW.1.down).mem (hW.2.le fun i x => by have := h.nonneg i x; have := W0 i x; grind)).neg.congr (by simp [max_neg_neg])

theorem Blur.exists_alg (h : S.Blur z q) {J : ι → Type} [∀ i, Fintype (J i)] [∀ i, Nonempty (J i)]
    (hJ : Bounded S.R fun i => (Fintype.card (J i) : ℝ)) (u : ∀ i, J i → X → EuclideanSpace ℝ (Fin n)) (Y : ∀ i, J i → X → ℝ)
    (c : ∀ s : ∀ i, J i, S.IsTimeFunction (fun i => u i (s i)) fun i => Y i (s i)) (hW : S.Mem W) (W0 : ∀ i x, 0 ≤ W i x) :
    ∃ A : Alg S.R S.ε (window W), (∀ F, A.Mem F → (∀ i x, Measurable fun r => F i (x, r)) → S.Mem fun i x => ∫ r in -W i x..0, F i (x, r)) ∧
      (∀ k l, A.Mem fun i p => dec (z p.1) (-p.2) * q i p.1 k l) ∧ ∀ s : ∀ i, J i, (A.Mem fun i p => dec (z p.1) (p.2 + Y i (s i) p.1)) ∧
        ∀ k, A.Mem fun i p => if p.2 + Y i (s i) p.1 < 0 then 0 else u i (s i) p.1 k := by
  obtain ⟨L, hL, L0, Lε⟩ := h.exists_length
  have hℓ := h.mem.smul hL
  have ℓ0 (i x) : 0 ≤ L i * z x := mul_nonneg (L0 i).le (h.nonneg x)
  let E (i j x) := min (Y i j x) (W i x + L i * z x)
  have hE (s : ∀ i, J i) : S.Mem fun i => E i (s i) := (c s).mem_min (hW.add hℓ) fun i x => add_nonneg (W0 i x) (ℓ0 i x)
  let t (i) (j : J i × Bool × Bool) (x) := -(if j.2.1 then E i j.1 x else L i * z x) + if j.2.2 then L i * z x else 0
  have ht (s : ∀ i, J i × Bool × Bool) : S.Mem fun i => t i (s i) := by
    refine ((((hℓ.sub (hE fun i => (s i).1)).smul (b := fun i => if (s i).2.1 then 1 else 0) (.ite (.const _) (.const _))).sub hℓ).add
      (hℓ.smul (b := fun i => if (s i).2.2 then 1 else 0) (.ite (.const _) (.const _)))).congr fun i x => ?_
    dsimp only [t]; split_ifs <;> ring
  have one {E} (hE : S.Mem E) (E0) : (hE.labels E0).Mem fun _ _ => 1 := .const (.const 1)
  have ex {F} (m : (S.processes W t).Mem F) (p : ∀ i x, 0 ≤ F i x) := (m.smul (b := fun i => -2 * L i) (by fun_prop)).exp_nonpos
    fun i x _ => by nlinarith [L0 i, p i x]
  refine ⟨S.processes W t, fun F => mem_integral (by simpa using hJ.mul (.const 4)) ht hW W0, fun k l => ?_, fun s => ?_⟩
  · let a (b : Bool) (i) : J i × Bool × Bool := (Classical.arbitrary _, false, b)
    have r1 := processes_mem_ramp_mul (W := W) ht (a false) (a true) (by simp [t, a, ℓ0]) (by simp [t, a]) (one hℓ ℓ0)
    have r2 := processes_mem_ramp_mul (W := W) (f := fun i x => q i x k l) (hE := hℓ) (E0 := ℓ0) ht (a false) (a false) (by simp) (by simp [t, a])
      ⟨(h.bdd k l).mono fun _ _ _ h x _ => h x, by simpa only [mul_assoc] using (h.label k l).smul hL⟩
    refine ((ex ((Alg.Mem.const (.const 1)).sub r1) fun _ _ => by simpa using (rampFunction_mem_Icc ..).2).mul r2).close ((h.bdd k l).mono fun i M _ b p m => ?_)
    rw [← mul_assoc, ← sub_mul, abs_mul, mul_comm]
    exact mul_le_mul (b _) (by simpa [t, a] using (abs_dec_neg_sub_exp_ramp_le (h.nonneg p.1) (L0 i) m.2).trans (Lε i)) (abs_nonneg _) (by linarith)
  let a (b : Bool) (i) : J i × Bool × Bool := (s i, true, b)
  have E0 (i x) : 0 ≤ E i (s i) x := le_min ((c s).nonneg i x) (add_nonneg (W0 i x) (ℓ0 i x))
  constructor
  · have r := processes_mem_ramp_mul (W := W) ht (a false) (a true) (by simp [t, a, ℓ0]) (by simp [t, a]) (one (hE s) E0)
    refine .close (f := fun i p => dec (z p.1) (p.2 + E i (s i) p.1)) ((ex r fun _ _ => by simpa using (rampFunction_mem_Icc ..).1).close ?_) ?_ <;>
      refine .of_forall fun i M l p m => le_trans ?_ ((Lε i).trans (le_mul_of_one_le_left (S.ε_pos i).le l))
    · simpa [t, a] using abs_dec_sub_exp_ramp_le (h.nonneg p.1) (L0 i) (-E i (s i) p.1) p.2
    rcases min_cases (Y i (s i) p.1) (W i p.1 + L i * z p.1) with e | e <;> simp only [E, e.1]
    · simp [exp_nonneg]
    · exact abs_sub_le_of_nonneg_of_le (dec_nonneg ..) (dec_le (h.nonneg _) (L0 i).le (by linarith [m.1])) (dec_nonneg ..)
        (dec_le (h.nonneg _) (L0 i).le (by linarith [m.1]))
  refine fun k => (processes_mem_ramp_mul ht (a false) (a false) (by simp) (by simp [t, a]) ((c s).label (hE s) E0 (fun _ _ => min_le_left _ _) k)).congr fun i p m => ?_
  have : p.2 < t i (a false i) p.1 ↔ p.2 + Y i (s i) p.1 < 0 := by have h1 := m.1; have h2 := ℓ0 i p.1; simp only [t, a, E]; clear * - h1 h2; grind
  simp only [← this, rampFunction]; split_ifs <;> linarith

theorem Blur.onSquare (h : S.Blur z q) (hu : AuxOrderCondition S.R fun i M => ∀ x, ‖u i x‖ ≤ M) (hf : Smooth S.R f) (hB : Bounded S.R B) (B0 : ∀ i, 0 ≤ B i) :
    ∃ M : ι → ℝ, Limit.Bounded S.R M ∧ (∀ i, 1 ≤ M i) ∧ ∀ i x, OnSquare (M i) fun a b => f i (u i x) (B i * a) (b • q i x) := (hf.onSquare hu hB B0 h.bdd h.psd).out

theorem Blur.mem_integral (h : S.Blur z q) (c : S.IsTimeFunction u Y) (hY : S.Mem Y) (hf : Smooth S.R f) (hB : Bounded S.R B) (B0 : ∀ i, 0 ≤ B i)
    (hu : AuxOrderCondition S.R fun i M => ∀ x, ‖u i x‖ ≤ M) :
    S.Mem fun i x => ∫ r in -Y i x..0, f i (u i x) (B i * dec (z x) (r + Y i x)) (dec (z x) (-r) • q i x) - f i (u i x) 0 0 := by
  obtain ⟨A, I, hq, H⟩ := h.exists_alg (J := fun _ => Unit) (.const _) (fun i _ => u i) (fun i _ => Y i) (fun _ => c) hY c.nonneg
  obtain ⟨hd, ha⟩ := H fun _ => ()
  replace ha (k) : A.Mem fun i p => u i p.1 k := (ha k).congr fun i p m => ite_eq_right (by linarith [m.1])
  obtain ⟨M, -, -, g⟩ := h.onSquare hu hf hB B0
  exact I _ ((hf (q := fun i p => dec (z p.1) (-p.2) • q i p.1) ⟨ha, hd.smul hB, hq, fun i _ _ => mul_nonneg (B0 i) (dec_nonneg ..),
    fun i _ _ => (h.psd i _).smul (dec_nonneg ..)⟩).sub (hf (q := 0) ⟨ha, A.zero, fun _ _ => A.zero, fun _ _ _ => le_rfl, fun _ _ _ => .zero⟩))
    fun i x => (OnSquare.measurable (g i x) (a := fun r => dec (z x) (r + Y i x)) (b := fun r => dec (z x) (-r)) (by fun_prop) (by fun_prop)
      (fun _ => dec_mem (h.nonneg x) _) fun _ => dec_mem (h.nonneg x) _).sub_const (f i (u i x) 0 0)

theorem Blur.regular_integral (h : S.Blur z q) (c : S.Horocycle u Y) (hf : Smooth S.R f) (hB : Bounded S.R B) (B0 : ∀ i, 0 ≤ B i) :
    (∀ i x, IntervalIntegrable (fun r => f i (u i x) (B i * dec (z x) (r + Y i x)) (dec (z x) (-r) • q i x)) volume (-Y i x) 0) ∧
      S.Mem fun i x => (∫ r in -Y i x..0, f i (u i x) (B i * dec (z x) (r + Y i x)) (dec (z x) (-r) • q i x)) - f i (u i x) 0 0 * Y i x := by
  obtain ⟨L, hL, L0, Lε⟩ := h.exists_length
  obtain ⟨M, hM, M1, g⟩ := h.onSquare c.bdd hf hB B0
  have I (i x) := OnSquare.integrable (g i x) (a := fun r => dec (z x) (r + Y i x)) (b := fun r => dec (z x) (-r)) (by fun_prop) (by fun_prop)
    (fun _ => dec_mem (h.nonneg x) _) (fun _ => dec_mem (h.nonneg x) _) (-Y i x) 0
  have ℓ0 (i x) : 0 ≤ L i * z x := mul_nonneg (L0 i).le (h.nonneg x)
  have hE := c.isTimeFunction_of_horocycle.mem_min ((h.mem.smul hL).smul (.const 2)) fun i x => by linarith [ℓ0 i x]
  have c' : S.IsTimeFunction u _ := ⟨fun i x => le_min (c.nonneg i x) (by linarith [ℓ0 i x]), hE.1,
    fun hE E0 l => c.isTimeFunction_of_horocycle.label hE E0 fun i x => (l i x).trans (min_le_left _ _)⟩
  refine ⟨I, (h.mem_integral c' hE hf hB B0 c.bdd).close
    (((small_of_size c.size).smul (b := fun i => 4 * M i) (by fun_prop)).le fun i x => ?_)⟩
  have e := intervalIntegral.integral_sub (I i x) (intervalIntegrable_const (c := f i (u i x) 0 0))
  rw [intervalIntegral.integral_const, smul_eq_mul] at e
  rcases min_cases (Y i x) (2 * (L i * z x)) with k | k <;> simp only [k.1]
  · have := mul_nonneg (zero_le_one.trans (M1 i)) (mul_nonneg (S.ε_pos i).le (c.nonneg i x))
    rw [abs_le]; constructor <;> linarith
  · have := OnSquare.apart (g i x) (h.nonneg x) (ℓ0 i x) (fun t l => (dec_le (h.nonneg x) (L0 i).le l).trans (Lε i)) k.2.le
    simp only [mul_zero, zero_smul, abs_le] at this ⊢; constructor <;> linarith

theorem Blur.regular_zero (h : S.Blur z q) (hf : Smooth S.R f) :
    (∀ i x, IntegrableOn (fun r => f i 0 0 (dec (z x) (-r) • q i x) - f i 0 0 0) (Iic 0)) ∧
      S.Mem fun i x => ∫ r in Iic 0, f i 0 0 (dec (z x) (-r) • q i x) - f i 0 0 0 := by
  obtain ⟨L, hL, L0, Lε⟩ := h.exists_length
  have hu : AuxOrderCondition S.R fun _ M => ∀ _ : X, ‖(0 : EuclideanSpace ℝ (Fin n))‖ ≤ M := .of_forall fun _ _ _ _ => by simp; linarith
  obtain ⟨M, hM, M1, g⟩ := h.onSquare hu hf (.const 0) fun _ => le_rfl
  have l (i x r) : ‖f i 0 0 (dec (z x) (-r) • q i x) - f i 0 0 0‖ ≤ M i * dec (z x) (-r) := by
    simpa using (OnSquare.le (g i x) (a := 0) (by simp) (dec_mem (h.nonneg x) (-r))).1
  have I (i x) : IntegrableOn (fun r => f i 0 0 (dec (z x) (-r) • q i x) - f i 0 0 0) (Iic 0) := by
    have m := (OnSquare.measurable (g i x) (a := 0) (b := fun r => dec (z x) (-r)) (by fun_prop) (by fun_prop) (by simp) fun _ => dec_mem (h.nonneg x) _).sub_const (f i 0 0 0)
    have k := (integral_dec (h.nonneg x) le_rfl).1
    simp only [zero_mul, neg_zero] at m k
    exact (k.const_mul (M i)).mono' m.aestronglyMeasurable (.of_forall (l i x))
  have ℓ0 (i x) : 0 ≤ L i * z x := mul_nonneg (L0 i).le (h.nonneg x)
  refine ⟨I, (h.mem_integral (u := fun _ _ => 0) ⟨ℓ0, (h.mem.smul hL).1, fun _ _ _ _ => Alg.zero _⟩ (h.mem.smul hL) hf (.const 0) (fun _ => le_rfl) hu).close
    (((small_of_size (h.mem.2.trans S.e_le)).smul hM).le fun i x => ?_)⟩
  obtain ⟨k, e⟩ := integral_dec (h.nonneg x) (L0 i).le
  simp only [zero_mul]
  rw [← intervalIntegral.integral_Iic_sub_Iic ((I i x).mono_set (Iic_subset_Iic.2 (neg_nonpos.2 (ℓ0 i x)))) (I i x), sub_sub_cancel]
  refine (norm_integral_le_of_norm_le (k.const_mul (M i)) (.of_forall (l i x))).trans ?_
  rw [integral_const_mul, e]
  exact mul_le_mul_of_nonneg_left (by nlinarith [Lε i, h.nonneg x, S.ε_pos i]) (zero_le_one.trans (M1 i))
end Regime
end Grand.Ample.Inner
