import Gln.GaussianModel.FiniteCovers.Algebraicity.Packing.PackingTheorem.RiemannSums

noncomputable section
namespace FiniteCoverTheory.Pack
open GaussianFoundations GaussianFoundations.Flag MeasureTheory Set Filter Real
variable {E T : Type*} [Lattice E] [BoundedOrder E] [RankLattice E] [CompleteSpace E] [Lattice T] [BoundedOrder T]

def Super (ω : T → ℝ) : Prop := ∀ A B, ω A + ω B ≤ ω (A ⊔ B) + ω (A ⊓ B)

structure IsCopy (j : E → T) : Prop where
  bot : j ⊥ = ⊥
  top : j ⊤ = ⊤
  inf (a b) : j (a ⊓ b) = j a ⊓ j b

omit [RankLattice E] [CompleteSpace E] in
theorem IsCopy.mono {j : E → T} (h : IsCopy j) : Monotone j := .of_map_inf h.inf

def dot (j : E → T) (ν : T → ℝ) (F : Flag E) (A : T) : ℝ := ∫ t in Ioi 0, ν (A ⊓ j (F t))

structure Term (j : E → T) (ν : T → ℝ) (L : Flag E → T → ℝ) : Prop where
  one : rk (⊤ : E) = 1
  copy : IsCopy j
  mono : Monotone ν
  fresh (e) : ν (j e) = ν ⊤ * rk e
  bot (F) : L F ⊥ = 0
  incr {F G A B} : Within 1 F → Within 1 G → F ≤ G → A ≤ B → L F B - L F A ≤ L G B - L G A
  level {s} (A) : 0 ≤ s → s ≤ 1 → |L (const s) A - s * ν A| ≤ s ^ 2 * ν A
  top {m F} : m ≤ 1 → Within m F → L F ⊤ ≤ F.mean * ν ⊤ + m ^ 2 * ν ⊤
  add {m F G} (A) : m ≤ 1 → Within m F → Within m G → L F A + dot j ν G A ≤ L (F + G) A + 2 * m ^ 2 * ν ⊤
  concave {m F a} (A) : m ≤ 1 → Within m F → 0 < a → a < 1 → a * L F A ≤ L (a • F) A + 2 * m ^ 2 * ν ⊤

def term (L : Flag E → T → ℝ) (w : ℝ) (F : Flag E) (A : T) : ℝ := L (w • F) A / w

def stepDiscrepancy (j : E → T) (ν : T → ℝ) (F : Flag E) (s : ℝ) (A : T) : ℝ := s * ν A + ν ⊤ * tail F s - dot j ν F A

def outside (ν : T → ℝ) (B C A : T) : ℝ := ν B - ν (A ⊓ B) + (ν A - ν (A ⊓ C))

variable {j : E → T} {ν : T → ℝ} {L : Flag E → T → ℝ} {F G : Flag E} {A B : T} {w s m : ℝ}

omit [CompleteSpace E] in
theorem falls_dot (c : IsCopy j) (mono : Monotone ν) (bot : ν ⊥ = 0) (f : Within 3 F) (A : T) : Falls fun t => ν (A ⊓ j (F t)) :=
  ⟨fun _ _ l => mono (inf_le_inf_left _ (c.mono (F.antitone l))), fun _ => bot ▸ mono bot_le, by
    simp [f.bot (t := 4) (by norm_num), c.bot, bot]⟩

omit [CompleteSpace E] [BoundedOrder T] in
theorem dot_smul (p : 0 < w) : dot j ν (w • F) A = w * dot j ν F A := by
  simpa [dot, Flag.smul_apply _ p, div_eq_inv_mul] using integral_comp_mul_left_Ioi (fun t => ν (A ⊓ j (F t))) 0 (inv_pos.2 p)

namespace Term
variable (h : Term j ν L)
include h

theorem zero : ν ⊥ = 0 := by simpa [h.copy.bot] using h.fresh ⊥
theorem nonneg (A) : 0 ≤ ν A := h.zero ▸ h.mono bot_le
theorem falls (f : Within 3 F) (A : T) : Falls fun t => ν (A ⊓ j (F t)) := falls_dot h.copy h.mono h.zero f A
theorem apply_zero (A) : L 0 A = 0 := by simpa using h.level A le_rfl zero_le_one

protected theorem const (A) (p : 0 ≤ s) (l : s ≤ 1) : |L (const s) A - s * ν A| ≤ s ^ 2 * ν ⊤ :=
  (h.level A p l).trans (mul_le_mul_of_nonneg_left (h.mono le_top) (sq_nonneg s))

theorem apply_mono (f : Within 1 F) : Monotone (L F) := fun _ _ l => by
  simpa [h.apply_zero] using h.incr ((Within.const le_rfl).mono zero_le_one) f f.nonneg l

theorem apply_le (f : Within w F) (l : w * 3 ≤ 1) (A) : L F A ≤ 4 / 3 * w * ν A := by
  have w1 : w ≤ 1 := by linarith
  have a := h.incr (f.mono w1) ((Within.const f.pos).mono w1) f.le (bot_le (a := A))
  simp only [h.bot] at a
  nlinarith [(abs_le.1 (h.level A f.pos w1)).2, mul_nonneg f.pos (h.nonneg A)]

theorem dot_fresh (f : Within m F) (e) : dot j ν F (j e) = ν ⊤ * F.meanOn e := by
  simp only [dot, ← h.copy.inf, h.fresh, f.meanOn_eq, integral_const_mul]

theorem outside_le (super : Super ν) (f : Within 3 F) (p : 0 ≤ s) {κ : ℝ} (k : 0 ≤ κ) (A) :
    κ * outside ν (j (F (s + κ))) (j (F (s - κ))) A ≤ stepDiscrepancy j ν F s A := by
  have g : Falls fun t => ν (⊤ ⊓ j (F t)) - ν (A ⊓ j (F t)) := by
    refine ⟨fun a b l => ?_, fun _ => sub_nonneg.2 (h.mono (by simp)), by simp [f.bot (t := 4) (by norm_num), h.copy.bot]⟩
    have le := h.copy.mono (F.antitone l)
    have := super (A ⊓ j (F a)) (j (F b))
    rw [inf_assoc, inf_eq_right.2 le] at this
    simp only [top_inf_eq]
    linarith [h.mono (sup_le (inf_le_right (a := A)) le)]
  have a := (g.step (le_add_of_nonneg_right k : s ≤ _)).1
  have b := setIntegral_nonneg (μ := volume) (measurableSet_Ioi (a := s + κ)) fun t _ => g.nonneg t
  rw [integral_sub ((h.falls f ⊤).integrableOn s) ((h.falls f A).integrableOn s)] at a
  simp only [top_inf_eq, h.fresh, integral_const_mul] at a b
  simp only [outside, stepDiscrepancy, tail, dot, h.fresh]
  have e : ν (A ⊓ j (F 0)) = ν A := by simp [f.top le_rfl, h.copy.top]
  rcases le_total (s - κ) 0 with l | l
  · have c := ((h.falls f A).step p).2
    simp only [e, f.top l, h.copy.top, inf_top_eq] at c ⊢
    linarith
  · have c := ((h.falls f A).step l).2
    have d := ((h.falls f A).step (sub_le_self s k)).2
    rw [e] at c
    linarith

variable (w0 : 0 < w) (w1 : w * 3 ≤ 1) (f : Within 3 F)
include w0 w1 f

theorem term_mono : Monotone (term L w F) := (h.apply_mono ((f.smul w0.le).mono w1)).div_const w0.le

theorem term_sub (l : A ≤ B) : term L w F B - term L w F A ≤ 3 * (ν B - ν A) + 18 * w * ν ⊤ := by
  have g := f.smul w0.le
  rw [term, term, ← sub_div, div_le_iff₀ w0]
  linarith [h.incr (g.mono w1) ((Within.const g.pos).mono w1) g.le l, (abs_le.1 (h.const A g.pos w1)).1, (abs_le.1 (h.const B g.pos w1)).2]

theorem term_le (p : 0 ≤ s) (A) : term L w F A ≤ s * ν A + ν ⊤ * tail F s + 27 * w * ν ⊤ := by
  rcases le_total 3 s with l | l
  · have := h.term_sub w0 w1 f (bot_le (a := A))
    rw [h.zero, term.eq_1 _ _ _ ⊥, h.bot, zero_div] at this
    nlinarith [h.nonneg A, h.nonneg ⊤, tail_nonneg F s]
  have c := (Within.const (E := E) p).mono l
  have g := (f.sup c).smul w0.le
  have a := h.incr ((f.smul w0.le).mono w1) (g.mono w1) (comp_mono _ le_sup_left) (bot_le (a := A))
  have b := h.incr ((c.smul w0.le).mono w1) (g.mono w1) (comp_mono _ le_sup_right) (le_top (a := A))
  have t := h.top w1 g
  have k (A) := abs_le.1 ((h.const A (mul_nonneg w0.le p) (by nlinarith)).trans
    (show _ ≤ (w * 3) ^ 2 * ν ⊤ by have := h.nonneg ⊤; gcongr))
  simp only [h.bot, smul_const w0.le, mean_smul _ w0.le, mean_sup_const, h.one] at a b t
  rw [term, div_le_iff₀ w0]
  linarith [(k A).2, (k ⊤).1]

theorem term_add (g : Within 3 G) (A) : term L w F A + dot j ν G A ≤ term L w (F + G) A + 18 * w * ν ⊤ := by
  have := div_le_div_of_nonneg_right (h.add A w1 (f.smul w0.le) (g.smul w0.le)) w0.le
  rw [dot_smul w0, ← Flag.smul_add _ _ w0.le] at this
  refine le_of_eq_of_le ?_ (this.trans_eq ?_) <;> rw [term] <;> field_simp
  ring

theorem dot_le (A) : dot j ν F A ≤ term L w F A + 18 * w * ν ⊤ := by
  simpa [term, h.apply_zero] using h.term_add w0 w1 ((Within.const le_rfl).mono zero_le_three) f A

omit w1 in
theorem term_anti {w' : ℝ} (l : w < w') (w1 : w' * 3 ≤ 1) (A) : term L w' F A ≤ term L w F A + 18 * w' ^ 2 / w * ν ⊤ := by
  have p := w0.trans l
  have := div_le_div_of_nonneg_right (h.concave A w1 (f.smul p.le) (div_pos w0 p) ((div_lt_one p).2 l)) w0.le
  rw [Flag.smul_smul _ (div_pos w0 p).le p.le, div_mul_cancel₀ _ p.ne'] at this
  refine le_of_eq_of_le ?_ (this.trans_eq ?_) <;> rw [term] <;> field_simp
  ring

theorem liouville {H : T → ℝ} {η ε d : ℝ} {n : ℕ} (mesh : Mesh η n) (super : Super fun A => term L w F A - H A) (bot : H ⊥ = 0)
    (low : ∀ A, -ε ≤ H A) (fresh : ∀ e, H (j e) ≤ ε) (d0 : 0 ≤ d)
    (mod : ∀ e e', ν (A ⊓ j e ⊔ j e') + ν (A ⊓ j e ⊓ j e') ≤ ν (A ⊓ j e) + ν (j e') + d) :
    term L w F A - H A ≤ dot j ν F A + η * ν ⊤ + n * (4 * d + 45 * w * ν ⊤ + 2 * ε) := by
  let C (t : ℝ) := A ⊓ j (F t)
  have η0 := mesh.pos
  have key (k : ℕ) (l : k ≤ n) : term L w F A - H A ≤ term L w F (C (η * k)) - H (C (η * k)) - η * (k + 1) * ν (C (η * k)) +
      ∑ a ∈ .range k, η * ν (C (η * (a + 1))) + η * ν A + k * (4 * d + 45 * w * ν ⊤ + 2 * ε) := by
    induction k with
    | zero => simp [C, f.top le_rfl, h.copy.top]
    | succ k ih =>
      have s := mesh.mem l
      have e : C (η * k) ⊓ j (F (η * (k + 1))) = C (η * (k + 1)) := by
        rw [inf_assoc, inf_eq_right.2 (h.copy.mono (F.antitone (by linarith)))]
      have a := super (C (η * k)) (j (F (η * (k + 1))))
      have b := mul_le_mul_of_nonneg_left (mod (F (η * k)) (F (η * (k + 1)))) s.1
      have c := h.dot_le w0 w1 f (j (F (η * (k + 1))))
      rw [e] at a b
      rw [h.fresh] at b
      rw [h.dot_fresh f, meanOn_self] at c
      rw [Finset.sum_range_succ, Nat.cast_succ]
      linarith [ih (by omega), h.term_le w0 w1 f s.1 (C (η * k) ⊔ j (F (η * (k + 1)))), low (C (η * k) ⊔ j (F (η * (k + 1)))),
        fresh (F (η * (k + 1))), mul_le_mul_of_nonneg_right s.2 d0]
  have k := key n le_rfl
  rw [mesh.eq, show C 4 = ⊥ by simp [C, f.bot (t := 4) (by norm_num), h.copy.bot], bot, h.zero, term.eq_1 _ _ _ ⊥, h.bot, zero_div] at k
  rw [dot]
  linarith [((h.falls f A).riemann mesh).1, mul_le_mul_of_nonneg_left (h.mono (le_top (a := A))) η0.le]

end Term
end FiniteCoverTheory.Pack
