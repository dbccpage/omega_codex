import Gln.GaussianModel.Foundations.Slopes.TensorSlopes02
import Gln.GaussianModel.Foundations.CurveSquare.Smoothing.SupermodularMaxima

namespace FiniteCoverTheory.Diffusion.Marginal
open GaussianFoundations MeasureTheory Set Filter

variable {L : Lin} [World L] {S : Set Site} {U' U A B X X' : L.Sub Unit} {f G : L.Sub Unit → ℝ} {V : ℝ → L.Sub Unit} {m η u v K : ℝ}

theorem piece (q : IsSubbundlePair B A) (hη : 0 ≤ η) (hK : 0 ≤ K) (hv : 0 ≤ v) (top : step B A K = B) (bot : step B A (-K) = A)
    (cut : ∀ t s, t ≤ s → G (step B A t) - G (step B A s) ≤ s * (f (step B A t) - f (step B A s)))
    (up : ∀ t, f (step B A t) - η * ht (step B A t) - v * rk (step B A t) ≤ f B - η * ht B - v * rk B)
    (low : f B - η * ht B - u * rk B ≤ f A - η * ht A - u * rk A) : G A - G B ≤ v * (ht B - ht A) + K * (v - u) * (rk A - rk B) := by
  let F (c t : ℝ) := t * (f (step B A t) - f B - c) - G (step B A t) + v * h0 B A (-t)
  have key {a b : ℝ} (c : ℝ) (l : a ≤ b) (h : ∀ t, a ≤ t → t ≤ b → ht (step B A t) ≤ c) : F (η * (c - ht B)) b ≤ F (η * (c - ht B)) a :=
    HarderNarasimhanLattice.le_of_increments (m := fun t => -v * rk (step B A t)) l fun t s a l b => by
      have h₁ := mul_le_mul_of_nonneg_left (h0_add_le q (-s) (-t)) hv
      have h₂ := mul_le_mul_of_nonneg_left (add_le_add (up t) (mul_le_mul_of_nonneg_left (h t a (l.trans b)) hη)) (sub_nonneg.2 l)
      simp only [F, neg_neg] at h₁ ⊢
      linarith [cut t s l]
  have h₁ := key (ht B) hK fun t a _ => by nlinarith [ht_step_le_left q t, rk_mono (le_step q t)]
  have h₂ := key (ht A) (neg_nonpos.2 hK) fun t _ b => by nlinarith [ht_step_le_right q t, rk_mono (step_le q t)]
  simp only [F, h0_step q, top, bot] at h₁ h₂
  linarith [mul_le_mul_of_nonneg_left low hK]

structure Within (S : Set Site) (U' U X : L.Sub Unit) : Prop where
  on : On S X
  ge : U' ≤ X
  le : X ≤ U

namespace Within
variable (x : Within S U' U X) (y : Within S U' U X')
include x y
theorem sup : Within S U' U (X ⊔ X') := ⟨(On S).sup x.on y.on, le_sup_of_le_left x.ge, sup_le x.le y.le⟩
theorem inf : Within S U' U (X ⊓ X') := ⟨(On S).inf x.on y.on, le_inf x.ge y.ge, inf_le_of_left_le x.le⟩
protected theorem step (q : IsSubbundlePair X X') (t : ℝ) : Within S U' U (step X X' t) :=
  ⟨on_step q x.on y.on t, x.ge.trans (le_step q t), (step_le q t).trans y.le⟩
end Within

theorem isClosed_within : IsClosed {X | Within S U' U X} := by
  have : IsClosed {X : L.Sub Unit | On S X} := On.closed S Unit
  convert this.inter (isClosed_Icc (a := U') (b := U))
  exact Set.ext fun _ => ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

structure Weight (S : Set Site) (U' U : L.Sub Unit) (m : ℝ) (f : L.Sub Unit → ℝ) : Prop where
  subq : IsSubbundlePair U' U
  bot : Within S U' U U'
  top : Within S U' U U
  nonneg : 0 ≤ m
  cont : Continuous f
  mono : Monotone f
  super {X X' : L.Sub Unit} : Within S U' U X → Within S U' U X' → f X + f X' ≤ f (X ⊔ X') + f (X ⊓ X')
  lip {X X' : L.Sub Unit} : Within S U' U X' → Within S U' U X → X' ≤ X → f X - f X' ≤ m * (rk X - rk X')

def Bound (S : Set Site) (U' U : L.Sub Unit) (m : ℝ) (f G : L.Sub Unit → ℝ) : Prop :=
  ∀ {X' X}, Within S U' U X' → Within S U' U X → IsSubbundlePair X' X → ∀ a, G X - G X' ≤ a * (f X - f X') + h0 X' X (-a) * m

structure Best (S : Set Site) (U' U : L.Sub Unit) (f : L.Sub Unit → ℝ) (η : ℝ) (V : ℝ → L.Sub Unit) : Prop where
  pos : 0 < η
  anti : Antitone V
  mem (u : ℝ) : Within S U' U (V u)
  bdl (u : ℝ) : Bdl (V u)
  max (u : ℝ) {X : L.Sub Unit} : Within S U' U X → Bdl X → f X - η * ht X - u * rk X ≤ f (V u) - η * ht (V u) - u * rk (V u)

theorem Weight.exists_best (w : Weight S U' U m f) (p : 0 < η) : ∃ V, Best S U' U f η V := by
  let T : Super (L.Sub Unit) :=
    { P X := Within S U' U X ∧ Bdl X
      d X := f X - η * ht X
      nonempty := ⟨U, w.top, w.subq.2⟩
      sup x y := ⟨x.1.sup y.1, Bdl.sup x.2 y.2⟩
      inf x y := ⟨x.1.inf y.1, Bdl.inf x.2 y.2⟩
      super x y := by nlinarith [w.super x.1 y.1, ht_sup_add_inf x.2 y.2]
      bounded := ⟨f U, fun X x => by nlinarith [w.mono x.1.le, ht_nonneg x.2]⟩
      closed c := isClosed_iff_frequently.2 fun X h => by
        have ⟨b, l⟩ := bdl_and_height_le_of_tendsto tendsto_id (((w.cont.tendsto X).sub_const c).div_const η)
          (h.mono fun Z z => ⟨z.1.2, (le_div_iff₀' p).2 (le_sub_comm.1 z.2)⟩)
        exact ⟨⟨isClosed_iff_frequently.1 isClosed_within X (h.mono fun _ z => z.1.1), b⟩, le_sub_comm.1 ((le_div_iff₀' p).1 l)⟩ }
  refine ⟨fun u => T.best (-u), p, fun _ _ l => T.best_mono (neg_le_neg l), fun _ => (T.best_mem _).1, fun _ => (T.best_mem _).2, fun u X x b => ?_⟩
  have : f X - η * ht X + _ ≤ f (T.best (-u)) - η * ht (T.best (-u)) + _ := (T.le_H ⟨x, b⟩ (-u)).trans_eq (T.H_eq _)
  linarith

namespace Best
variable (b : Best S U' U f η V) (w : Weight S U' U m f)
include b w

theorem antitoneOn (hK : m ≤ η * K) : AntitoneOn (fun u => ht (V u) + K * rk (V u)) (Iic m) := fun u _ v (hv : v ≤ m) l =>
  le_of_mul_le_mul_left (by
    linarith [b.max v (b.mem u) (b.bdl u), w.mono (b.anti l), mul_le_mul_of_nonneg_right (hv.trans hK) (sub_nonneg.2 (rk_mono (b.anti l)))]) b.pos

theorem integrable (hu : u ≤ m) (hv : v ≤ m) : IntervalIntegrable (fun u => ht (V u)) volume u v := by
  have h : IntervalIntegrable _ volume u v :=
    ((b.antitoneOn w (mul_div_cancel₀ m b.pos.ne').ge).mono fun _ h => h.2.trans (sup_le hu hv)).intervalIntegrable
  simpa using h.sub ((Antitone.intervalIntegrable (u := fun u => rk (V u)) fun _ _ l => rk_mono (b.anti l)).const_mul (m / η))

variable (g : Bound S U' U m f G)
include g

theorem piece_le (hK : m < η * K) (hu : 0 ≤ u) (l : u ≤ v) (hv : v ≤ m) :
    G (V u) - G (V v) ≤ v * (ht (V v) - ht (V u)) + K * (v - u) * (rk (V u) - rk (V v)) := by
  have q : IsSubbundlePair (V v) (V u) := ⟨b.bdl v, b.bdl u, b.anti l⟩
  have s := (b.mem v).step (b.mem u) q
  have M u t := b.max u (s t) (bundle_step q t)
  refine piece q b.pos.le (by nlinarith [w.nonneg, b.pos]) (hu.trans l) (eq_of_le_of_rk_le (le_step q K) ?_).symm
    (eq_of_le_of_rk_le (step_le q _) ?_) (fun t r l => ?_) (M v) (b.max u (b.mem v) (b.bdl v))
  · refine le_of_mul_le_mul_left (a := η * K - v) ?_ (by linarith)
    linarith [M v K, w.mono (le_step q K), mul_le_mul_of_nonneg_left (ht_step_le_left q K) b.pos.le]
  · refine le_of_mul_le_mul_left (a := η * K + u - m) ?_ (by linarith)
    linarith [M u (-K), w.lip (s (-K)) (b.mem u) (step_le q _), mul_le_mul_of_nonneg_left (ht_step_le_right q (-K)) b.pos.le]
  · simpa only [((slopesLe_step q r).sub (step_le q t)).h0_eq (subquotient_step_step_of_le q l) (add_neg_cancel r).le, zero_mul, add_zero]
      using g (s r) (s t) (subquotient_step_step_of_le q l) r

theorem integral_le : ∫ u in 0..m, ht (V u) ≤ m * ht U' - (G U - G U') := by
  obtain ⟨K, hK⟩ : ∃ K, m < η * K := ⟨(m + 1) / η, by rw [mul_div_cancel₀ _ b.pos.ne']; linarith⟩
  have k : 0 ≤ K := by nlinarith [w.nonneg, b.pos]
  have middle := HarderNarasimhanLattice.le_of_increments (f := fun u => (∫ t in 0..u, ht (V t)) - G (V u) - u * ht (V u)) (m := fun u => -2 * K * rk (V u)) w.nonneg
    fun u v hu l hv => by
      have i := b.integrable w (l.trans hv) hv
      have := intervalIntegral.integral_mono_on l i (intervalIntegrable_const (c := ht (V u) + K * (rk (V u) - rk (V v)))) fun t h => by
        linarith [show _ + _ ≤ _ + _ from b.antitoneOn w hK.le (l.trans hv) (h.2.trans hv) h.1, mul_le_mul_of_nonneg_left (rk_mono (b.anti h.2)) k]
      rw [intervalIntegral.integral_const, smul_eq_mul] at this
      linarith [b.piece_le w g hK hu l hv, intervalIntegral.integral_add_adjacent_intervals (b.integrable w w.nonneg (l.trans hv)) i]
  have q : IsSubbundlePair U' (V m) := ⟨w.subq.1, b.bdl m, (b.mem m).ge⟩
  have r : IsSubbundlePair (V 0) U := ⟨b.bdl 0, w.subq.2, (b.mem 0).le⟩
  have s := w.bot.step (b.mem m) q 0
  have top : ht (V m) ≤ ht (step U' (V m) 0) :=
    le_of_mul_le_mul_left (by linarith [b.max m s (bundle_step q 0), w.lip s (b.mem m) (step_le q 0)]) b.pos
  have bot : ht (V 0) ≤ ht (step (V 0) U 0) :=
    le_of_mul_le_mul_left (by linarith [b.max 0 ((b.mem 0).step w.top r 0) (bundle_step r 0), w.mono (le_step r 0)]) b.pos
  have h₁ := g w.bot (b.mem m) q 0
  have h₂ := g (b.mem 0) w.top r 0
  simp only [h0_step q, h0_step r, intervalIntegral.integral_same] at h₁ h₂ middle
  linarith [mul_le_mul_of_nonneg_left (add_le_add top bot) w.nonneg]

end Best
end FiniteCoverTheory.Diffusion.Marginal
