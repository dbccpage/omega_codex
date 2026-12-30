import Gln.GaussianModel.AllRanks.Ample.Standard
noncomputable section
namespace Grand.Ample.Inner
open Limit Entry Tube Real MeasureTheory
open scoped SchwartzMap
variable {n : ℕ} {ι P : Type} [Places n P] {R r b : ι → ℝ} {N : ι → Window} {χ : ∀ i, AtomicBall n (N i) → ℝ}

theorem massOf_smul (c : ℝ) (φ : 𝓢(Euc (Fin n), ℝ)) : massOf (c • φ : 𝓢(Euc (Fin n), ℝ)) = fun u b q => c * massOf φ u b q := by
  ext u b q; simp [massOf, integral_const_mul, mul_left_comm]

def massProfile (N : Window) (φ : Test (Fin n) ℝ) (a : N.Cell n) : Profile n := massOf (φ.slice (N.lift a))

theorem size_slice (φ : Test (Fin n) ℝ) (y k) : Schwartz.size k (φ.slice y) ≤ φ.seminorm k := Test.seminorm_le_iff.1 le_rfl y

theorem controlled_mass (hn : n ≠ 0) (φ : ι → Test (Fin n) ℝ) : Controlled R (fun i => massProfile (N i) (φ i)) fun l i => (φ i).seminorm l where
  mono _ _ _ := Test.seminorm_mono _
  nonneg _ _ := Test.seminorm_nonneg ..
  smooth := (smooth_massOf hn).imp fun l H _ S c e _ h a => by
    simp only [massProfile, ← massOf_smul]
    exact H (h.of_nonneg (fun _ => Schwartz.size_nonneg ..) fun k => by grw [Schwartz.size_smul, size_slice]; rfl)
  decay K := (decay_massOf n K).imp fun C ⟨p, H⟩ => ⟨p, fun k l i a ρ one => (H k l _ ρ (by positivity)).mono (by grw [size_slice])⟩

theorem Controlled.smoothCells {F : ∀ i, (N i).Cell n → Profile n} {s} (h : Controlled R F s) (H : ∀ l, Bounded R (s l)) : SmoothCells R F :=
  let ⟨l, h⟩ := h.smooth; by simpa using h R 1 (fun i => i) .self (by simpa using H l)

def zeroProfile (N : Window) (r : ℝ) (g : Matrix (Fin n) (Fin n) ℝ → ℝ) (a : N.Cell n) : Profile n :=
  trunc (2 * big r ^ 2)⁻¹ fun _ _ q => (if a = 0 then 1 else 0) * g q

theorem lt_of_zeroProfile {N r g a u b} {q : Matrix (Fin n) (Fin n) ℝ} (h : zeroProfile N r g a u b q ≠ 0) : big r ^ 2 * (b + ‖u‖ ^ 2) < 1 := by
  have := big_pos r
  exact (mul_lt_mul_of_pos_left (lt_of_hat (by positivity) (left_ne_zero_of_mul h)) (by positivity)).trans_eq (by field_simp)

theorem theta_zeroProfile {N r} {B : AtomicBall n N} (p : 0 < r) (h : Moderate r B) {r'} (l : r ≤ r') (g) : thetaOf (zeroProfile N r' g) B = g B.q' := by
  obtain ⟨j, f, rfl⟩ := B.exists_frame
  rw [thetaOf, AtomicBall.theta_ball, tsum_eq_single 0]
  · simp [zeroProfile, trunc, BallForms.quad]
  refine fun a => not_imp_comm.1 fun k => ?_
  have e := (len_eq_zero f).1 (of_not_not fun e => (lt_of_zeroProfile k).not_ge (((moderate_ball f (big_pos r')).1 (moderate_mono h p (l.trans (le_big _)))).2 a e))
  exact Prod.ext e (by simpa [e, ← Pi.zero_def] using (ite_ne_right_iff.1 (left_ne_zero_of_mul (right_ne_zero_of_mul k))).1)

theorem decay_zeroProfile {k ρ η} (l : 1 ≤ ρ) (p : 0 ≤ η) (N r g a) : Decay (n := n) k ρ η (zeroProfile N r g a) := fun u b q _ _ h => by
  rw [of_not_not fun k : zeroProfile N r g a u b q ≠ 0 => (lt_of_zeroProfile k).not_ge (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (one_le_big r))
    ((one_le_mul_of_one_le_of_one_le l (one_le_pow₀ (by simp))).trans h))]
  simpa

theorem smooth_zeroProfile (hr : Bounded R r) {g : ι → Matrix (Fin n) (Fin n) ℝ → ℝ} (h : Smooth R fun i _ _ => g i) : SmoothCells R fun i => zeroProfile (N i) (r i) (g i) :=
  fun _ => .trunc (fun _ _ _ _ _ _ _ a => (h a).smul (.ite (.const _) (.const _))) (by simpa only [inv_inv] using (Bounded.const 2).mul (hr.big.pow 2))

theorem moderate_earlier {c : Chain n} {N : Window} {r t t'} (m : t' ∈ c.times N.mod) (l : t ≤ t') (h : Moderate r (c.ball N t')) : Moderate r (c.ball N t) := by
  obtain ⟨A⟩ : Nonempty (Atoms c N) := inferInstance
  obtain ⟨a, b⟩ := (A.moderate_iff m).1 h
  refine (A.moderate_iff (c.isLowerSet_times _ l m)).2 ⟨(spread_mono c l).trans a, fun a k f => (b a (fun s ne => (k s ne).trans l) f).trans ?_⟩
  have := c.z_nonneg
  unfold Atoms.length Atoms.quad; split_ifs <;> gcongr

structure OfBlur (g : ι → Matrix (Fin n) (Fin n) ℝ → ℝ) (s : ℕ → ι → ℝ) : Prop where
  mono (i) : Monotone (s · i)
  nonneg (l i) : 0 ≤ s l i
  smooth : ∃ l, ∀ {κ : Type} (S c : κ → ℝ) (e : κ → ι), (Bounded S fun k => |c k| * s l (e k)) → Smooth S fun k _ _ q => c k * g (e k) q
  near : ∃ l, ∃ C > 0, ∀ i {N} (B : AtomicBall n N), |g i B.q' - g i 0| ≤ C * s l i * √B.q'.trace

theorem ofBlur_one : OfBlur (n := n) (fun (_ : ι) _ => 1) fun _ _ => 1 :=
  ⟨fun _ => monotone_const, by simp, ⟨0, fun _ _ _ h _ _ _ _ _ _ _ _ => .const (h.mono (by simp))⟩, 0, 1, by simp⟩

theorem ofBlur_zeroMass (hn : n ≠ 0) (φ : ι → 𝓢(Euc (Fin n), ℝ)) : OfBlur (fun i q => ∫ v, φ i v ∂BallForms.gauss q) fun l i => Schwartz.size l (φ i) where
  mono _ _ _ := Schwartz.size_mono _
  nonneg _ _ := Schwartz.size_nonneg ..
  smooth := (smooth_massOf hn).imp fun l H _ S c e h _ _ _ A _ _ _ a => (H (φ := fun k => c k • φ (e k)) (h.congr fun _ => by rw [Schwartz.size_smul]; rfl) (u := fun _ _ => 0)
    ⟨fun _ => A.zero, A.zero, a.blur, fun _ _ _ => le_rfl, a.psd⟩).congr (by simp [massOf, integral_const_mul])
  near := let ⟨l, C, p, H⟩ := HodgeSignConclusion.zeroMass_le n; ⟨l, C, p, fun i _ B => by simpa [AtomicBall.zeroMass] using (H B (φ i)).2⟩

namespace OfBlur
variable {g : ι → Matrix (Fin n) (Fin n) ℝ → ℝ} {s : ℕ → ι → ℝ}

theorem controlled (h : OfBlur g s) (hr : Bounded R r) : Controlled R (fun i => zeroProfile (N i) (r i) (g i)) s :=
  ⟨h.mono, h.nonneg, h.smooth.imp fun l H _ S c e hS k => by
    convert smooth_zeroProfile (N := fun k => N (e k)) ((hr.comp e).trans hS) (H S c e k) using 6
    simp only [zeroProfile, trunc]; ring,
    fun K => ⟨1, one_pos, fun _ _ i _ _ l => decay_zeroProfile l (by have := h.nonneg (4 * K) i; positivity) _ _ _ _⟩⟩

theorem exists_radius (hχ : Basic R N χ) (hr : Bounded R r) : ∃ m, Bounded R m ∧ (∀ i, r i ≤ m i) ∧ ∀ i B g, χ i B * thetaOf (zeroProfile (N i) (m i) g) B = χ i B * g B.q' :=
  let ⟨_, hm, p, H⟩ := hχ.moderate
  ⟨_, hr.max hm, fun _ => le_max_left .., fun i B g => mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun k => theta_zeroProfile (p i) (H i B k) (le_max_right ..) g)⟩

variable (P) in
theorem tameLE (h : OfBlur g s) (hχ : Basic R N χ) : (∀ i (p : P), Converges (chain p) (N i) fun B => χ i B * g i B.q') ∧
    ∀ k, ∃ l D : ℕ, ∀ i, TameLE k (fun p : P => (chain p).total (N i) fun B => χ i B * g i B.q') (big (R i) ^ D * s l i) := by
  obtain ⟨m, hm, -, e⟩ := exists_radius hχ (.const 0)
  simpa only [e] using (h.controlled hm).tameLE P hχ

theorem isAmple (h : OfBlur g s) (hs : ∀ l, Bounded R (s l)) (hχ : Basic R N χ) (N₀) {ψ : 𝓢(Euc (Fin n), ℝ)} (ψ0 : ∀ u, 0 ≤ ψ u) (ψ1 : 0 < ψ 0) (hr : Bounded R r) :
    IsAmple R N₀ ψ r χ (fun i (_ : P) t => g i 0 * t) fun i p => (chain p).total (N i) fun B => χ i B * g i B.q' := by
  obtain ⟨m, hm, le, e⟩ := exists_radius hχ hr
  obtain ⟨l, C, C0, near⟩ := h.near
  simp only [← e]
  refine Inner.isAmple hχ N₀ ψ0 ψ1 hr ((h.controlled hm).smoothCells hs) (.const 1) (fun _ _ => ⟨0, fun _ _ => decay_zeroProfile le_rfl (by simp) _ _ _ _⟩)
    ((((Bounded.const C).mul (hs l)).mul hr).mul (.const 2)) fun i p t mem c T H => ?_
  have := h.nonneg l i
  have := c.pos
  replace H : HasTotal ((Set.Iic t).indicator fun t => g i ((chain p).ball (N i) t).q' - g i 0) 0 (T - g i 0 * t) := (H.sub ((hasTotal_step t).mul (g i 0))).congr
    (fun u => by by_cases k : u ≤ t <;> [simp [k, theta_zeroProfile c.pos (moderate_earlier mem k c.moderate) (le i)]; simp [k]]) (by simp [zeroProfile, trunc]) rfl
  rw [← H.2]
  rcases (chain p).z_nonneg.eq_or_lt' with z | z
  · simp [Entry.q'_ball, blur_of_sharp z, Limit.z, z]
  have K := (hasTotal_peak z t).mul (C * s l i * r i)
  rw [← norm_eq_abs]
  refine (norm_integral_le_of_norm_le K.1 (.of_forall fun u => ?_)).trans_eq (K.2.trans (by ring))
  by_cases k : u ≤ t
  swap; · simp [k]; positivity
  have a := c.moderate.1
  rw [Entry.q'_ball, ← spread] at a
  simp only [Set.indicator_of_mem (Set.mem_Iic.2 k), mul_zero, zero_mul, sub_zero, norm_eq_abs]
  grw [near, Entry.q'_ball, ← spread, spread_eq _ u t, a, peak_of_le k]; linarith
end OfBlur
end Grand.Ample.Inner
