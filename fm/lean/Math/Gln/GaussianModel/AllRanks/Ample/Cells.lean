import Gln.GaussianModel.AllRanks.Ample.Balls
import Gln.GaussianModel.AllRanks.Ample.Smooth
noncomputable section
namespace Grand.Ample.Inner
open Limit Tube Entry Matrix
variable {n j : ℕ}

section
variable {N : Window} {ℓ ℓ' : ℝ} {B : AtomicBall n N} {f : FramedBall n N j} {a b : f.Atom} {c : N.Cell n} {g : Euc (Fin n) → ℝ → ℝ}

def Apart (ℓ : ℝ) (B : AtomicBall n N) : Prop := ∀ j (f : FramedBall n N j), f.ball = B → ∀ a, (f.addr a).2 = 0 → len f a ≤ 4 * ℓ → a = 0

theorem Apart.mono (h : Apart ℓ B) (l : ℓ' ≤ ℓ) : Apart ℓ' B := fun j f e a z k => h j f e a z (by linarith)

theorem Apart.eq (h : Apart ℓ f.ball) (ha : len f a ≤ ℓ) (hb : len f b ≤ ℓ) (e : (f.addr a).2 = (f.addr b).2) : a = b :=
  sub_eq_zero.1 (h j f rfl _ (by rw [map_sub, Prod.snd_sub, e, sub_self]) (by linarith [len_sub_le f a b]))

def thetaOf (F : N.Cell n → Profile n) (B : AtomicBall n N) : ℝ := B.theta fun x b => F x.2 x.1 b B.q'

def trunc (ℓ : ℝ) (F : Profile n) : Profile n := fun u b q => hat ((b + ‖u‖ ^ 2) / ℓ) * F u b q

theorem hat_div_one {x} (h : 0 ≤ x) (l : x ≤ ℓ) : hat (x / ℓ) = 1 := hat_eq_one (div_nonneg h (h.trans l)) (div_le_one_of_le₀ l (h.trans l))

theorem lt_of_hat {x} (p : 0 < ℓ) (h : hat (x / ℓ) ≠ 0) : x < 2 * ℓ := lt_of_not_ge fun l => h (hat_eq_zero ((le_div_iff₀ p).2 l))

def cellSum (ℓ : ℝ) (g : Euc (Fin n) → ℝ → ℝ) (c : N.Cell n) : AtomicBall n N → ℝ :=
  thetaOf fun a => trunc ℓ fun u b _ => (if a = c then 1 else 0) * g u b

theorem cellSum_ball : cellSum ℓ g c f.ball = ∑' a, hat (len f a / ℓ) * ((if (f.addr a).2 = c then 1 else 0) * g (f.addr a).1 (f.quad (f.coord a))) := rfl

theorem count_nonneg (ℓ) (c : N.Cell n) (B) : 0 ≤ cellSum ℓ 1 c B := by
  obtain ⟨j, f, rfl⟩ := B.exists_frame
  rw [cellSum_ball]; exact tsum_nonneg fun _ => mul_nonneg (hat_nonneg _) (by split_ifs <;> simp)

theorem exists_of_cellSum (p : 0 < ℓ) (h : cellSum ℓ g c f.ball ≠ 0) : ∃ a, (f.addr a).2 = c ∧ len f a < 2 * ℓ :=
  (not_forall.1 fun k => h (cellSum_ball.trans ((tsum_congr k).trans tsum_zero))).imp fun _ k =>
    ⟨(ite_ne_right_iff.1 (left_ne_zero_of_mul (right_ne_zero_of_mul k))).1, lt_of_hat p (left_ne_zero_of_mul k)⟩

theorem Apart.cellSum (h : Apart (2 * ℓ) f.ball) (p : 0 < ℓ) (e : (f.addr a).2 = c) (l : len f a ≤ ℓ) (g) :
    cellSum ℓ g c f.ball = g (f.addr a).1 (f.quad (f.coord a)) := by
  rw [cellSum_ball, tsum_eq_single a fun b => not_imp_comm.1 fun k => h.eq (lt_of_hat p (left_ne_zero_of_mul k)).le (by linarith)
    ((ite_ne_right_iff.1 (left_ne_zero_of_mul (right_ne_zero_of_mul k))).1.trans e.symm), hat_div_one (len_nonneg f a) l, ite_eq_left e, one_mul, one_mul]

theorem cell_mem_tors (h : a.1 = 0) : (f.addr a).2 ∈ f.tors := by simp [h, ← Pi.zero_def]

theorem cell_tors (t : f.tors) : (f.addr (0, t)).2 = t := by simp [← Pi.zero_def]

open Classical in
theorem Apart.count_tors (h : Apart 1 B) (c) : Inner.cellSum (2 * N.size ^ 2 : ℝ)⁻¹ 1 c B = if c ∈ B.tors then 1 else 0 := by
  obtain ⟨j, f, rfl⟩ := B.exists_frame
  have := one_le_size N
  have e : 2 * (2 * N.size ^ 2 : ℝ)⁻¹ = 1 / N.size ^ 2 := by field_simp
  split_ifs with k
  · exact (h.mono (e.trans_le (div_le_one_of_le₀ (one_le_pow₀ this) (by positivity)))).cellSum (by positivity) (cell_tors ⟨c, k⟩)
      (((len_eq_zero f).2 rfl).trans_le (by positivity)) 1
  by_contra ne
  obtain ⟨a, rfl, l⟩ := exists_of_cellSum (by positivity) ne
  rw [e, lt_div_iff₀ (by positivity)] at l
  exact k (cell_mem_tors ((smul_eq_zero.1 (congrArg Prod.fst (h j f rfl (N.size • a) (by rw [map_nsmul]; ext; simp) (by rw [len_smul]; linarith)))).resolve_left (NeZero.ne N.size)))
end

variable {ι X : Type} {R ε ℓ ℓ' : ι → ℝ} {T : ι → Set X} {N : ι → Window}

def SmoothCells (R : ι → ℝ) (F : ∀ i, (N i).Cell n → Profile n) : Prop := ∀ a : ∀ i, (N i).Cell n, Smooth R fun i => F i (a i)

theorem Smooth.trunc {F : ι → Profile n} (h : Smooth R F) (hl : Bounded R fun i => (ℓ i)⁻¹) : Smooth R fun i => trunc (ℓ i) (F i) :=
  fun _ _ _ _ _ _ _ a => ((a.quad.add a.norm_sq).mul (.const hl)).hat.mul (h a)

structure Record (A : Alg R ε T) (ℓ : ι → ℝ) (B : ∀ i, X → AtomicBall n (N i)) : Prop where
  size : Bounded R fun i => ((N i).size : ℝ)
  apart (i) : ∀ x ∈ T i, Apart (ℓ i) (B i x)
  blur (k l) : A.Mem fun i x => (B i x).q' k l
  theta {F : ∀ i, (N i).Cell n → Profile n} : SmoothCells R F → (∀ i a u b q, F i a u b q ≠ 0 → b + ‖u‖ ^ 2 < ℓ i) → A.Mem fun i x => thetaOf (F i) (B i x)

namespace Record
variable {A : Alg R ε T} {B : ∀ i, X → AtomicBall n (N i)}
theorem mono (h : Record A ℓ B) (l : ∀ i, ℓ' i ≤ ℓ i) : Record A ℓ' B :=
  ⟨h.size, fun i x m => (h.apart i x m).mono (l i), h.blur, fun s k => h.theta s fun i a u b q e => (k i a u b q e).trans_le (l i)⟩

theorem card (h : Record A ℓ B) : Bounded R fun i => (Fintype.card ((N i).Cell n) : ℝ) := by simpa using h.size.pow n

theorem cellSum (h : Record A ℓ B) (p : ∀ i, 0 < ℓ' i) (hl : Bounded R fun i => (ℓ' i)⁻¹) (l : ∀ i, 2 * ℓ' i ≤ ℓ i) {g : Euc (Fin n) → ℝ → ℝ}
    (hg : Smooth R fun _ u b _ => g u b) (c : ∀ i, (N i).Cell n) : A.Mem fun i x => cellSum (ℓ' i) g (c i) (B i x) :=
  h.theta (fun _ => .trunc (fun _ _ _ _ _ _ _ a => (hg a).smul (.ite (.const _) (.const _))) hl)
    fun i _ _ _ _ k => (lt_of_hat (p i) (left_ne_zero_of_mul k)).trans_le (l i)

theorem tors (h : Record A ℓ B) (l : ∀ i, 1 ≤ ℓ i) (F : ∀ i, AddSubgroup ((N i).Cell n) → ℝ) {b : ι → ℝ} (hb : Bounded R b) (H : ∀ i t, |F i t| ≤ b i) :
    A.Mem fun i x => F i (B i x).tors :=
  .discrete h.card (p := fun i c x => c ∈ (B i x).tors) (fun c => (h.cellSum (ℓ' := fun i => (2 * (N i).size ^ 2 : ℝ)⁻¹)
      (fun i => by have := one_le_size (N i); positivity) (by simpa only [inv_inv] using (Bounded.const 2).mul (h.size.pow 2))
      (fun i => (mul_inv_le_one_of_le₀ (by nlinarith [one_le_size (N i)]) (by positivity)).trans (l i)) (g := 1) (fun _ _ _ _ _ _ _ _ => .const (.const 1)) c).congr
      fun i x m => ((h.apart i x m).mono (l i)).count_tors _)
    (.of_bounded hb fun i _ _ l _ _ => (H i _).trans l) fun _ _ _ _ _ e => congrArg _ (AddSubgroup.ext e)
end Record
end Grand.Ample.Inner
