import Gln.GaussianModel.FiniteCovers.IsolatedValues.CrossingWords
import Gln.GaussianModel.FiniteCovers.IsolatedValues.Poles.Integrality.Lemmas

noncomputable section
namespace FiniteCoverTheory.Generic.Descent
open Isolation Entropy Finset Matrix
variable {A : Type} [Fintype A] [Nonempty A] {D n : ℕ}

theorem dist_coe_le (x y : ℝ) (m : ℤ) : dist (x : UnitAddCircle) y ≤ |x - y - m| := by
  rw [dist_eq_norm, ← AddCircle.coe_sub, UnitAddCircle.norm_eq]; exact round_le ..

def NearPhase (δ : ℝ) (x : A → ℝ) : Prop := ∃ y : A → UnitAddCircle, (∀ a, dist (x a : UnitAddCircle) (y a) ≤ δ) ∧
  ∀ s : ℝ, ∃ (g : UnitAddCircle) (γ : Equiv.Perm A), dist (s : UnitAddCircle) g ≤ δ ∧ ∀ a, y (γ a) = y a + g

theorem exists_rank {B : ℕ} (f : A → ℕ) (lt : ∀ a, f a < B) {q : ℝ} (h : ∀ j, pr (f · = j) ≤ q) :
    ∃ e : A ≃ Fin (Fintype.card A), ∀ a, ((e a : ℕ) : ℝ) / Fintype.card A ∈ Set.Icc (1 - (B - f a) * q) ((f a + 1) * q) := by
  classical
  obtain ⟨u, m⟩ : ∃ u : Fin (Fintype.card A) ≃ A, Monotone (f ∘ u) :=
    ⟨(Tuple.sort (f ∘ (Fintype.equivFin A).symm)).trans (Fintype.equivFin A).symm, Tuple.monotone_sort (f ∘ (Fintype.equivFin A).symm)⟩
  have k (s : Finset (Fin _)) (t : Finset ℕ) (l : ∀ r ∈ s, f (u r) ∈ t) : (#s : ℝ) / Fintype.card A ≤ #t * q :=
    calc _ = pr (· ∈ s) := by simp [prob_eq_card]
      _ ≤ pr fun r => ∃ j : t, f (u r) = j := prob_mono₇ fun r k => ⟨⟨_, l r k⟩, rfl⟩
      _ ≤ ∑ _j : t, q := (prob_exists_le₃ _).trans (sum_le_sum fun j _ => ((uniform_equiv u).prob_comp_eq (f · = j)).trans_le (h j))
      _ = _ := by simp
  refine ⟨u.symm, u.surjective.forall.2 fun r => ?_⟩
  have a := k (Ici r) (Ico (f (u r)) B) fun _ l => mem_Ico.2 ⟨m (mem_Ici.1 l), lt _⟩
  have b := k (Iio r) (Iic (f (u r))) fun _ l => mem_Iic.2 (m (mem_Iio.1 l).le)
  rw [Fin.card_Ici, Nat.card_Ico, Nat.cast_sub r.2.le, Nat.cast_sub (lt _).le, sub_div, div_self (by simp)] at a
  rw [u.symm_apply_apply]
  exact ⟨by linarith, by simpa using b⟩

theorem nearPhase_of_prob_le {B : ℕ} [NeZero B] {x : A → ℝ} {η : ℝ} (p : 0 ≤ η) (l : B ≤ Fintype.card A)
    (h : ∀ j : ZMod B, pr (fun a => (⌊B * x a⌋ : ZMod B) = j) ≤ (1 + η) / B) : NearPhase (η + (B : ℝ)⁻¹) x := by
  have B0 : (0 : ℝ) < B := mod_cast NeZero.pos B
  obtain ⟨e, k⟩ := exists_rank (fun a => (⌊B * x a⌋ : ZMod B).val) (fun _ => ZMod.val_lt _) fun j =>
    (prob_mono₇ fun a e => by simp [← e]).trans (h j)
  obtain ⟨N, e'⟩ := Nat.exists_eq_add_one.2 (Fintype.card_pos (α := A))
  generalize Fintype.card A = M at *
  subst e'
  let e' : A ≃ ZMod (N + 1) := e
  refine ⟨fun a => ZMod.toAddCircle (e' a), fun a => ?_, fun s =>
    ⟨ZMod.toAddCircle (round ((N + 1) * s) : ZMod (N + 1)), (e'.trans (.addRight (round ((N + 1) * s) : ZMod (N + 1)))).trans e'.symm, ?_, by simp⟩⟩
  · refine (congrArg _ (ZMod.toAddCircle_apply _)).trans_le ((dist_coe_le _ _ (⌊B * x a⌋ / B)).trans ?_)
    obtain ⟨lo, hi⟩ := k a
    have v : ((⌊B * x a⌋ : ZMod B).val : ℝ) = ⌊B * x a⌋ - B * (⌊B * x a⌋ / B : ℤ) := mod_cast (ZMod.val_intCast _).trans (Int.emod_def ..)
    have v1 : ((⌊B * x a⌋ : ZMod B).val : ℝ) + 1 ≤ B := mod_cast ZMod.val_lt _
    have v0 : (0 : ℝ) ≤ (⌊B * x a⌋ : ZMod B).val := by positivity
    rw [sub_le_comm, ← mul_div_assoc, le_div_iff₀ B0] at lo
    rw [← mul_div_assoc, le_div_iff₀ B0] at hi
    rw [show (e' a).val = (e a : ℕ) from rfl, ← mul_le_mul_iff_right₀ B0, mul_add, mul_inv_cancel₀ B0.ne', ← abs_of_pos B0, ← abs_mul, abs_of_pos B0, abs_le]
    constructor <;> nlinarith [Int.floor_le (B * x a), Int.lt_floor_add_one (B * x a)]
  · rw [ZMod.toAddCircle_intCast]
    refine (dist_coe_le _ _ 0).trans ?_
    rw [Int.cast_zero, sub_zero, sub_div' (by positivity), abs_div, Nat.abs_cast, ← one_div]
    refine le_add_of_nonneg_of_le p (div_le_div₀ zero_le_one ?_ B0 (Nat.cast_le.2 l))
    push_cast; rw [mul_comm]; linarith [abs_sub_round ((N + 1) * s)]

theorem nearPhase_of_sized {c : Fin D → ℝ} (s : Sized n c) {U : ℕ} (p : 1 ≤ U) (l : 4 * U ≤ n) :
    NearPhase (9 * (2 ^ U)⁻¹) fun x : Box D n => c ⬝ᵥ x.vec := by
  have l' : (4 * U : ℝ) ≤ n := mod_cast l
  have u : ((2 : ℝ) ^ U)⁻¹ ≤ 2⁻¹ := by gcongr; exact le_self_pow₀ one_le_two (by omega)
  have u0 : 0 < ((2 : ℝ) ^ U)⁻¹ := by positivity
  have f : (ReadingData.lead (2 ^ U)).Full n (2 * (2 ^ U)⁻¹) := by
    refine ReadingData.full_word ⟨le_rfl, ?_⟩ ?_
    · push_cast; rw [← Real.rpow_natCast]; gcongr <;> linarith
    · have : (2 : ℝ) ^ (-(n / 2 : ℝ)) ≤ (2 ^ U)⁻¹ ^ 2 := by
        rw [Real.rpow_neg two_pos.le, inv_pow, ← pow_mul, ← Real.rpow_natCast]; gcongr <;> push_cast <;> linarith
      nlinarith
  convert nearPhase_of_prob_le (B := 2 ^ U) (x := fun x : Box D n => c ⬝ᵥ x.vec) (η := 8 * (2 ^ U)⁻¹) (by positivity) ?_ fun j => ?_ using 1
  · push_cast; ring
  · obtain ⟨i, -⟩ := s.ge
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    exact le_trans (by gcongr <;> omega) (Nat.le_self_pow i.pos.ne' _)
  refine Basics.prob_dotProduct_le_of_progression s (fun x => (⌊(2 ^ U : ℕ) * x⌋ : ZMod (2 ^ U)) = j) fun x c m => ?_
  have k := f x c m fun _ => j
  rw [ReadingData.cap_word] at k
  rw [Basics.pr_zmod_val fun i => (⌊(2 ^ U : ℕ) * (x + c * i / 2 ^ n)⌋ : ZMod (2 ^ U)) = j, div_le_iff₀' (by positivity)]
  refine le_trans (Nat.cast_le.2 ?_) (k.trans ?_)
  · exact Set.ncard_le_ncard (fun _ h => ⟨h.1, funext fun _ => h.2⟩) ((Set.finite_Iio (4 ^ n)).subset fun _ h => h.1)
  rw [Real.exp_sub, Real.exp_log (by positivity)]
  have := (abs_le.1 (Real.abs_exp_sub_one_le (x := 2 * (2 ^ U)⁻¹) (by grind))).2
  push_cast; gcongr; grind

end FiniteCoverTheory.Generic.Descent
