import Mathlib

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
noncomputable section
variable (p : ℕ) [Fact p.Prime]

instance cl_nz : NeZero (p ^ 2) := ⟨pow_ne_zero 2 (Fact.out : p.Prime).ne_zero⟩

def cl_fib (f : ZMod (p ^ 2) → ZMod p) (s : ZMod (p ^ 2)) : ZMod p :=
  ∑ j : ZMod p, f ((p : ZMod (p ^ 2)) * ((j.val : ℕ) : ZMod (p ^ 2)) + s)

def differenceSolution (w : ZMod (p ^ 2) → ZMod p) (a : ZMod (p ^ 2)) : ZMod p :=
  -∑ c ∈ Finset.range a.val, w ((c : ZMod (p ^ 2)) + 1)

theorem cl_sum_range {M : Type} [AddCommMonoid M] (f : ZMod (p ^ 2) → M) :
    ∑ a, f a = ∑ i ∈ Finset.range (p ^ 2), f (i : ZMod (p ^ 2)) := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => f (i : ZMod (p ^ 2)))]
  refine (Fintype.sum_bijective (fun i : Fin (p ^ 2) => ((i : ℕ) : ZMod (p ^ 2))) ⟨?_, ?_⟩ _ _
    (fun i => rfl)).symm
  · intro i j h
    apply Fin.ext
    have := congrArg ZMod.val h
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt i.2, Nat.mod_eq_of_lt j.2] at this
  · intro a
    exact ⟨⟨a.val, ZMod.val_lt a⟩, ZMod.natCast_zmod_val a⟩

theorem cl_val_cast {n : ℕ} (hn : n < p ^ 2) : ((n : ZMod (p ^ 2))).val = n := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hn]

theorem differenceSolution_sub_one_sub (w : ZMod (p ^ 2) → ZMod p) (hw : ∑ a, w a = 0) (a : ZMod (p ^ 2)) :
    differenceSolution p w (a - 1) - differenceSolution p w a = w a := by
  have hp2 : 0 < p ^ 2 := Nat.pos_of_ne_zero (NeZero.ne _)
  by_cases ha : a = 0
  · subst ha
    have hm : ((0 : ZMod (p ^ 2)) - 1) = ((p ^ 2 - 1 : ℕ) : ZMod (p ^ 2)) := by
      rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)), ZMod.natCast_self, Nat.cast_one]
    have hv : ((0 : ZMod (p ^ 2)) - 1).val = p ^ 2 - 1 := by
      rw [hm]; exact cl_val_cast p (Nat.sub_lt hp2 one_pos)
    have hs := hw
    rw [cl_sum_range] at hs
    obtain ⟨n, hn⟩ : ∃ n, p ^ 2 = n + 1 := ⟨p ^ 2 - 1, (Nat.sub_add_cancel hp2).symm⟩
    have hs' := Finset.sum_range_succ' (fun i => w (i : ZMod (p ^ 2))) n
    rw [← hn, hs] at hs'
    have hs := hs'.symm
    simp only [differenceSolution, hv, ZMod.val_zero, Finset.range_zero, Finset.sum_empty, neg_zero, sub_zero]
    have hn' : p ^ 2 - 1 = n := by omega
    rw [hn']
    simp only [Nat.cast_succ, Nat.cast_zero] at hs
    rw [eq_neg_of_add_eq_zero_left hs, neg_neg]
  · obtain ⟨n, hn⟩ : ∃ n, a.val = n + 1 :=
      Nat.exists_eq_succ_of_ne_zero (fun h => ha ((ZMod.val_eq_zero a).mp h))
    have hlt : n < p ^ 2 := by have := ZMod.val_lt a; omega
    have ha' : a = (n : ZMod (p ^ 2)) + 1 := by
      rw [← ZMod.natCast_zmod_val a, hn, Nat.cast_succ]
    have hv : (a - 1).val = n := by rw [ha', add_sub_cancel_right]; exact cl_val_cast p hlt
    simp only [differenceSolution, hv, hn, Finset.sum_range_succ]
    rw [← ha']
    abel

theorem differenceSolution_add (w w' : ZMod (p ^ 2) → ZMod p) :
    differenceSolution p (w + w') = differenceSolution p w + differenceSolution p w' := by
  funext a
  simp only [differenceSolution, Pi.add_apply, Finset.sum_add_distrib, neg_add]

theorem prime_mul_mod_eq_prime_mul_zmod_sq (y : ℕ) :
    (p : ZMod (p ^ 2)) * ((y % p : ℕ) : ZMod (p ^ 2)) = (p : ZMod (p ^ 2)) * (y : ZMod (p ^ 2)) := by
  rw [← Nat.cast_mul, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff', pow_two,
    Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, Nat.mod_mod]

theorem cl_fib_shift (f : ZMod (p ^ 2) → ZMod p) (s : ZMod (p ^ 2)) (x : ℕ) :
    cl_fib p f (s + (p : ZMod (p ^ 2)) * (x : ZMod (p ^ 2))) = cl_fib p f s := by
  unfold cl_fib
  refine Fintype.sum_equiv (Equiv.addRight ((x : ZMod p))) _ _ (fun j => congrArg f ?_)
  simp only [Equiv.coe_addRight]
  rw [ZMod.val_add, ZMod.val_natCast, prime_mul_mod_eq_prime_mul_zmod_sq, Nat.cast_add, mul_add, prime_mul_mod_eq_prime_mul_zmod_sq]
  ring

theorem cl_fib_dvd (f : ZMod (p ^ 2) → ZMod p) (s m : ZMod (p ^ 2)) (hm : (p : ZMod (p ^ 2)) ∣ m) :
    cl_fib p f (s + m) = cl_fib p f s := by
  obtain ⟨k, rfl⟩ := hm
  rw [← ZMod.natCast_zmod_val k]
  exact cl_fib_shift p f s k.val

theorem cl_fib_add (f f' : ZMod (p ^ 2) → ZMod p) (s : ZMod (p ^ 2)) :
    cl_fib p (f + f') s = cl_fib p f s + cl_fib p f' s := by
  simp only [cl_fib, Pi.add_apply, Finset.sum_add_distrib]

theorem cl_fib_sub (f f' : ZMod (p ^ 2) → ZMod p) (s : ZMod (p ^ 2)) :
    cl_fib p (f - f') s = cl_fib p f s - cl_fib p f' s := by
  simp only [cl_fib, Pi.sub_apply, Finset.sum_sub_distrib]

theorem cl_const (D : ZMod (p ^ 2) → ZMod p) (hD : ∀ a, D (a - 1) = D a) (s : ZMod (p ^ 2)) :
    cl_fib p D s = 0 := by
  have hn : ∀ (n : ℕ) (a : ZMod (p ^ 2)), D (a - (n : ZMod (p ^ 2))) = D a := by
    intro n
    induction n with
    | zero => intro a; simp
    | succ n ih =>
      intro a
      rw [Nat.cast_succ, ← sub_sub, hD, ih]
  have h0 : ∀ a, D a = D 0 := by
    intro a
    have := hn a.val a
    rw [ZMod.natCast_zmod_val, sub_self] at this
    exact this.symm
  simp only [cl_fib, h0, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
    ZMod.natCast_self, zero_mul]

theorem fiberSum_differenceSolution_translate (w w' : ZMod (p ^ 2) → ZMod p) (hw : ∑ a, w a = 0) (hw' : ∑ a, w' a = 0)
    (c : ZMod (p ^ 2)) (h : ∀ a, w' a = w (a - c)) (s : ZMod (p ^ 2)) :
    cl_fib p (differenceSolution p w') s = cl_fib p (differenceSolution p w) (s - c) := by
  have hD : ∀ a, differenceSolution p w' (a - 1) - differenceSolution p w (a - 1 - c) =
      differenceSolution p w' a - differenceSolution p w (a - c) := by
    intro a
    have h1 := differenceSolution_sub_one_sub p w' hw' a
    have h2 := differenceSolution_sub_one_sub p w hw (a - c)
    rw [sub_right_comm] at h2
    rw [h a] at h1
    linear_combination h1 - h2
  have := cl_const p (fun a => differenceSolution p w' a - differenceSolution p w (a - c)) hD s
  unfold cl_fib at this ⊢
  rw [Finset.sum_sub_distrib, sub_eq_zero] at this
  rw [this]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  ring

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
