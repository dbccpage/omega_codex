import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.AdicCompletion.Saturation

noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.M
section
variable {W : Type} {r : ℕ} {d : Fin r → W → W}
theorem mon_zero (x : W) : mon d 0 x = x := by
  unfold mon
  induction List.finRange r with
  | nil => rfl
  | cons a l ih => exact ih
theorem mon_semi {W' : Type} {d' : Fin r → W' → W'} (f : W → W') (h : ∀ s x, f (d s x) = d' s (f x)) (a x) : f (mon d a x) = mon d' a (f x) := by
  unfold mon
  induction List.finRange r with
  | nil => rfl
  | cons s l ih => rw [List.foldr_cons, List.foldr_cons, ← ih]; exact (Function.Semiconj.iterate_right (h s) _) _
theorem mon_succ (h : ∀ s t x, d s (d t x) = d t (d s x)) (a : Fin r → ℕ) (s x) : mon d (a + Pi.single s 1) x = d s (mon d a x) := by
  have : ∀ l : List (Fin r), l.foldr (fun t => (d t)^[(a + Pi.single s 1 : Fin r → ℕ) t]) x = (d s)^[l.count s] (l.foldr (fun t => (d t)^[a t]) x) := by
    intro l
    induction l with
    | nil => rfl
    | cons t l ih =>
      rw [List.foldr_cons, List.foldr_cons, ih]
      by_cases e : t = s
      · subst e
        rw [List.count_cons_self, Pi.add_apply, Pi.single_eq_same, ← Function.iterate_add_apply, ← Function.iterate_add_apply]
        congr 1; omega
      · rw [List.count_cons_of_ne e, Pi.add_apply, Pi.single_eq_of_ne e, add_zero]
        exact (Function.Commute.iterate_iterate (h t s) _ _) _
  unfold mon
  rw [this, List.count_eq_one_of_mem (List.nodup_finRange r) (List.mem_finRange s)]
  rfl
theorem mon_succ' (h : ∀ s t x, d s (d t x) = d t (d s x)) (a : Fin r → ℕ) (s x) : mon d (a + Pi.single s 1) x = mon d a (d s x) := by
  rw [mon_succ h, mon_semi (d s) (h s)]
end

variable {q n g r : ℕ} [Fact q.Prime] {κ : Type} (Y : Amb q n g κ)
theorem dp_mul (t : Fin r → Y.A) (a : Fin r → ℕ) : ((∏ s, (a s).factorial : ℕ) : Y.A) * Y.dp t a = ∏ s, t s ^ a s := by
  rw [← map_natCast (algebraMap ℚ_[q] Y.A), ← Algebra.smul_def, Amb.dp, smul_smul, mul_inv_cancel₀, one_smul]
  exact_mod_cast Finset.prod_ne_zero_iff.2 fun s _ => Nat.factorial_ne_zero _
theorem natCast_mul_left_cancel {N : ℕ} (hN : N ≠ 0) {x y : Y.A} (h : N * x = N * y) : x = y := sub_eq_zero.1 (eq_zero_of_natCast_mul_eq_zero q hN (by rw [mul_sub, h, sub_self]))
theorem dp_zero (t : Fin r → Y.A) : Y.dp t 0 = 1 := by simp [Amb.dp]
theorem dp_succ (t : Fin r → Y.A) (a : Fin r → ℕ) (s) : ((a s + 1 : ℕ) : Y.A) * Y.dp t (a + Pi.single s 1) = t s * Y.dp t a := by
  have h1 : ∏ u, ((a + Pi.single s 1 : Fin r → ℕ) u).factorial = (∏ u, (a u).factorial) * (a s + 1) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ s), ← Finset.mul_prod_erase _ (fun u => (a u).factorial) (Finset.mem_univ s),
      Finset.prod_congr rfl fun u hu => by rw [Pi.add_apply, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hu), add_zero]]
    rw [Pi.add_apply, Pi.single_eq_same, Nat.factorial_succ]; ring
  refine natCast_mul_left_cancel Y (Finset.prod_ne_zero_iff.2 fun u (_ : u ∈ Finset.univ) => Nat.factorial_ne_zero (a u)) ?_
  rw [← mul_assoc, ← Nat.cast_mul, ← h1, dp_mul, mul_left_comm, dp_mul]
  simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  rw [mul_comm, Finset.prod_eq_single s (fun u _ hu => by rw [Pi.single_eq_of_ne hu, pow_zero]) (by simp)]
  simp
theorem dp_map {n' : ℕ} {Y' : Amb q n' g κ} (φ : Amb.Hm Y Y') (t : Fin r → Y.A) (a) : φ (Y.dp t a) = Y'.dp (fun s => φ (t s)) a := by
  refine natCast_mul_left_cancel Y' (Finset.prod_ne_zero_iff.2 fun u (_ : u ∈ Finset.univ) => Nat.factorial_ne_zero (a u)) ?_
  rw [dp_mul, ← map_natCast φ, ← map_mul, dp_mul]; simp

def dg (t : Fin r → Y.A) (c : (Fin r → ℕ) → Y.A) (m : ℕ) : Y.A := ∑ a ∈ Finset.piAntidiag Finset.univ m, Y.dp t a * c a
theorem dividedPowerDegreePart_zero (t : Fin r → Y.A) (c) : dg Y t c 0 = c 0 := by simp [dg, dp_zero]
theorem dividedPowerDegreePart_succ (t : Fin r → Y.A) (c) (m : ℕ) : ((m + 1 : ℕ) : Y.A) * dg Y t c (m + 1) = ∑ s, t s * dg Y t (fun a => c (a + Pi.single s 1)) m := by
  unfold dg
  rw [Finset.mul_sum, Finset.sum_congr rfl (g := fun a => ∑ s, (a s : Y.A) * (Y.dp t a * c a)) fun a ha => by
    rw [← Finset.sum_mul, ← Nat.cast_sum, (Finset.mem_piAntidiag.1 ha).1], Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum]
  refine (Finset.sum_of_injOn (fun a => a + Pi.single s 1) (fun a _ b _ e => add_right_cancel e) (fun a ha => ?_) (fun a ha h => ?_) fun a _ => ?_).symm
  · have := (Finset.mem_piAntidiag.1 ha).1
    refine Finset.mem_piAntidiag.2 ⟨?_, by simp⟩
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    rw [← this]; simp
  · by_contra h0
    have h1 : a s ≠ 0 := fun e => h0 (by simp [e])
    have h2 : a - Pi.single s 1 + Pi.single s 1 = a := tsub_add_cancel_of_le fun u => by
      by_cases e : u = s
      · subst e; simpa using Nat.one_le_iff_ne_zero.2 h1
      · simp [Pi.single_eq_of_ne e]
    refine h ⟨_, Finset.mem_piAntidiag.2 ⟨?_, by simp⟩, h2⟩
    have := (Finset.mem_piAntidiag.1 ha).1
    rw [← h2] at this
    simp only [Pi.add_apply, Finset.sum_add_distrib] at this
    simpa using this
  · rw [← mul_assoc, ← mul_assoc, ← dp_succ, Pi.add_apply, Pi.single_eq_same]
theorem hasSum_dividedPowerDegreePart {t : Fin r → Y.A} {c x} (h : HasSum (fun a => Y.dp t a * c a) x) : HasSum (dg Y t c) x := by
  convert h.tsum_fiberwise fun a => ∑ s, a s with m
  have : (fun a : Fin r → ℕ => ∑ s, a s) ⁻¹' {m} = ((Finset.piAntidiag Finset.univ m : Finset (Fin r → ℕ)) : Set (Fin r → ℕ)) := by ext; simp
  rw [this, Finset.tsum_subtype' _ fun a => Y.dp t a * c a]
  rfl

def op {W : Type} (t : Fin r → Y.A) (d : Fin r → W → W) (G : W → Y.A) : ℕ → W → Y.A
  | 0, x => G x
  | m + 1, x => ∑ s, t s * op t d G m (d s x)
theorem factorial_mul_dividedPowerDegreePart {W : Type} (t : Fin r → Y.A) {d : Fin r → W → W} (h : ∀ s t x, d s (d t x) = d t (d s x)) (G : W → Y.A) (m : ℕ) (x : W) :
    (m.factorial : Y.A) * dg Y t (fun a => G (mon d a x)) m = op Y t d G m x := by
  induction m generalizing x with
  | zero => simp [dividedPowerDegreePart_zero, mon_zero, op]
  | succ m ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, mul_comm (_ : Y.A) (m.factorial : Y.A), mul_assoc, dividedPowerDegreePart_succ, Finset.mul_sum, op]
    exact Finset.sum_congr rfl fun s _ => by rw [← ih, mul_left_comm]; simp only [mon_succ' h]
theorem eq_of_op {W W' : Type} {r' : ℕ} {t : Fin r → Y.A} {d : Fin r → W → W} (h : ∀ s t x, d s (d t x) = d t (d s x)) {G : W → Y.A} {x : W}
    {t' : Fin r' → Y.A} {d' : Fin r' → W' → W'} (h' : ∀ s t x, d' s (d' t x) = d' t (d' s x)) {G' : W' → Y.A} {x' : W'} {y y' : Y.A}
    (h1 : HasSum (fun a => Y.dp t a * G (mon d a x)) y) (h2 : HasSum (fun a => Y.dp t' a * G' (mon d' a x')) y')
    (e : ∀ m, op Y t d G m x = op Y t' d' G' m x') : y = y' := by
  refine (hasSum_dividedPowerDegreePart Y h1).unique ?_
  convert hasSum_dividedPowerDegreePart Y h2 using 1
  exact funext fun m => natCast_mul_left_cancel Y m.factorial_ne_zero (by rw [factorial_mul_dividedPowerDegreePart Y t h, factorial_mul_dividedPowerDegreePart Y t' h', e])

end MumfordTateTateForms.LG.LevelRing.M
