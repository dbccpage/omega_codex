import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Ring
set_option autoImplicit false
namespace ArtinGaloisProofs.CompleteRingCompactness

theorem pow_idem {M : Type} [Monoid M] [Finite M] (x : M) : ∃ N, 0 < N ∧ x ^ N * x ^ N = x ^ N := by
  obtain ⟨a, b, hab, he⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => x ^ n)
  wlog hlt : a < b generalizing a b
  · exact this b a hab.symm he.symm (by omega)
  set d := b - a with hd
  have hper : ∀ n, a ≤ n → x ^ (n + d) = x ^ n := fun n hn => by
    have e1 : n + d = (n - a) + b := by omega
    have e2 : n = (n - a) + a := by omega
    rw [e1, pow_add, ← he, ← pow_add, ← e2]
  have hperk : ∀ k n, a ≤ n → x ^ (n + k * d) = x ^ n := by
    intro k
    induction k with
    | zero => intro n _; simp
    | succ k ih =>
      intro n hn
      rw [show n + (k + 1) * d = (n + k * d) + d by ring, hper _ (by omega), ih n hn]
  have hd1 : 0 < d := by omega
  refine ⟨(a + 1) * d, Nat.mul_pos (Nat.succ_pos a) hd1, ?_⟩
  rw [← pow_add]
  exact hperk (a + 1) _ (le_trans (Nat.le_succ a) (Nat.le_mul_of_pos_right (a + 1) hd1))

theorem pow_mul_idem {M : Type} [Monoid M] {y : M} {N : ℕ} (h : y ^ N * y ^ N = y ^ N) :
    ∀ c, 0 < c → y ^ (N * c) = y ^ N := by
  intro c hc
  induction c with
  | zero => omega
  | succ c ih =>
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · subst h0; simp
    · rw [Nat.mul_succ, pow_add, ih h0, h]

theorem pow_two_mul_sub {M : Type} [Monoid M] {y : M} {N : ℕ} (hN : 0 < N) (h : y ^ N * y ^ N = y ^ N) :
    ∀ c, 0 < c → y ^ (2 * (N * c) - 1) = y ^ (N - 1) * y ^ N := by
  intro c hc
  have e : 2 * (N * c) - 1 = (N - 1) + N * (2 * c - 1) := by
    rcases c with _ | c
    · omega
    · rw [Nat.mul_sub, Nat.mul_succ]; ring_nf; omega
  rw [e, pow_add, pow_mul_idem h _ (by omega)]

variable {S : Type} [Ring S] {T : ℕ → Type} [∀ m, Ring (T m)] (r : ∀ m, S →+* T m)

theorem exists_fitting_idempotent_limit [∀ m, Finite (T m)] (hsep : ∀ x, (∀ m, r m x = 0) → x = 0)
    (hlim : ∀ s : ℕ → S, (∀ m, r m (s (m + 1)) = r m (s m)) → ∃ x, ∀ m, r m x = r m (s m)) (u : S) :
    ∃ e v : S, e * e = e ∧ u * e = e * u ∧ u * v = e ∧ v * u = e ∧ v * e = v ∧
      ∀ m, ∃ K, 0 < K ∧ r m e = r m (u ^ K) ∧ r m v = r m (u ^ (2 * K - 1)) ∧
        r m (u ^ K) * r m (u ^ K) = r m (u ^ K) := by
  choose N hN0 hN using fun m => pow_idem (r m u)
  let K : ℕ → ℕ := fun m => Nat.rec (N 0) (fun k acc => acc * N (k + 1)) m
  have hKs : ∀ m, K (m + 1) = K m * N (m + 1) := fun m => rfl
  have hK0 : ∀ m, 0 < K m := by
    intro m
    induction m with
    | zero => exact hN0 0
    | succ m ih => rw [hKs]; exact Nat.mul_pos ih (hN0 _)
  have hdvd0 : ∀ m, N m ∣ K m := by
    intro m
    cases m with
    | zero => exact dvd_rfl
    | succ m => rw [hKs]; exact dvd_mul_left _ _
  have hdvd : ∀ m m', m ≤ m' → ∃ c, 0 < c ∧ K m' = N m * c := fun m m' hm => by
    have : N m ∣ K m' := by
      induction m', hm using Nat.le_induction with
      | base => exact hdvd0 m
      | succ k _ ih => rw [hKs]; exact dvd_mul_of_dvd_left ih _
    obtain ⟨c, hc⟩ := this
    refine ⟨c, Nat.pos_of_ne_zero fun h0 => ?_, hc⟩
    have := hK0 m'; rw [hc, h0, mul_zero] at this; omega
  have hE : ∀ m m', m ≤ m' → r m (u ^ K m') = r m u ^ N m := fun m m' hm => by
    obtain ⟨c, hc, he⟩ := hdvd m m' hm
    rw [map_pow, he, pow_mul_idem (hN m) c hc]
  have hV : ∀ m m', m ≤ m' → r m (u ^ (2 * K m' - 1)) = r m u ^ (N m - 1) * r m u ^ N m := fun m m' hm => by
    obtain ⟨c, hc, he⟩ := hdvd m m' hm
    rw [map_pow, he, pow_two_mul_sub (hN0 m) (hN m) c hc]
  obtain ⟨e, he⟩ := hlim (fun m => u ^ K m) (fun m => by rw [hE m (m + 1) (by omega), hE m m le_rfl])
  obtain ⟨v, hv⟩ := hlim (fun m => u ^ (2 * K m - 1)) (fun m => by
    rw [hV m (m + 1) (by omega), hV m m le_rfl])
  have he' : ∀ m, r m e = r m u ^ N m := fun m => (he m).trans (hE m m le_rfl)
  have hv' : ∀ m, r m v = r m u ^ (N m - 1) * r m u ^ N m := fun m => (hv m).trans (hV m m le_rfl)
  have key : ∀ x y : S, (∀ m, r m x = r m y) → x = y := fun x y h =>
    sub_eq_zero.mp (hsep _ fun m => by rw [map_sub, h, sub_self])
  have hsplit : ∀ m, r m u ^ N m = r m u * r m u ^ (N m - 1) := fun m => by
    rw [← pow_succ', Nat.sub_add_cancel (hN0 m)]
  have hsplit' : ∀ m, r m u ^ N m = r m u ^ (N m - 1) * r m u := fun m => by
    rw [← pow_succ, Nat.sub_add_cancel (hN0 m)]
  refine ⟨e, v, key _ _ fun m => ?_, key _ _ fun m => ?_, key _ _ fun m => ?_, key _ _ fun m => ?_,
    key _ _ fun m => ?_, fun m => ⟨K m, hK0 m, he m, hv m, ?_⟩⟩
  · rw [map_mul, he', hN m]
  · rw [map_mul, map_mul, he', ← pow_succ', ← pow_succ]
  · rw [map_mul, hv', he', ← mul_assoc, ← hsplit, hN m]
  · rw [map_mul, hv', he', mul_assoc, ← pow_succ, pow_succ', ← mul_assoc, ← hsplit', hN m]
  · rw [map_mul, hv', he', mul_assoc, hN m]
  · rw [hE m m le_rfl, hN m]

end ArtinGaloisProofs.CompleteRingCompactness
