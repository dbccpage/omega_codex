import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasEighteen.Part12

noncomputable section
namespace ProPGrothendieck.CurveTowers.R
open IntermediateField Polynomial ProPGrothendieck.AbsoluteGenusZero IsUltrametricDist
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [Fact p.Prime]

theorem r2_mul {a b : Qb p} {r : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ 1) : ‖a * b‖ ≤ r := by
  rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hb).trans ha
theorem r2_add {a b : Qb p} {r : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) : ‖a + b‖ ≤ r := (norm_add_le_max a b).trans (max_le ha hb)
theorem r2_sub {a b : Qb p} {r : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) : ‖a - b‖ ≤ r := padicAlgCl_norm_sub_le_max.trans (max_le ha hb)
theorem norm_add_lt_of_lt_of_lt {a b : Qb p} {r : ℝ} (ha : ‖a‖ < r) (hb : ‖b‖ < r) : ‖a + b‖ < r := (norm_add_le_max a b).trans_lt (max_lt ha hb)
theorem norm_sub_lt_of_lt_of_lt₂ {a b : Qb p} {r : ℝ} (ha : ‖a‖ < r) (hb : ‖b‖ < r) : ‖a - b‖ < r := padicAlgCl_norm_sub_le_max.trans_lt (max_lt ha hb)

def nonexpansiveDiscMapsPreserving (B : Subring (Qb p)) : Subring (Qb p → Qb p) where
  carrier := {g | (∀ x ∈ B, g x ∈ B) ∧ ∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖g x‖ ≤ 1 ∧ ‖g x - g y‖ ≤ ‖x - y‖}
  mul_mem' := fun {g h} a b => ⟨fun x hx => mul_mem (a.1 x hx) (b.1 x hx), fun x y hx hy => ⟨r2_mul (a.2 x y hx hy).1 (b.2 x y hx hy).1, by
    have : (g * h) x - (g * h) y = (g x - g y) * h x + (h x - h y) * g y := by simp only [Pi.mul_apply]; ring
    rw [this]; exact r2_add (r2_mul (a.2 x y hx hy).2 (b.2 x y hx hy).1) (r2_mul (b.2 x y hx hy).2 (a.2 y x hy hx).1)⟩⟩
  one_mem' := ⟨fun _ _ => one_mem B, fun x y _ _ => by simp⟩
  add_mem' := fun {g h} a b => ⟨fun x hx => add_mem (a.1 x hx) (b.1 x hx), fun x y hx hy => ⟨r2_add (a.2 x y hx hy).1 (b.2 x y hx hy).1, by
    have : (g + h) x - (g + h) y = (g x - g y) + (h x - h y) := by simp only [Pi.add_apply]; ring
    rw [this]; exact r2_add (a.2 x y hx hy).2 (b.2 x y hx hy).2⟩⟩
  zero_mem' := ⟨fun _ _ => zero_mem B, fun x y _ _ => by simp⟩
  neg_mem' := fun {g} a => ⟨fun x hx => neg_mem (a.1 x hx), fun x y hx hy => by
    simpa [neg_add_eq_sub, norm_sub_rev (g y)] using a.2 x y hx hy⟩

theorem r2_Gid (B : Subring (Qb p)) : (fun x => x) ∈ nonexpansiveDiscMapsPreserving B := ⟨fun _ h => h, fun _ _ h _ => ⟨h, le_rfl⟩⟩
theorem r2_Gc {B : Subring (Qb p)} {c : Qb p} (h : c ∈ B) (n : ‖c‖ ≤ 1) : (fun _ => c) ∈ nonexpansiveDiscMapsPreserving B := ⟨fun _ _ => h, fun _ _ _ _ => ⟨n, by simp⟩⟩
theorem r2_Gev {B : Subring (Qb p)} {Q : (Qb p)[X]} (h : ∀ i, Q.coeff i ∈ B ∧ ‖Q.coeff i‖ ≤ 1) {g : Qb p → Qb p} (hg : g ∈ nonexpansiveDiscMapsPreserving B) :
    (fun x => Q.eval (g x)) ∈ nonexpansiveDiscMapsPreserving B := by
  have : (fun x => Q.eval (g x)) = ∑ i ∈ Finset.range (Q.natDegree + 1), (fun _ => Q.coeff i) * g ^ i := by
    ext x; simp [eval_eq_sum_range]
  rw [this]
  exact sum_mem fun i _ => mul_mem (r2_Gc (h i).1 (h i).2) (pow_mem hg i)

theorem norm_pow_sub_pow_le_norm_sub₄ {x y : Qb p} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (n : ℕ) : ‖x ^ n - y ^ n‖ ≤ ‖x - y‖ :=
  ((pow_mem (r2_Gid (⊤ : Subring (Qb p))) n).2 x y hx hy).2

theorem eq_one_of_pow_eq_one_of_norm_sub_one_lt₄ {ζ : Qb p} {N : ℕ} (hN : ¬ p ∣ N) (h : ζ ^ N = 1) (l : ‖ζ - 1‖ < 1) : ζ = 1 := by
  by_contra n
  have e := geom_sum_eq n N
  rw [h, sub_self, zero_div] at e
  have : ‖∑ i ∈ Finset.range N, (ζ ^ i - 1 ^ i)‖ ≤ ‖ζ - 1‖ :=
    norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => norm_pow_sub_pow_le_norm_sub₄ (norm_eq_one_of_norm_sub_one_lt_one₆ l).le (by simp) i
  rw [Finset.sum_sub_distrib, e] at this
  simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, zero_sub, norm_neg, padicAlgCl_norm_natCast_eq_one hN] at this
  linarith

theorem r2_n1 {ζ : Qb p} {N : ℕ} (hN : N ≠ 0) (h : ζ ^ N = 1) : ‖ζ‖ = 1 :=
  (pow_eq_one_iff_of_nonneg (norm_nonneg _) hN).1 (by rw [← norm_pow, h, norm_one])

theorem r2_near {u : Qb p} {M : ℕ} (hu : ‖u‖ = 1) (h : ‖u ^ M - 1‖ < 1) : ∃ ζ : Qb p, ζ ^ M = 1 ∧ ‖ζ‖ = 1 ∧ ‖u - ζ‖ < 1 := by
  obtain ⟨N, ζ, hN, e, l⟩ := exists_teichmuller_rootOfUnity_near hu
  have z := r2_n1 (by rintro rfl; simp at hN) e
  refine ⟨ζ, eq_one_of_pow_eq_one_of_norm_sub_one_lt₄ hN (by rw [← pow_mul, mul_comm, pow_mul, e, one_pow]) ?_, z, l⟩
  have := norm_sub_lt_of_lt_of_lt₂ h ((norm_pow_sub_pow_le_norm_sub₄ hu.le z.le M).trans_lt l)
  simpa using this

theorem r2_frob {x y : Qb p} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (b : ℕ) : ∃ r : Qb p, ‖r‖ ≤ 1 ∧ (x + y) ^ p ^ b = x ^ p ^ b + y ^ p ^ b + p * x * y * r := by
  obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq (Fact.out : p.Prime) (⟨x, r2_O.2 hx⟩ : algebraicIntegerValuationSubring p) ⟨y, r2_O.2 hy⟩ b
  exact ⟨r, r2_O.1 r.2, by simpa using congrArg Subtype.val hr⟩

theorem r2_con {x y : Qb p} {b : ℕ} (hb : b ≠ 0) {r s : ℝ} (hy : ‖y‖ ≤ 1) (r1 : r ≤ 1) (pr : ‖(p : Qb p)‖ ≤ r) (sr : s ≤ r) (h : ‖x - y‖ ≤ s) :
    ‖x ^ p ^ b - y ^ p ^ b‖ ≤ r * s := by
  obtain ⟨t, ht, e⟩ := r2_frob (h.trans (sr.trans r1)) hy b
  have s0 := (norm_nonneg _).trans h
  have : x ^ p ^ b - y ^ p ^ b = (x - y) ^ p ^ b + p * (x - y) * y * t := by rw [sub_add_cancel] at e; rw [e]; ring
  rw [this]
  refine r2_add ?_ (r2_mul (r2_mul (by rw [norm_mul]; gcongr; linarith) hy) ht)
  rw [norm_pow]
  calc _ ≤ s ^ p ^ b := by gcongr
    _ ≤ s ^ 2 := pow_le_pow_of_le_one s0 (sr.trans r1) (Nat.one_lt_pow hb (Fact.out : p.Prime).one_lt)
    _ ≤ r * s := by rw [sq]; gcongr

theorem r2_iter {B : Subring (Qb p)} (hB : ∀ x ∈ B, ‖x‖ ≤ 1) {D u : Qb p} (DB : D ∈ B) (D1 : ‖D‖ < 1) {g h : Qb p → Qb p} (hg : g ∈ nonexpansiveDiscMapsPreserving B) (hh : h ∈ nonexpansiveDiscMapsPreserving B)
    (u1 : ‖u - 1‖ < 1) {b : ℕ} (hb : b ≠ 0) {ε : ℝ} (e0 : 0 < ε) (e1 : ε < 1) (hu : ‖u - ((u + D * g u) ^ p ^ b - D * h u)‖ ≤ ε) :
    ∃ a ∈ B, ‖u - (1 + D * a)‖ ≤ ε := by
  obtain ⟨r, r1, a1, a2, a3, a4⟩ : ∃ r : ℝ, r < 1 ∧ ‖u - 1‖ ≤ r ∧ ‖D‖ ≤ r ∧ ‖(p : Qb p)‖ ≤ r ∧ ε ≤ r :=
    ⟨max (max ‖u - 1‖ ‖D‖) (max ‖(p : Qb p)‖ ε), max_lt (max_lt u1 D1) (max_lt padicAlgCl_norm_prime_lt_one₂ e1), by simp, by simp, by simp, by simp⟩
  have r0 : 0 ≤ r := e0.le.trans a4
  have un := (norm_eq_one_of_norm_sub_one_lt_one₆ u1).le
  have pw : ∀ c ∈ B, ∀ n : ℕ, ∃ c' ∈ B, (1 + D * c) ^ n = 1 + D * c' := fun c hc n => by
    induction n with
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | succ n ih =>
      obtain ⟨c', h1, h2⟩ := ih
      exact ⟨c + c' + D * c * c', add_mem (add_mem hc h1) (mul_mem (mul_mem DB hc) h1), by rw [pow_succ, h2]; ring⟩
  have st : ∀ k : ℕ, ∃ a ∈ B, ‖u - (1 + D * a)‖ ≤ max ε (r ^ (k + 1)) := fun k => by
    induction k with
    | zero => exact ⟨0, zero_mem _, by simp [a1]⟩
    | succ k ih =>
      obtain ⟨a, ha, l⟩ := ih
      have yB : 1 + D * a ∈ B := add_mem (one_mem _) (mul_mem DB ha)
      obtain ⟨y, hy⟩ : ∃ y, y = 1 + D * a := ⟨_, rfl⟩
      rw [← hy] at l yB
      obtain ⟨c, hc, e⟩ := pw (a + g y) (add_mem ha (hg.1 y yB)) (p ^ b)
      have e' : (y + D * g y) ^ p ^ b = 1 + D * c := by rw [← e]; congr 1; rw [mul_add, ← add_assoc, ← hy]
      refine ⟨c - h y, sub_mem hc (hh.1 y yB), ?_⟩
      have sr : max ε (r ^ (k + 1)) ≤ r := max_le a4 (pow_le_of_le_one r0 r1.le (by omega))
      have rs : r * max ε (r ^ (k + 1)) ≤ max ε (r ^ (k + 1 + 1)) := by
        rw [mul_max_of_nonneg _ _ r0, ← pow_succ']
        exact max_le_max (mul_le_of_le_one_left e0.le r1.le) le_rfl
      have : u - (1 + D * (c - h y)) = (u - ((u + D * g u) ^ p ^ b - D * h u)) + (((u + D * g u) ^ p ^ b - (y + D * g y) ^ p ^ b) - D * (h u - h y)) := by
        rw [e']; ring
      rw [this]
      refine r2_add (hu.trans (le_max_left _ _)) (le_trans (r2_sub (r2_con hb (hB _ (add_mem yB (mul_mem DB (hg.1 y yB)))) r1.le a3 sr ?_) ?_) rs)
      · have : u + D * g u - (y + D * g y) = (u - y) + (g u - g y) * D := by ring
        rw [this]; exact r2_add l (r2_mul ((hg.2 u y un (hB y yB)).2.trans l) D1.le)
      · rw [norm_mul]; exact mul_le_mul a2 ((hh.2 u y un (hB y yB)).2.trans l) (norm_nonneg _) r0
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one e0 r1
  obtain ⟨a, ha, l⟩ := st k
  exact ⟨a, ha, l.trans (max_le le_rfl ((pow_le_pow_of_le_one r0 r1.le (by omega)).trans hk.le))⟩

theorem eval_mem_subring_of_coeff_mem {T : Subring (Qb p)} {P : (Qb p)[X]} (h : ∀ i, P.coeff i ∈ T) {w : Qb p} (hw : w ∈ T) : P.eval w ∈ T := by
  rw [eval_eq_sum_range]; exact sum_mem fun i _ => mul_mem (h i) (pow_mem hw i)

theorem r2_tay {T : Subring (Qb p)} {P : (Qb p)[X]} (h : ∀ i, P.coeff i ∈ T) {w : Qb p} (hw : w ∈ T) :
    ∃ Q : (Qb p)[X], (∀ i, Q.coeff i ∈ T) ∧ ∀ x, P.eval (x + w) = P.eval w + (derivative P).eval w * x + x ^ 2 * Q.eval x := by
  refine ⟨divX (divX (taylor w P)), fun i => ?_, fun x => ?_⟩
  · rw [coeff_divX, coeff_divX, taylor_coeff]
    exact eval_mem_subring_of_coeff_mem (fun j => by rw [hasseDeriv_coeff]; exact mul_mem (natCast_mem _ _) (h _)) hw
  · have a := congrArg (eval x) (divX_mul_X_add (taylor w P))
    have b := congrArg (eval x) (divX_mul_X_add (divX (taylor w P)))
    simp only [eval_add, eval_mul, eval_X, eval_C, coeff_divX, zero_add, taylor_coeff_zero, taylor_coeff_one, taylor_eval] at a b
    rw [← a, ← b]; ring
end ProPGrothendieck.CurveTowers.R
