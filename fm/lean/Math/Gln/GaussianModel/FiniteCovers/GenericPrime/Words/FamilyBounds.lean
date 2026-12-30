import Gln.GaussianModel.FiniteCovers.GenericPrime.Words.TwistedWordShifts
import Gln.GaussianModel.FiniteCovers.GenericPrime.Words.Sizes
import Gln.GaussianModel.FiniteCovers.IsolatedValues.CrossingPairings

noncomputable section
namespace FiniteCoverTheory.Generic.WordFamilyBounds
open GaussianFoundations GaussianFoundations.Flag Set Real Entropy Isolation Isolation.Basics Matrix
variable {L : Lin} [World L] {Z : Flow} {C : Constants L} {G : Gauss C}

section
variable {Ω : Type} [Fintype Ω] {α β : Type*} (M : Model G Ω) {k : Ω → α} {w : Ω → β} {T ε x : ℝ}

theorem sqrt_scaled (p : 0 < T) (e : 0 < ε) (h : x ≤ ε ^ 2 * T) : (√T)⁻¹ * √x ≤ ε := by
  grw [inv_mul_le_iff₀' (by positivity), h, sqrt_mul (by positivity), sqrt_sq e.le]

theorem pair_scaled (p : 0 < T) (y z : L.SubspaceFlag) : pair ((√T)⁻¹ • y) ((√T)⁻¹ • z) = pair y z / T := by
  rw [pair_smul_left _ _ (by positivity), pair_smul_right _ _ (by positivity), ← mul_assoc, ← mul_inv, mul_self_sqrt p.le, inv_mul_eq_div]

theorem norm_scaled (p : 0 < T) (y : L.SubspaceFlag) : ‖(√T)⁻¹ • y‖ ^ 2 = ‖y‖ ^ 2 / T := by simpa using pair_scaled p y y

theorem d2_scaled (p : 0 < T) (e : 0 < ε) (h : 2 * Entropy.gap k w ≤ ε ^ 2 * T) : d2 ((√T)⁻¹ • M.flag k) ((√T)⁻¹ • M.flag w) ≤ ε := by
  grw [Flag.d2_smul _ _ (by positivity), M.d2_flag_le_gap, sqrt_scaled p e h]

theorem meanOn_scaled (p : 0 < T) (e : 0 < ε) (h : given k w ≤ ε ^ 2 * T) (t) : -ε ≤ ((√T)⁻¹ • M.neg w).meanOn (((√T)⁻¹ • M.flag k) t) := by
  have s : 0 < (√T)⁻¹ := by positivity
  grw [neg_le, Flag.smul_apply _ s, ← pair_ind, pair_smul_left _ _ s.le, ← mul_neg, neg_meanOn_le, sqrt_scaled p e h]

end

variable (F : Coef Z) {n N d k j : ℕ} {H K s ε : ℝ} {S : Set ℕ} {U A B : Set Z}

structure Moderate (n N d k : ℕ) (H K s : ℝ) (S : Set ℕ) (U V : Set Z) : Prop where
  big : 8 ≤ n
  two : 2 ≤ H
  level : 17 * H ^ 5 ≤ 2 ^ (n / 8 : ℝ)
  pos : 0 < d
  pow_le : ∀ i ≤ k, d ^ i ≤ H
  card_le : N ≤ H
  small : |s| ≤ 2 ^ (n / 8 : ℝ)
  twist : ∀ q ∈ S, 0 < q ^ F.a ∧ (q ^ F.a : ℕ) ≤ H
  coprime : ∀ q ∈ S, d.Coprime (q ^ F.a)
  length : ∀ q ∈ S, |logb 2 N - logb 2 (q ^ F.a : ℕ) - logb 2 d| ≤ K
  sized : ∀ z ∈ U, ∀ i ≤ k, Sized n ((d : ℝ) ^ i • F.form z)
  crosses : ∀ z ∈ U, ∀ θ ∈ V, Crosses n (F.form z) (F.dir (z * θ)) (F.f θ)

namespace Moderate
variable {F} {V : Set Z} {z θ : Z} {q i : ℕ}

section
variable (h : Moderate F n N d k H K s S U V)
include h

theorem error_le : 17 * 2 ^ (-(n / 8 : ℝ)) ≤ (H ^ 5)⁻¹ := by
  have := h.two
  grw [rpow_neg zero_le_two, ← h.level]; apply le_of_eq; field_simp

theorem word_le (l : i ≤ k) : 2 ^ wordLen d i ≤ H := le_trans (mod_cast pow_wordLen_le h.pos i) (h.pow_le i l)

theorem mul_le (m : q ∈ S) {x : ℝ} (l : x ≤ H) : x * ((q ^ F.a : ℕ) * (H ^ 2)⁻¹) ≤ 1 := by
  have := h.two
  grw [l, (h.twist q m).2]; apply le_of_eq; field_simp

theorem le_level : H ≤ 2 ^ (n / 8 : ℝ) := by linarith [h.level, h.two, le_self_pow₀ (one_le_two.trans h.two) (n := 5) (by simp)]

theorem ent_mem (u : z ∈ U) (m : q ∈ S) (l : j ≤ k) :
    ent (markVar (n := n) (wordLen d (k - j)) (q ^ F.a) ((d : ℝ) ^ j • F.form z)) ∈ Icc (wordLen d (k - j) - 1 : ℝ) (wordLen d (k - j)) := by
  have := h.two
  obtain ⟨r, -, a, b, -⟩ := exists_root n
  simpa [markVar_eq, logb_pow] using ent_digit (h.sized z u j l) (h.big.trans' (by simp)) (B := 2 ^ wordLen d (k - j)) (h.twist q m).1 (by
    grw [(h.twist q m).2, Nat.cast_pow, Nat.cast_ofNat, h.word_le (k.sub_le j), b, ← a, ← h.le_level, sq])

theorem shifts [NeZero N] (u : z ∈ U) (v : θ ∈ V) (l : j ≤ k) {g : ℝ} (near : |s * F.f θ - g| ≤ (H ^ 5)⁻¹) (m : ℤ) {g' : ℝ} (e : d ^ j * g = g' + m) :
    Shifts n N (H ^ 2)⁻¹ ((d : ℝ) ^ j • F.form z) (s • F.dir (z * θ)) g' := by
  have := h.two
  rw [← Nat.cast_pow]
  refine (shifts_of_crosses (h.crosses z u θ v) ?_).mul (d ^ j) (η := H * (H ^ 5)⁻¹) ⟨m, ?_⟩ ?_
  · grw [h.card_le, h.small, h.le_level, ← rpow_add two_pos]
    exact rpow_le_rpow_of_exponent_le one_le_two (by linarith [n.cast_nonneg (α := ℝ)])
  · grw [sub_sub, ← e, Nat.cast_pow, ← mul_sub, abs_mul, near, abs_of_nonneg (by positivity), h.pow_le j l]
  · grw [h.error_le, Nat.cast_pow, h.pow_le j l, h.card_le]; field_simp; nlinarith

theorem shifts_of_nearInt [NeZero N] (u : z ∈ U) (v : θ ∈ V) (l : j ≤ k) (own : NearInt (H ^ 5)⁻¹ (s * F.f θ - ((d : ℝ) ^ (j + 1))⁻¹)) :
    Shifts n N (H ^ 2)⁻¹ ((d : ℝ) ^ j • F.form z) (s • F.dir (z * θ)) (d : ℝ)⁻¹ := by
  have := h.pos
  obtain ⟨i, x⟩ := own
  rw [sub_sub] at x
  exact h.shifts u v l x (d ^ j * i) (by push_cast; field_simp; ring)

theorem gates [NeZero N] (M : Model G (Box F.D n × Fin N)) (l : j ≤ k) (T : (0 : ℝ) < wordLen d k) (e : 0 < ε) (long : 160 ≤ ε ^ 2 * wordLen d k)
    {z₀ y y₀ : Z} {g : ℝ} (u : z ∈ U) (u₀ : z₀ ∈ U) (a : Shifts n N (H ^ 2)⁻¹ ((d : ℝ) ^ j • F.form z) (s • F.dir y) g)
    (a₀ : Shifts n N (H ^ 2)⁻¹ ((d : ℝ) ^ j • F.form z₀) (s • F.dir y₀) g) : ∃ γ ∈ range M.gate, ∀ q ∈ S,
      d2 (γ • markFam F (M.restrict .fst) d k j z₀ q) (markFam F (M.restrict .fst) d k j z q) ≤ ε ∧
      d2 (γ • testFam F M d k s y₀ q) (testFam F M d k s y q) ≤ ε := by
  have two := h.two
  obtain ⟨γ, near⟩ := exists_gate_linearForm_slight (h.sized z₀ u₀ j l) (h.sized z u j l) h.big
  obtain ⟨σ, x, y⟩ := a.gates a₀ (near.mono (by
    grw [pow_le_pow_right₀ (one_le_two.trans two) (by simp : 2 ≤ 5), ← h.error_le]; gcongr; norm_num) fun _ => rfl)
  refine ⟨_, ⟨σ.symm, rfl⟩, fun q m => ⟨?_, ?_⟩⟩
  · rw [markFam, markFam, smul_comm, Model.flag_restrict, Model.flag_restrict, Model.gate_smul_flag_eq_flag_comp_symm, σ.symm_symm]
    refine d2_scaled M T e ?_
    simp only [Lens.fst_get]; linarith [y _ _ (h.mul_le m (h.word_le (k.sub_le j)))]
  · rw [testFam, smul_comm, Model.gate_smul_neg, σ.symm_symm, M.neg_congr (x _)]
    exact (d2_self _).trans_le e.le

end

theorem families [NeZero N] (h : Moderate F n N d k H K s S U (A ∪ B)) (M : Model G (Box F.D n × Fin N)) (l : j < k) (e : 0 < ε) (K0 : 0 ≤ K)
    (long : 2 * K + 40 ≤ ε * wordLen d k) (longer : 160 ≤ ε ^ 2 * wordLen d k)
    (own : ∀ θ ∈ A, NearInt (H ^ 5)⁻¹ (s * F.f θ - ((d : ℝ) ^ (j + 1))⁻¹)) (others : ∀ θ ∈ B, ∃ i : ℤ, |s * F.f θ - i / (d : ℝ) ^ j| ≤ (H ^ 5)⁻¹) :
    Families ε ((k - j - 1 : ℝ) / k) (k : ℝ)⁻¹ S U A B (range M.gate) (markFam F (M.restrict .fst) d k j) (markFam F (M.restrict .fst) d k (j + 1))
      (testFam F M d k s) := by
  have d0 := h.pos
  have two := h.two
  have k0 := l.pos
  have T : (0 : ℝ) < wordLen d k := pos_of_mul_pos_right (by linarith) e.le
  have ratio {i} (l : i ≤ k) {x : ℝ} {c} (h : |x - i * logb 2 d| ≤ c) : |x / wordLen d k - i / k| ≤ (c + 1) / wordLen d k := by
    have a : |k * logb 2 d - wordLen d k| ≤ 1 := by have := wordLen_mem d k; exact abs_le.2 ⟨by linarith [this.2], by linarith [this.1]⟩
    rw [show x / wordLen d k - i / k = (x - i * logb 2 d + i / k * (k * logb 2 d - wordLen d k)) / wordLen d k by field_simp; ring]
    grw [abs_div, Nat.abs_cast, abs_add_le, h, abs_mul, a, abs_of_nonneg (by positivity), l, div_self (by positivity), mul_one]
  have size {j} (l : j ≤ k) {z q} (u : z ∈ U) (m : q ∈ S) :
      |ent (markVar (n := n) (wordLen d (k - j)) (q ^ F.a) ((d : ℝ) ^ j • F.form z)) / wordLen d k - (k - j) / k| ≤ ε / 2 := by
    obtain ⟨a, b⟩ := h.ent_mem u m l
    obtain ⟨a, b⟩ := wordLen_mem d (k - j)
    rw [← Nat.cast_sub l]
    exact (ratio (k.sub_le j) (c := 2) (abs_le.2 ⟨by linarith, by linarith⟩)).trans ((div_le_iff₀ T).2 (by linarith))
  have norm {j} (l : j ≤ k) {x : ℝ} (eq : x = (k - j) / k) (z) (u : z ∈ U) (q) (m : q ∈ S) : |‖markFam F (M.restrict .fst) d k j z q‖ ^ 2 - x| ≤ ε := by
    rw [markFam, norm_scaled T, Model.norm_flag, sq_sqrt (ent_nonneg _), eq]; linarith [size l u m]
  have test {q} (m : q ∈ S) (v : Fin F.D → ℝ) := given_testVar_near (n := n) (h.twist q m).1 v (by unfold logb; positivity) (h.length q m)
  have silent {j z θ q} (m : q ∈ S) (x : Shifts n N (H ^ 2)⁻¹ ((d : ℝ) ^ j • F.form z) (s • F.dir (z * θ)) 0) (q' t) :
      -ε ≤ (testFam F M d k s (z * θ) q').meanOn (markFam F (M.restrict .fst) d k j z q t) :=
    meanOn_scaled M T e ((x.silent (h.mul_le m (h.word_le (k.sub_le j))) _).trans (by linarith)) t
  have loud {z θ} (u : z ∈ U) (a : θ ∈ A) := h.shifts_of_nearInt u (.inl a) l.le (own θ a)
  refine ⟨norm l.le (by ring), norm l (by push_cast; ring), fun z q m => ?_, fun z u q m => ?_, fun z u θ b q m q' _ => silent m ?_ q',
    fun z u θ v q m q' _ => silent m ?_ q', fun z u θ a q m q' m' => ?_, fun z u θ a z₀ u₀ θ₀ a₀ => ?_⟩
  · rw [testFam, norm_scaled T, Model.norm_neg, sq_sqrt (given_nonneg ..), ← one_div, ← Nat.cast_one]
    exact (ratio k0 (c := K + 1) (by simpa using test m _)).trans ((div_le_iff₀ T).2 (by linarith))
  · have a := (abs_le.1 (size (j := j + 1) l u m)).1
    have b := (h.ent_mem (j := j + 1) u m l).2.trans (Nat.cast_le.2 (Nat.log_mono_right (Nat.pow_le_pow_right d0 (k.sub_le _))))
    have c := given_next (n := n) (d := d) (t := wordLen d (k - j)) (t' := wordLen d (k - (j + 1))) (by
      grw [pow_wordLen_le d0, ← le_pow_wordLen, ← pow_succ]; exact Nat.pow_le_pow_right d0 (by omega)) (q ^ F.a) ((d : ℝ) ^ j • F.form z)
    rw [smul_smul, ← pow_succ'] at c
    have r := (sqrt_le_sqrt (mul_le_mul b c (given_nonneg ..) T.le)).trans
      (sqrt_le_iff.2 ⟨by positivity, by change wordLen d k * (24 : ℝ) ≤ _; nlinarith⟩ : _ ≤ ε / 2 * wordLen d k)
    have x := (neg_le_neg r).trans ((M.restrict .fst).le_pair_flag_neg ..)
    rw [Model.pair_flag_neg, le_sub_iff_add_le] at x
    grw [markFam, markFam, pair_scaled T, Flag.pair_comm, ← x, add_div, neg_div, mul_div_cancel_right₀ _ T.ne']
    rw [Nat.cast_succ, ← sub_sub] at a; linarith
  · obtain ⟨i, x⟩ := others θ b
    exact h.shifts u (.inr b) l.le x i (by field_simp; ring)
  · obtain a | b := id v
    · obtain ⟨i, x⟩ := own θ a
      rw [sub_sub] at x
      exact h.shifts (j := j + 1) u v l x (1 + d ^ (j + 1) * i) (by push_cast; field_simp; ring)
    · obtain ⟨i, x⟩ := others θ b
      exact h.shifts (j := j + 1) u v l x (d * i) (by push_cast; field_simp; ring)
  · have x := (loud u a).audible (t := wordLen d (k - j)) d0 (h.mul_le m (by simpa using h.pow_le 1 k0))
      ((Nat.le_self_pow (by omega) d).trans (le_pow_wordLen ..)) (h.coprime q m) (h.coprime q' m')
    have q0 := (h.twist q' m').1
    have y := given_testVar_near (n := n) (N := N) (mul_pos d0 q0) (s • F.dir (z * θ)) le_rfl (K := K) (by
      rw [Nat.cast_mul, logb_mul (by positivity) (by positivity)]; convert h.length q' m' using 2; ring)
    have w := M.pair_flag_le (fun x => markVar (wordLen d (k - j)) (q ^ F.a) ((d : ℝ) ^ j • F.form z) x.1) (testVar (q' ^ F.a) (s • F.dir (z * θ)))
    rw [info] at w
    rw [markFam, testFam, pair_scaled T, div_le_iff₀ T, Model.flag_restrict, Model.pair_flag_neg]
    simp only [Lens.fst_get]
    linarith [(abs_le.1 y).2, (abs_le.1 (test m' (s • F.dir (z * θ)))).1, (inv_mul_le_iff₀ (Nat.cast_pos.2 k0)).2 (wordLen_mem d k).2]
  · exact h.gates M l.le T e longer u u₀ (loud u a) (loud u₀ a₀)

end Moderate
end FiniteCoverTheory.Generic.WordFamilyBounds
