import Gln.AutomorphicForms.GeneralLinear.Proofs.SelbergMembership.GammaFactors.Cancellation

open Filter Complex
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SelbergMembership_gam
open GeneralLinearForms.SelbergMembership

lemma h_two (u : ℂ) : g (u + 2) * g (2 - (u + 2)) = -(g u * g (2 - u)) := by
  rw [g_rec u, show 2 - (u + 2) = -u by ring, g_rec (-u), show -u + 2 = 2 - u by ring]; ring

lemma d_two (u : ℂ) : dl (u + 2) + dl (2 - (u + 2)) = dl u + dl (2 - u) := by
  rw [dl_eq_dl_add_two_add_ite u, show 2 - (u + 2) = -u by ring, dl_eq_dl_add_two_add_ite (-u), show -u + 2 = 2 - u by ring]
  simp only [neg_eq_zero]; ring

lemma h_k (k : ℕ) (u : ℂ) : g (u + 2 * k) * g (2 - (u + 2 * k)) = (-1) ^ k * (g u * g (2 - u)) := by
  induction k with
  | zero => simp
  | succ k ih => rw [show u + 2 * ((k + 1 : ℕ) : ℂ) = u + 2 * k + 2 by push_cast; ring, h_two, ih]; ring

lemma d_k (k : ℕ) (u : ℂ) : dl (u + 2 * k) + dl (2 - (u + 2 * k)) = dl u + dl (2 - u) := by
  induction k with
  | zero => simp
  | succ k ih => rw [show u + 2 * ((k + 1 : ℕ) : ℂ) = u + 2 * k + 2 by push_cast; ring, d_two, ih]

lemma cg_cons (c : ℂ) (C : Multiset ℂ) (s : ℂ) : cg (c ::ₘ C) s = g (1 - s + conj c) * cg C s := by
  simp [cg, invGammaProd_cons, g_conj]

lemma mv_fn (A C : Multiset ℂ) (a c : ℂ) (k : ℕ) (h : a + conj c = 1 - 2 * k) (s : ℂ) :
    ig ((a + 2 * k) ::ₘ A) s * cg (c ::ₘ C) s = (-1) ^ k * (ig (a ::ₘ A) s * cg ((c + 2 * k) ::ₘ C) s) := by
  rw [invGammaProd_cons, invGammaProd_cons, cg_cons, cg_cons]
  have e := h_k k (s + a)
  have e1 : 1 - s + conj c = 2 - (s + a + 2 * k) := by linear_combination h
  have e2 : 1 - s + conj (c + 2 * k) = 2 - (s + a) := by simp only [map_add, map_mul, map_ofNat, map_natCast]; linear_combination h
  rw [e1, e2, ← add_assoc]
  linear_combination (ig A s * cg C s) * e

lemma mv_n (A C : Multiset ℂ) (a c : ℂ) (k : ℕ) (h : a + conj c = 1 - 2 * k) (s : ℂ) :
    n ((a + 2 * k) ::ₘ A) s + n (c ::ₘ C) (1 - conj s) = n (a ::ₘ A) s + n ((c + 2 * k) ::ₘ C) (1 - conj s) := by
  rw [n_cons, n_cons, n_cons, n_cons, ← gammaAuxiliary_conj (1 - conj s + c), ← gammaAuxiliary_conj (1 - conj s + (c + 2 * k))]
  have e := d_k k (s + a)
  have e1 : conj (1 - conj s + c) = 2 - (s + a + 2 * k) := by simp only [map_add, map_sub, map_one, conj_conj]; linear_combination h
  have e2 : conj (1 - conj s + (c + 2 * k)) = 2 - (s + a) := by
    simp only [map_add, map_sub, map_one, conj_conj, map_mul, map_ofNat, map_natCast]; linear_combination h
  rw [e1, e2, ← add_assoc s a]
  omega

lemma find (A C : Multiset ℂ) (P : ∀ s : ℂ, 0 < s.re → n A s ≤ n C (1 - conj s)) (a : ℂ) (ha : a ∈ A) (h0 : a.re < 0) :
    ∃ c ∈ C, ∃ j : ℕ, a + conj c = 1 - 2 * ((j + 1 : ℕ) : ℂ) := by
  obtain ⟨A, rfl⟩ := Multiset.exists_cons_of_mem ha
  have h := P (-a) (by simpa using h0)
  have z : Gammaℝ 0 = 0 := Gammaℝ_eq_zero_iff.2 ⟨0, by simp⟩
  rw [n_cons, neg_add_cancel, dl, if_pos z] at h
  by_contra hc
  have : n C (1 - conj (-a)) = 0 := by
    apply Multiset.sum_eq_zero
    intro x hx
    obtain ⟨c, hcC, rfl⟩ := Multiset.mem_map.1 hx
    rw [← gammaAuxiliary_conj]
    refine if_neg fun hz => hc ⟨c, hcC, ?_⟩
    obtain ⟨j, hj⟩ := Gammaℝ_eq_zero_iff.1 hz
    refine ⟨j, ?_⟩
    simp only [map_add, map_sub, map_one, conj_conj] at hj
    push_cast; linear_combination hj
  omega

lemma n_pos (A : Multiset ℂ) (h : ∀ a ∈ A, 0 ≤ a.re) (s : ℂ) (hs : 0 < s.re) : n A s = 0 := by
  apply Multiset.sum_eq_zero
  intro x hx
  obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hx
  exact dl_eq_zero_of_re_pos (by have := h c hc; simp; linarith)

lemma n_cnt (A : Multiset ℂ) (x : ℂ) : n A (-x) = n A (-x + 2) + A.count x := by
  induction A using Multiset.induction_on with
  | empty => simp [n]
  | cons a A ih =>
    rw [n_cons, n_cons, ih, dl_eq_dl_add_two_add_ite (-x + a), Multiset.count_cons, show -x + a + 2 = -x + 2 + a by ring]
    simp only [neg_add_eq_zero]
    omega

def M (A : Multiset ℂ) : ℕ := (A.map fun a => ⌈-a.re⌉₊).sum

lemma up_le (a : ℂ) (k : ℕ) : ⌈-(a + 2 * k).re⌉₊ ≤ ⌈-a.re⌉₊ := Nat.ceil_mono (by simp)

lemma up_lt (a : ℂ) (j : ℕ) (h : a.re < 0) : ⌈-(a + 2 * ((j + 1 : ℕ) : ℂ)).re⌉₊ < ⌈-a.re⌉₊ := by
  have h1 : 1 ≤ ⌈-a.re⌉₊ := Nat.one_le_ceil_iff.2 (by linarith)
  have h2 := Nat.le_ceil (-a.re)
  have h3 : ⌈-(a + 2 * ((j + 1 : ℕ) : ℂ)).re⌉₊ ≤ ⌈-a.re⌉₊ - 1 := by
    apply Nat.ceil_le.2
    rw [Nat.cast_sub h1]
    have : (0 : ℝ) ≤ j := j.cast_nonneg
    simp; linarith
  omega

theorem core (N : ℕ) : ∀ A C : Multiset ℂ, M A + M C < N → (∀ s, n A s + n A (1 - conj s) = n C s + n C (1 - conj s)) →
    (∀ s : ℂ, 0 < s.re → n A s ≤ n C (1 - conj s)) →
    ∃ (μ : Multiset ℂ) (c : ℂ), μ.card = A.card ∧ (∀ x ∈ μ, 0 ≤ x.re) ∧ c ≠ 0 ∧ ∀ s, cg C s * ig μ s = c * ig A s * cg μ s := by
  induction N with
  | zero => intro A C h; omega
  | succ N ih =>
    intro A C hM S P
    have P' : ∀ s : ℂ, 0 < s.re → n C s ≤ n A (1 - conj s) := fun s hs => by have := S s; have := P s hs; omega
    by_cases hpos : (∀ a ∈ A, 0 ≤ a.re) ∧ ∀ a ∈ C, 0 ≤ a.re
    · have e : ∀ s, n A s = n C s := fun s => by
        by_cases hs : 0 < s.re
        · rw [n_pos A hpos.1 s hs, n_pos C hpos.2 s hs]
        · have := S s
          rwa [n_pos A hpos.1 (1 - conj s) (by simp; linarith), n_pos C hpos.2 (1 - conj s) (by simp; linarith)] at this
      have : A = C := by
        ext x
        have h1 := n_cnt A x
        have h2 := n_cnt C x
        rw [e, e] at h1; omega
      subst this
      exact ⟨A, 1, rfl, hpos.1, one_ne_zero, fun s => by ring⟩
    · have : ∃ a ∈ A, ∃ c ∈ C, ∃ j : ℕ, a + conj c = 1 - 2 * ((j + 1 : ℕ) : ℂ) ∧ (a.re < 0 ∨ c.re < 0) := by
        rcases not_and_or.1 hpos with h | h
        · push Not at h
          obtain ⟨a, ha, h0⟩ := h
          obtain ⟨c, hc, j, e⟩ := find A C P a ha h0
          exact ⟨a, ha, c, hc, j, e, Or.inl h0⟩
        · push Not at h
          obtain ⟨c, hc, h0⟩ := h
          obtain ⟨a, ha, j, e⟩ := find C A P' c hc h0
          refine ⟨a, ha, c, hc, j, ?_, Or.inr h0⟩
          have := congrArg conj e
          simp only [map_add, map_sub, map_one, conj_conj, map_mul, map_ofNat, map_natCast] at this
          linear_combination this
      obtain ⟨a, ha, c, hc, j, e, h0⟩ := this
      obtain ⟨A, rfl⟩ := Multiset.exists_cons_of_mem ha
      obtain ⟨C, rfl⟩ := Multiset.exists_cons_of_mem hc
      have e' : c + conj a = 1 - 2 * ((j + 1 : ℕ) : ℂ) := by
        have := congrArg conj e
        simp only [map_add, map_sub, map_one, conj_conj, map_mul, map_ofNat, map_natCast] at this
        linear_combination this
      have m1 := mv_n A C a c _ e
      have m2 := mv_n C A c a _ e'
      obtain ⟨μ, ε, h1, h2, h3, h4⟩ := ih ((a + 2 * ((j + 1 : ℕ) : ℂ)) ::ₘ A) ((c + 2 * ((j + 1 : ℕ) : ℂ)) ::ₘ C)
        (by
          simp only [M, Multiset.map_cons, Multiset.sum_cons] at hM ⊢
          have := up_le a (j + 1)
          have := up_le c (j + 1)
          rcases h0 with h | h
          · have := up_lt a j h; omega
          · have := up_lt c j h; omega)
        (fun s => by have := m1 s; have := m2 s; have := S s; omega)
        (fun s hs => by have := m1 s; have := P s hs; omega)
      refine ⟨μ, (-1) ^ (j + 1) * ε, by simpa using h1, h2, mul_ne_zero (by simp) h3, ?_⟩
      apply eq_of_mul_entire_eq_of_continuous (differentiable_invGammaProd _) (invGammaProd_ne_zero ((a + 2 * ((j + 1 : ℕ) : ℂ)) ::ₘ A))
      · exact (cg_diff _).continuous.mul (differentiable_invGammaProd _).continuous
      · exact (continuous_const.mul (differentiable_invGammaProd _).continuous).mul (cg_diff _).continuous
      · intro s
        linear_combination ig μ s * mv_fn A C a c _ e s + (-1) ^ (j + 1) * ig (a ::ₘ A) s * h4 s

end GeneralLinearForms.Proofs₂.SelbergMembership_gam
