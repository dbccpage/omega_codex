import Mathlib
import Gln.Functoriality.SmallRank.Statements.MaassForms.SatoTate
import Gln.Functoriality.SmallRank.Statements.ArtinConjecture.AbsoluteGaloisForm
import Gln.Functoriality.SmallRank.Statements.ArtinConjecture.FiniteExtensionForm
import Gln.Functoriality.SmallRank.LFunctions.SatoTate.TauberianKernels
section
open scoped Classical
noncomputable section
namespace ArtinSatoTate.FusionRules

def w (τ : ℝ) : ℕ → Multiset ℝ
  | 0 => {0}
  | k + 1 => (-(((k : ℝ) + 1) * τ)) ::ₘ (w τ k).map (· + τ)

theorem w_zero (τ : ℝ) : w τ 0 = {0} := rfl

theorem w_succ (τ : ℝ) (k : ℕ) : w τ (k + 1) = (-(((k : ℝ) + 1) * τ)) ::ₘ (w τ k).map (· + τ) := rfl

theorem map_sub_add (τ : ℝ) (s : Multiset ℝ) : (s.map (· - τ)).map (· + τ) = s := by
  simp [Multiset.map_map]

theorem map_add_sub (τ : ℝ) (s : Multiset ℝ) : (s.map (· + τ)).map (· - τ) = s := by
  simp [Multiset.map_map]

theorem w_succ' (τ : ℝ) (k : ℕ) : w τ (k + 1) = (((k : ℝ) + 1) * τ) ::ₘ (w τ k).map (· - τ) := by
  induction k with
  | zero =>
    simp only [w_succ, w_zero, Multiset.map_singleton]
    have e1 : ((((0 : ℕ) : ℝ) + 1) * τ) = τ := by simp
    rw [e1]
    have e2 : (0 : ℝ) + τ = τ := by simp
    have e3 : (0 : ℝ) - τ = -τ := by simp
    rw [e2, e3]
    exact Multiset.cons_swap _ _ _
  | succ k ih =>
    rw [w_succ τ (k + 1)]
    conv_lhs => rw [ih]
    conv_rhs => rw [w_succ τ k]
    rw [Multiset.map_cons, Multiset.map_cons, map_sub_add, map_add_sub]
    have e1 : ((k : ℝ) + 1) * τ + τ = (((k + 1 : ℕ) : ℝ) + 1) * τ := by push_cast; ring
    have e2 : -(((k : ℝ) + 1) * τ) - τ = -((((k + 1 : ℕ) : ℝ) + 1) * τ) := by push_cast; ring
    rw [e1, e2]
    exact Multiset.cons_swap _ _ _

theorem w_top (τ : ℝ) (k : ℕ) :
    w τ (k + 2) = (((k : ℝ) + 2) * τ) ::ₘ (-(((k : ℝ) + 2) * τ)) ::ₘ w τ k := by
  rw [w_succ' τ (k + 1), w_succ τ k, Multiset.map_cons, map_add_sub]
  have e1 : (((k + 1 : ℕ) : ℝ) + 1) = (k : ℝ) + 2 := by push_cast; ring
  have e2 : -(((k : ℝ) + 1) * τ) - τ = -(((k : ℝ) + 2) * τ) := by ring
  rw [e1, e2]

theorem weightString_add_three (τ : ℝ) (k : ℕ) :
    w τ (k + 3) = (((k : ℝ) + 3) * τ) ::ₘ (-(((k : ℝ) + 3) * τ)) ::ₘ w τ (k + 1) := by
  have h := w_top τ (k + 1)
  have e1 : (((k + 1 : ℕ) : ℝ) + 2) = (k : ℝ) + 3 := by push_cast; ring
  rw [e1] at h
  exact h

theorem w_shift (τ : ℝ) (k : ℕ) :
    (w τ (k + 1)).map (· + τ) + (w τ (k + 1)).map (· - τ) = w τ (k + 2) + w τ k := by
  have h1 : w τ (k + 2) = (-(((k : ℝ) + 2) * τ)) ::ₘ (w τ (k + 1)).map (· + τ) := by
    rw [w_succ τ (k + 1)]
    have e1 : (((k + 1 : ℕ) : ℝ) + 1) = (k : ℝ) + 2 := by push_cast; ring
    rw [e1]
  have h2 : (w τ (k + 1)).map (· - τ) = (-(((k : ℝ) + 2) * τ)) ::ₘ w τ k := by
    have h3 := w_top τ k
    rw [w_succ' τ (k + 1)] at h3
    have e1 : (((k + 1 : ℕ) : ℝ) + 1) = (k : ℝ) + 2 := by push_cast; ring
    rw [e1] at h3
    exact (Multiset.cons_inj_right _).1 h3
  rw [h2, h1, Multiset.add_cons, Multiset.cons_add]

theorem w_card (τ : ℝ) (k : ℕ) : Multiset.card (w τ k) = k + 1 := by
  induction k with
  | zero => simp [w_zero]
  | succ k ih => simp [w_succ, ih]

theorem w_abs (τ : ℝ) (k : ℕ) : ∀ x ∈ w τ k, |x| ≤ k * |τ| := by
  induction k with
  | zero => intro x hx; simp [w_zero] at hx; simp [hx]
  | succ k ih =>
    intro x hx
    rw [w_succ, Multiset.mem_cons] at hx
    rcases hx with rfl | hx
    · rw [abs_neg, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]
      push_cast; exact le_rfl
    · obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
      have := ih y hy
      have h2 := abs_add_le y τ
      push_cast; linarith

theorem not_mem_w {τ : ℝ} (hτ : τ ≠ 0) {k : ℕ} {r : ℝ} (hr : (k : ℝ) < r) :
    r * τ ∉ w τ k ∧ -(r * τ) ∉ w τ k := by
  have hr0 : 0 ≤ r := le_trans (Nat.cast_nonneg k) hr.le
  have ht : 0 < |τ| := abs_pos.2 hτ
  have hlt : (k : ℝ) * |τ| < r * |τ| := mul_lt_mul_of_pos_right hr ht
  constructor
  · intro h
    have := w_abs τ k _ h
    rw [abs_mul, abs_of_nonneg hr0] at this
    linarith
  · intro h
    have := w_abs τ k _ h
    rw [abs_neg, abs_mul, abs_of_nonneg hr0] at this
    linarith

theorem w_nodup {τ : ℝ} (hτ : τ ≠ 0) (k : ℕ) : (w τ k).Nodup := by
  induction k with
  | zero => simp [w_zero]
  | succ k ih =>
    rw [w_succ, Multiset.nodup_cons]
    refine ⟨?_, ih.map (add_left_injective τ)⟩
    intro h
    obtain ⟨y, hy, e⟩ := Multiset.mem_map.1 h
    have e' : y = -(((k : ℝ) + 2) * τ) := by linarith
    exact (not_mem_w hτ (k := k) (r := (k : ℝ) + 2) (by linarith)).2 (e' ▸ hy)

variable {C : Type} {ten : C → Multiset C} {wt : C → Multiset ℝ} {τ : ℝ}

theorem bind_W (hW : ∀ A, (ten A).bind wt = (wt A).map (· + τ) + (wt A).map (· - τ)) (T : Multiset C) :
    (T.bind ten).bind wt = (T.bind wt).map (· + τ) + (T.bind wt).map (· - τ) := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons A T ih =>
    rw [Multiset.cons_bind, Multiset.cons_bind, Multiset.add_bind, hW, ih, Multiset.map_add,
      Multiset.map_add]
    abel

theorem card_le_count (x : ℝ) (T : Multiset C) (h : ∀ A ∈ T, x ∈ (ten A).bind wt) :
    Multiset.card T ≤ Multiset.count x ((T.bind ten).bind wt) := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons A T ih =>
    rw [Multiset.cons_bind, Multiset.add_bind, Multiset.count_add, Multiset.card_cons]
    have h1 := ih (fun B hB => h B (Multiset.mem_cons_of_mem hB))
    have h2 : 0 < Multiset.count x ((ten A).bind wt) :=
      Multiset.count_pos.2 (h A (Multiset.mem_cons_self _ _))
    omega

end ArtinSatoTate.FusionRules
end
end
section
open scoped Classical
noncomputable section
namespace ArtinSatoTate.FusionRules

variable {C : Type} {ten : C → Multiset C} {wt : C → Multiset ℝ} {τ : ℝ}

theorem two (hτ : τ ≠ 0) (hrec : ∀ A B, (ten A).count B = (ten B).count A) (hne : ∀ A, wt A ≠ 0)
    (hW : ∀ A, (ten A).bind wt = (wt A).map (· + τ) + (wt A).map (· - τ)) {k : ℕ} {b A B : C}
    (hb : wt b = w τ (k + 1)) (hAB : wt A + wt B = w τ (k + 2)) (h1 : b ∈ ten A) (h2 : b ∈ ten B)
    (htop : ((k : ℝ) + 2) * τ ∈ wt A) :
    k = 0 ∧ ten B = {b} ∧ Multiset.card (wt B) = 1 := by
  obtain ⟨XA, hXA⟩ := Multiset.exists_cons_of_mem h1
  obtain ⟨XB, hXB⟩ := Multiset.exists_cons_of_mem h2
  obtain ⟨t, ht⟩ : ∃ t, t = ((k : ℝ) + 3) * τ := ⟨_, rfl⟩
  have eA : wt b + XA.bind wt = (wt A).map (· + τ) + (wt A).map (· - τ) := by
    rw [← hW A, hXA, Multiset.cons_bind]
  have eB : wt b + XB.bind wt = (wt B).map (· + τ) + (wt B).map (· - τ) := by
    rw [← hW B, hXB, Multiset.cons_bind]
  have eS : (wt A).map (· + τ) + (wt A).map (· - τ) + ((wt B).map (· + τ) + (wt B).map (· - τ))
      = w τ (k + 3) + w τ (k + 1) := by
    rw [← w_shift τ (k + 1), ← hAB, Multiset.map_add, Multiset.map_add]
    abel
  have eD : XA.bind wt + XB.bind wt = {t, -t} := by
    apply add_left_cancel (a := wt b + wt b)
    have e1 : wt b + wt b + (XA.bind wt + XB.bind wt)
        = (wt b + XA.bind wt) + (wt b + XB.bind wt) := by abel
    rw [e1, eA, eB, eS, weightString_add_three, ← hb, ← ht]
    simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]
    generalize ({t} : Multiset ℝ) = p
    generalize ({-t} : Multiset ℝ) = q
    abel
  have tnot : t ∉ wt b := by
    rw [hb, ht]
    exact (not_mem_w hτ (by push_cast; linarith)).1
  have tmem : t ∈ XA.bind wt := by
    have h : t ∈ wt b + XA.bind wt := by
      rw [eA]
      exact Multiset.mem_add.2 (Or.inl (Multiset.mem_map.2 ⟨_, htop, by rw [ht]; ring⟩))
    rcases Multiset.mem_add.1 h with h | h
    · exact absurd h tnot
    · exact h
  obtain ⟨C1, hC1, htC1⟩ := Multiset.mem_bind.1 tmem
  have hle1 : wt C1 ≤ XA.bind wt := Multiset.le_bind _ hC1
  have hleD : XA.bind wt ≤ {t, -t} := eD ▸ Multiset.le_add_right _ _
  have hAmem : A ∈ ten C1 := by
    apply Multiset.count_pos.1
    rw [hrec C1 A]
    apply Multiset.count_pos.2
    rw [hXA]
    exact Multiset.mem_cons_of_mem hC1
  have hleA : wt A ≤ (wt C1).map (· + τ) + (wt C1).map (· - τ) := by
    rw [← hW C1]
    exact Multiset.le_bind _ hAmem
  have hAw : wt A ≤ w τ (k + 2) := hAB ▸ Multiset.le_add_right _ _
  have nd : (wt A).Nodup := Multiset.nodup_of_le hAw (w_nodup hτ _)
  have hcard : 2 * Multiset.card (wt A) = k + 2 + Multiset.card (XA.bind wt) := by
    have h := congrArg Multiset.card eA
    simp only [Multiset.card_add, Multiset.card_map, hb, w_card] at h
    omega
  have key : ∀ x ∈ wt A, ∃ y ∈ wt C1, x = y + τ ∨ x = y - τ := by
    intro x hx
    rcases Multiset.mem_add.1 (Multiset.mem_of_le hleA hx) with h | h
    · obtain ⟨y, hy, e⟩ := Multiset.mem_map.1 h
      exact ⟨y, hy, Or.inl e.symm⟩
    · obtain ⟨y, hy, e⟩ := Multiset.mem_map.1 h
      exact ⟨y, hy, Or.inr e.symm⟩
  have xnot1 : ∀ x ∈ wt A, x ≠ t + τ := by
    intro x hx e
    apply (not_mem_w hτ (k := k + 2) (r := (k : ℝ) + 4) (by push_cast; linarith)).1
    have : ((k : ℝ) + 4) * τ = x := by rw [e, ht]; ring
    rw [this]
    exact Multiset.mem_of_le hAw hx
  have xnot2 : ∀ x ∈ wt A, x ≠ -t - τ := by
    intro x hx e
    apply (not_mem_w hτ (k := k + 2) (r := (k : ℝ) + 4) (by push_cast; linarith)).2
    have : -(((k : ℝ) + 4) * τ) = x := by rw [e, ht]; ring
    rw [this]
    exact Multiset.mem_of_le hAw hx
  have hy2 : ∀ y ∈ wt C1, y = t ∨ y = -t := by
    intro y hy
    have := Multiset.mem_of_le hleD (Multiset.mem_of_le hle1 hy)
    simpa using this
  have hsub : wt A ≤ {t - τ, -t + τ} := by
    apply (Multiset.le_iff_subset nd).2
    intro x hx
    obtain ⟨y, hy, e⟩ := key x hx
    have n1 := xnot1 x hx
    have n2 := xnot2 x hx
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
    rcases hy2 y hy with rfl | rfl <;> rcases e with e | e
    · exact absurd e n1
    · exact Or.inl e
    · exact Or.inr e
    · exact absurd e n2
  have c2 : Multiset.card (wt A) ≤ 2 := by
    simpa using Multiset.card_le_card hsub
  have n2 : Multiset.card (XA.bind wt) ≤ 2 := by
    simpa using Multiset.card_le_card hleD
  have n0 : Multiset.card (XA.bind wt) ≠ 0 := by
    intro h
    rw [Multiset.card_eq_zero] at h
    rw [h] at tmem
    simp at tmem
  have n1 : Multiset.card (XA.bind wt) ≠ 1 := by
    intro h
    obtain ⟨z, hz⟩ := Multiset.card_eq_one.1 h
    have hzt : z = t := by
      rw [hz] at tmem
      exact (Multiset.mem_singleton.1 tmem).symm
    have hy1 : ∀ y ∈ wt C1, y = t := by
      intro y hy
      have := Multiset.mem_of_le hle1 hy
      rw [hz] at this
      rw [Multiset.mem_singleton.1 this, hzt]
    have hsub1 : wt A ≤ {t - τ} := by
      apply (Multiset.le_iff_subset nd).2
      intro x hx
      obtain ⟨y, hy, e⟩ := key x hx
      have n1 := xnot1 x hx
      rw [hy1 y hy] at e
      rcases e with e | e
      · exact absurd e n1
      · exact Multiset.mem_singleton.2 e
    have c1 : Multiset.card (wt A) ≤ 1 := by
      simpa using Multiset.card_le_card hsub1
    omega
  have nn : Multiset.card (XA.bind wt) = 2 := by omega
  have hk : k = 0 := by omega
  have cA : Multiset.card (wt A) = 2 := by omega
  have nB : Multiset.card (XB.bind wt) = 0 := by
    have h := congrArg Multiset.card eD
    simp only [Multiset.card_add, Multiset.insert_eq_cons, Multiset.card_cons,
      Multiset.card_singleton] at h
    omega
  have hXB0 : XB = 0 := by
    rcases Multiset.empty_or_exists_mem XB with h | ⟨Y, hY⟩
    · exact h
    · exfalso
      have h0 : XB.bind wt = 0 := Multiset.card_eq_zero.1 nB
      have h3 : wt Y ≤ XB.bind wt := Multiset.le_bind _ hY
      rw [h0] at h3
      exact hne Y (Multiset.le_zero.1 h3)
  refine ⟨hk, ?_, ?_⟩
  · rw [hXB, hXB0]
    rfl
  · have h := congrArg Multiset.card hAB
    simp only [Multiset.card_add, w_card] at h
    omega

theorem step (hτ : τ ≠ 0) (hrec : ∀ A B, (ten A).count B = (ten B).count A) (hne : ∀ A, wt A ≠ 0)
    (hW : ∀ A, (ten A).bind wt = (wt A).map (· + τ) + (wt A).map (· - τ)) {k : ℕ} {a b : C}
    (ha : wt a = w τ k) (hb : wt b = w τ (k + 1)) (hc : (ten b).count a = 1) :
    (∃ c, wt c = w τ (k + 2) ∧ ten b = {c, a}) ∨
      (k = 0 ∧ ∃ B, B ≠ a ∧ ten B = {b} ∧ Multiset.card (wt B) = 1) := by
  have ham : a ∈ ten b := Multiset.count_pos.1 (by omega)
  obtain ⟨S, hS⟩ := Multiset.exists_cons_of_mem ham
  have haS : a ∉ S := by
    intro h
    have h1 : 0 < S.count a := Multiset.count_pos.2 h
    rw [hS, Multiset.count_cons_self] at hc
    omega
  have hWS : S.bind wt = w τ (k + 2) := by
    apply add_left_cancel (a := wt a)
    have h := hW b
    rw [hS, Multiset.cons_bind, hb, w_shift] at h
    rw [h, ha, add_comm]
  have hbm : ∀ A ∈ S, b ∈ ten A := by
    intro A hA
    apply Multiset.count_pos.1
    rw [hrec A b]
    apply Multiset.count_pos.2
    rw [hS]
    exact Multiset.mem_cons_of_mem hA
  have hx : ((k : ℝ) + 1) * τ ∈ wt b := by
    rw [hb, w_succ']
    exact Multiset.mem_cons_self _ _
  have hcS : Multiset.card S ≤ 2 := by
    have h := card_le_count (ten := ten) (wt := wt) (((k : ℝ) + 1) * τ) S
      (fun A hA => Multiset.mem_bind.2 ⟨b, hbm A hA, hx⟩)
    have e : (w τ (k + 1 + 2) + w τ (k + 1)) = (S.bind ten).bind wt := by
      rw [bind_W hW, hWS, w_shift]
    rw [← e, Multiset.count_add] at h
    have c1 := (Multiset.nodup_iff_count_le_one.1 (w_nodup hτ (k + 1 + 2))) (((k : ℝ) + 1) * τ)
    have c2 := (Multiset.nodup_iff_count_le_one.1 (w_nodup hτ (k + 1))) (((k : ℝ) + 1) * τ)
    omega
  have hS0 : Multiset.card S ≠ 0 := by
    intro h
    rw [Multiset.card_eq_zero] at h
    have h2 := congrArg Multiset.card hWS
    rw [h, w_card] at h2
    simp at h2
  have hcases : Multiset.card S = 1 ∨ Multiset.card S = 2 := by omega
  rcases hcases with h | h
  · obtain ⟨c, rfl⟩ := Multiset.card_eq_one.1 h
    left
    refine ⟨c, by simpa using hWS, ?_⟩
    rw [hS, Multiset.pair_comm]
    rfl
  · obtain ⟨A, B, rfl⟩ := Multiset.card_eq_two.1 h
    right
    have hAB : wt A + wt B = w τ (k + 2) := by
      rw [← hWS]
      simp [Multiset.insert_eq_cons]
    have hAm : A ∈ ({A, B} : Multiset C) := by simp
    have hBm : B ∈ ({A, B} : Multiset C) := by simp
    have htop : ((k : ℝ) + 2) * τ ∈ wt A + wt B := by
      rw [hAB, w_top]
      exact Multiset.mem_cons_self _ _
    rcases Multiset.mem_add.1 htop with h3 | h3
    · obtain ⟨hk, e1, e2⟩ := two hτ hrec hne hW hb hAB (hbm A hAm) (hbm B hBm) h3
      exact ⟨hk, B, fun e => haS (e ▸ hBm), e1, e2⟩
    · obtain ⟨hk, e1, e2⟩ := two hτ hrec hne hW hb (by rw [add_comm]; exact hAB) (hbm B hBm) (hbm A hAm) h3
      exact ⟨hk, A, fun e => haS (e ▸ hAm), e1, e2⟩

end ArtinSatoTate.FusionRules
end
end
section
open Filter Topology MeasureTheory Set Complex
open scoped FourierTransform SchwartzMap
noncomputable section
namespace ArtinSatoTate
namespace LaplaceFourierPhase

def ph (t v : ℝ) : ℂ := cexp (((-2 * Real.pi * t * v : ℝ) : ℂ) * I)

lemma norm_phase_eq_one (t v : ℝ) : ‖ph t v‖ = 1 := norm_exp_ofReal_mul_I _

lemma four (ψ : ℝ → ℂ) (v : ℝ) : 𝓕 ψ v = ∫ t : ℝ, ph t v * ψ t := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp only [ph, smul_eq_mul]

lemma phase (ε t u y : ℝ) : cexp (-(ε : ℂ) * u) * ph t (u - y) =
    cexp (-((ε : ℂ) + 2 * Real.pi * t * I) * u) * ph t (-y) := by
  unfold ph
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma fubini_integral_laplace_mul_fourier_eq (φ : ℝ → ℂ) (G : ℂ → ℂ) (C : ℝ) (hφ : Measurable φ) (hC : ∀ u, ‖φ u‖ ≤ C)
    (hG : ∀ z : ℂ, 0 < z.re → G z = ∫ u in Ioi (0 : ℝ), φ u * cexp (-z * u))
    (ψ : 𝓢(ℝ, ℂ)) {ε : ℝ} (hε : 0 < ε) (y : ℝ) :
    ∫ u in Ioi (0 : ℝ), φ u * cexp (-(ε : ℂ) * u) * 𝓕 (ψ : ℝ → ℂ) (u - y) =
      ∫ t : ℝ, ψ t * G ((ε : ℂ) + 2 * Real.pi * t * I) * ph t (-y) := by
  have hψm : Measurable (ψ : ℝ → ℂ) := ψ.continuous.measurable
  have hint : Integrable (Function.uncurry fun (u t : ℝ) =>
      φ u * cexp (-(ε : ℂ) * u) * (ph t (u - y) * ψ t))
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    have h1 : Integrable (fun u : ℝ => C * Real.exp (-ε * u)) (volume.restrict (Ioi (0 : ℝ))) :=
      (exp_neg_integrableOn_Ioi 0 hε).const_mul C
    have h2 : Integrable (fun t : ℝ => ‖ψ t‖) volume := ψ.integrable.norm
    refine (h1.mul_prod h2).mono' ?_ ?_
    · apply Measurable.aestronglyMeasurable
      unfold Function.uncurry ph
      have a1 : Measurable fun p : ℝ × ℝ => φ p.1 := hφ.comp measurable_fst
      have a2 : Measurable fun p : ℝ × ℝ => ψ p.2 := hψm.comp measurable_snd
      fun_prop
    · refine ae_of_all _ fun p => ?_
      obtain ⟨u, t⟩ := p
      simp only [Function.uncurry, norm_mul, norm_phase_eq_one, one_mul, Complex.norm_exp]
      have e : (-(ε : ℂ) * u).re = -ε * u := by simp
      rw [e]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hC u) (Real.exp_pos _).le) (norm_nonneg _)
  have hL : ∀ u : ℝ, φ u * cexp (-(ε : ℂ) * u) * 𝓕 (ψ : ℝ → ℂ) (u - y) =
      ∫ t : ℝ, φ u * cexp (-(ε : ℂ) * u) * (ph t (u - y) * ψ t) := fun u => by
    rw [four, integral_const_mul]
  have hR : ∀ t : ℝ, ∫ u in Ioi (0 : ℝ), φ u * cexp (-(ε : ℂ) * u) * (ph t (u - y) * ψ t) =
      ψ t * G ((ε : ℂ) + 2 * Real.pi * t * I) * ph t (-y) := fun t => by
    have h : ∀ u : ℝ, φ u * cexp (-(ε : ℂ) * u) * (ph t (u - y) * ψ t) =
        φ u * cexp (-((ε : ℂ) + 2 * Real.pi * t * I) * u) * (ψ t * ph t (-y)) := fun u => by
      have := phase ε t u y
      linear_combination (φ u * ψ t) * this
    simp_rw [h]
    rw [integral_mul_const, ← hG _ (by simpa using hε)]
    ring
  simp_rw [hL]
  rw [integral_integral_swap hint]
  simp_rw [hR]

lemma limL (φ : ℝ → ℂ) (C : ℝ) (hφ : Measurable φ) (hC : ∀ u, ‖φ u‖ ≤ C) (ψ : 𝓢(ℝ, ℂ)) (y : ℝ) :
    Tendsto (fun ε : ℝ => ∫ u in Ioi (0 : ℝ), φ u * cexp (-(ε : ℂ) * u) * 𝓕 (ψ : ℝ → ℂ) (u - y))
      (𝓝[>] 0) (𝓝 (∫ u in Ioi (0 : ℝ), φ u * 𝓕 (ψ : ℝ → ℂ) (u - y))) := by
  have hF : Continuous (𝓕 (ψ : ℝ → ℂ)) := (𝓕 ψ : 𝓢(ℝ, ℂ)).continuous
  have hFi : Integrable (fun u : ℝ => 𝓕 (ψ : ℝ → ℂ) (u - y)) :=
    Integrable.comp_sub_right (𝓕 ψ : 𝓢(ℝ, ℂ)).integrable y
  have hFm : Measurable (fun u : ℝ => 𝓕 (ψ : ℝ → ℂ) (u - y)) :=
    hF.measurable.comp (measurable_id.sub_const y)
  refine tendsto_integral_filter_of_dominated_convergence
    (fun u => C * ‖𝓕 (ψ : ℝ → ℂ) (u - y)‖) ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun ε => Measurable.aestronglyMeasurable ?_
    fun_prop
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hε' : (0 : ℝ) < ε := hε
    have hu' : (0 : ℝ) < u := hu
    have e : ‖cexp (-(ε : ℂ) * u)‖ ≤ 1 := by
      rw [Complex.norm_exp]
      have : (-(ε : ℂ) * u).re = -(ε * u) := by simp
      rw [this]
      exact Real.exp_le_one_iff.2 (by nlinarith [mul_pos hε' hu'])
    rw [norm_mul, norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    calc ‖φ u‖ * ‖cexp (-(ε : ℂ) * u)‖ ≤ ‖φ u‖ * 1 :=
          mul_le_mul_of_nonneg_left e (norm_nonneg _)
      _ ≤ C := by simpa using hC u
  · exact (hFi.norm.const_mul C).integrableOn
  · refine ae_of_all _ fun u => ?_
    have : Tendsto (fun ε : ℝ => φ u * cexp (-(ε : ℂ) * u) * 𝓕 (ψ : ℝ → ℂ) (u - y)) (𝓝 0)
        (𝓝 (φ u * cexp (-((0 : ℝ) : ℂ) * u) * 𝓕 (ψ : ℝ → ℂ) (u - y))) :=
      (Continuous.tendsto (by fun_prop) 0)
    simpa using this.mono_left nhdsWithin_le_nhds

lemma tendsto_integral_schwartz_vertical_line (G : ℂ → ℂ) (hG : ContinuousOn G {z | 0 ≤ z.re}) (ψ : 𝓢(ℝ, ℂ))
    (hψ : HasCompactSupport (ψ : ℝ → ℂ)) (y : ℝ) :
    Tendsto (fun ε : ℝ => ∫ t : ℝ, ψ t * G ((ε : ℂ) + 2 * Real.pi * t * I) * ph t (-y))
      (𝓝[>] 0) (𝓝 (∫ t : ℝ, ψ t * G (2 * Real.pi * t * I) * ph t (-y))) := by
  have hre : ∀ ε t : ℝ, ((ε : ℂ) + 2 * Real.pi * t * I).re = ε := fun ε t => by simp
  set S : Set ℂ := (fun p : ℝ × ℝ => (p.1 : ℂ) + 2 * Real.pi * p.2 * I) '' (Icc 0 1 ×ˢ tsupport ψ)
    with hSdef
  have hSc : IsCompact S := (isCompact_Icc.prod hψ).image (by fun_prop)
  have hSs : S ⊆ {z | 0 ≤ z.re} := by
    rintro _ ⟨⟨ε, t⟩, ⟨h1, -⟩, rfl⟩
    simpa using h1.1
  obtain ⟨M, hM⟩ := hSc.exists_bound_of_continuousOn (hG.mono hSs)
  have hph : Continuous fun t : ℝ => ph t (-y) := by unfold ph; fun_prop
  have hc : ∀ ε : ℝ, 0 ≤ ε → Continuous fun t : ℝ => G ((ε : ℂ) + 2 * Real.pi * t * I) :=
    fun ε hε => hG.comp_continuous (by fun_prop) fun t => by simpa using hε
  refine tendsto_integral_filter_of_dominated_convergence (fun t => ‖ψ t‖ * M) ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact ((ψ.continuous.mul (hc ε (le_of_lt hε))).mul hph).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε
    refine ae_of_all _ fun t => ?_
    rw [norm_mul, norm_phase_eq_one, mul_one, norm_mul]
    by_cases ht : t ∈ tsupport ψ
    · exact mul_le_mul_of_nonneg_left
        (hM _ ⟨(ε, t), ⟨⟨hε.1.le, hε.2.le⟩, ht⟩, rfl⟩) (norm_nonneg _)
    · rw [image_eq_zero_of_notMem_tsupport ht]
      simp
  · exact ψ.integrable.norm.mul_const M
  · refine ae_of_all _ fun t => ?_
    have hz : ((0 : ℝ) : ℂ) + 2 * Real.pi * t * I ∈ {z : ℂ | 0 ≤ z.re} := by simp
    have h1 : Tendsto (fun ε : ℝ => (ε : ℂ) + 2 * Real.pi * t * I) (𝓝[>] 0)
        (𝓝[{z : ℂ | 0 ≤ z.re}] (((0 : ℝ) : ℂ) + 2 * Real.pi * t * I)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        simpa using le_of_lt hε
    have h2 := ((hG _ hz).tendsto.comp h1).const_mul (ψ t) |>.mul_const (ph t (-y))
    simpa using h2

lemma rl (h : ℝ → ℂ) : Tendsto (fun y : ℝ => ∫ t : ℝ, h t * ph t (-y)) atTop (𝓝 0) := by
  have := (Real.zero_at_infty_fourier h).comp
    (tendsto_neg_atTop_atBot.mono_right (atBot_le_cocompact (α := ℝ)))
  refine this.congr fun y => ?_
  simp only [Function.comp, four, mul_comm]

end LaplaceFourierPhase
end ArtinSatoTate
end
end
section
open Filter Topology MeasureTheory Set Complex
open scoped FourierTransform SchwartzMap Classical
noncomputable section
namespace ArtinSatoTate
def Lap : Prop := ∀ (φ : ℝ → ℂ) (G : ℂ → ℂ) (C : ℝ), Measurable φ → (∀ u, ‖φ u‖ ≤ C) →
  ContinuousOn G {z | 0 ≤ z.re} → (∀ z : ℂ, 0 < z.re → G z = ∫ u in Ioi (0 : ℝ), φ u * cexp (-z * u)) →
  ∀ ψ : 𝓢(ℝ, ℂ), HasCompactSupport ψ →
    Tendsto (fun y : ℝ => ∫ u in Ioi (0 : ℝ), φ u * 𝓕 (ψ : ℝ → ℂ) (u - y)) atTop (𝓝 0)
def TauberianTheorem : Prop := ∀ (S : ℝ → ℝ) (A C : ℝ), Monotone S → (∀ x, 0 ≤ S x) → (∀ x, 1 ≤ x → S x ≤ C * x) →
  (∀ ψ : 𝓢(ℝ, ℂ), HasCompactSupport ψ → Tendsto (fun y : ℝ => ∫ u in Ioi (0 : ℝ),
    ((S (Real.exp u) * Real.exp (-u) - A : ℝ) : ℂ) * 𝓕 (ψ : ℝ → ℂ) (u - y)) atTop (𝓝 0)) →
  Tendsto (fun x => S x / x) atTop (𝓝 A)
def WienerIkeharaChebyshev : Prop := ∀ (b : ℕ → ℝ) (A C : ℝ) (G : ℂ → ℂ), (∀ n, 0 ≤ b n) → (∀ X : ℕ, ∑ n ∈ Finset.Icc 1 X, b n ≤ C * X) →
  ContinuousOn G {s | 1 ≤ s.re} → (∀ s : ℂ, 1 < s.re → G s = LSeries (fun n => (b n : ℂ)) s - A / (s - 1)) →
  Tendsto (fun X : ℕ => (∑ n ∈ Finset.Icc 1 X, b n) / X) atTop (𝓝 A)
def EntireNonvanishingEulerProduct (c : ℕ → Multiset ℂ) : Prop := ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ (∀ s : ℂ, 1 ≤ s.re → L s ≠ 0) ∧
  ∀ s : ℂ, 1 < s.re → HasProd (fun p : Nat.Primes => ((c p).map fun a => 1 - a * ((p : ℕ) : ℂ) ^ (-s)).prod⁻¹) (L s)
def LogDer : Prop := ∀ (c : ℕ → Multiset ℂ) (n : ℕ), (∀ p, (c p).card ≤ n ∧ ∀ a ∈ c p, ‖a‖ ≤ 1) → EntireNonvanishingEulerProduct c →
  ∃ G : ℂ → ℂ, ContinuousOn G {s | 1 ≤ s.re} ∧ ∀ s : ℂ, 1 < s.re →
    G s = LSeries (fun p => if p.Prime then (c p).sum * Real.log p else 0) s
def LogDerZ : Prop := ∃ G : ℂ → ℂ, ContinuousOn G {s | 1 ≤ s.re} ∧ ∀ s : ℂ, 1 < s.re →
    G s = LSeries (fun p => if p.Prime then (Real.log p : ℂ) else 0) s - 1 / (s - 1)
def PrimeNumberTheoremForL : Prop := ∀ (c : ℕ → Multiset ℂ) (n : ℕ), (∀ p, (c p).card ≤ n ∧ ∀ a ∈ c p, ‖a‖ ≤ 1) → EntireNonvanishingEulerProduct c →
  Tendsto (fun X : ℕ => (∑ p ∈ Nat.primesLE X, (c p).sum * Real.log p) / X) atTop (𝓝 0)
def LogPrimePartialSummation : Prop := ∀ (u : ℕ → ℂ) (K : ℝ), (∀ p, ‖u p‖ ≤ K) →
  Tendsto (fun X : ℕ => (∑ p ∈ Nat.primesLE X, u p * Real.log p) / X) atTop (𝓝 0) →
  Tendsto (fun X : ℕ => (∑ p ∈ Nat.primesLE X, u p) / Nat.primeCounting X) atTop (𝓝 0)
def Orth : Prop := ∀ k : ℕ, ∫ x in (-2 : ℝ)..2, (Polynomial.Chebyshev.S ℝ k).eval x * (1 / (2 * Real.pi) * √(4 - x ^ 2)) =
  if k = 0 then 1 else 0
def Weyl : Prop := ∀ x : ℕ → ℝ, (∀ p, x p ∈ Icc (-2 : ℝ) 2) → (∀ k : ℕ, 1 ≤ k → Tendsto (fun X : ℕ =>
    (∑ p ∈ Nat.primesLE X, (Polynomial.Chebyshev.S ℝ k).eval (x p)) / Nat.primeCounting X) atTop (𝓝 0)) →
  ∀ α β : ℝ, -2 ≤ α → α ≤ β → β ≤ 2 → Tendsto (fun X : ℕ =>
    ({p : ℕ | p ≤ X ∧ p.Prime ∧ x p ∈ Icc α β}.ncard : ℝ) / Nat.primeCounting X) atTop
      (𝓝 (∫ t in α..β, 1 / (2 * Real.pi) * √(4 - t ^ 2)))
def hs (α : ℂ) (k : ℕ) : Multiset ℂ := (Finset.range (k + 1)).val.map fun j => α ^ (k - j) * α⁻¹ ^ j
def SymmetricPowerLFunctions₂ : Prop := ∀ (N : ℕ) (lam : ℂ) (f : UpperHalfPlane → ℂ) (a : ℕ → ℂ), N ≠ 0 →
  MaassForm.IsMaassCuspFormGamma0 N 1 lam f → lam ≠ 1 / 4 →
  (∀ (p : ℕ) (hp : p.Prime), ¬ p ∣ N → ∀ z, MaassForm.hecke (1 : DirichletCharacter ℂ N) p hp.pos f z = a p * f z) →
  (∀ (M : ℕ) (ψ : DirichletCharacter ℂ M), M ≠ 0 → ψ ≠ 1 → {p : ℕ | p.Prime ∧ ψ p * a p ≠ a p}.Infinite) →
  ∃ α : ℕ → ℂ, (∀ p, ‖α p‖ = 1) ∧ {p : ℕ | p.Prime ∧ a p ≠ α p + (α p)⁻¹}.Finite ∧
    ∀ k : ℕ, 1 ≤ k → ∃ B : Finset ℕ, EntireNonvanishingEulerProduct fun p => if p ∈ B then 0 else hs (α p) k
def Fus : Prop := ∀ (C : Type) (ten : C → Multiset C) (wt : C → Multiset ℝ) (o π : C) (τ : ℝ), τ ≠ 0 →
  (∀ A B, (ten A).count B = (ten B).count A) → (∀ A, wt A ≠ 0) →
  (∀ A, (ten A).bind wt = (wt A).map (· + τ) + (wt A).map (· - τ)) → wt o = {0} → ten o = {π} →
  (∃ σ : ℕ → C, σ 0 = o ∧ σ 1 = π ∧ (∀ k, ten (σ (k + 1)) = {σ (k + 2), σ k}) ∧ ∀ k, (wt (σ k)).card = k + 1) ∨
  ∃ B, B ≠ o ∧ ten B = {π} ∧ (wt B).card = 1
end ArtinSatoTate
end
end
section
open Filter Topology Set Complex
noncomputable section
namespace ArtinSatoTate.LogarithmicDerivative₂

def x (p : ℕ) (a s : ℂ) : ℂ := a * (p : ℂ) ^ (-s)

lemma x_norm {p : ℕ} (hp : p.Prime) {a : ℂ} (ha : ‖a‖ ≤ 1) (s : ℂ) : ‖x p a s‖ ≤ (p : ℝ) ^ (-s.re) := by
  have h := Complex.norm_natCast_cpow_of_pos hp.pos (-s)
  rw [x, norm_mul, h, neg_re]
  exact mul_le_of_le_one_left (by positivity) ha

lemma pow_half {p : ℕ} (hp : p.Prime) {σ : ℝ} (hs : 1 ≤ σ) : (p : ℝ) ^ (-σ) ≤ 1 / 2 := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  calc (p : ℝ) ^ (-σ) ≤ (p : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    _ = (p : ℝ)⁻¹ := Real.rpow_neg_one _
    _ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) h2

lemma x_half {p : ℕ} (hp : p.Prime) {a : ℂ} (ha : ‖a‖ ≤ 1) {s : ℂ} (hs : 1 ≤ s.re) : ‖x p a s‖ ≤ 1 / 2 :=
  (x_norm hp ha s).trans (pow_half hp hs)

lemma sub_norm {z : ℂ} (h : ‖z‖ ≤ 1 / 2) : 1 / 2 ≤ ‖1 - z‖ := by
  have := norm_sub_norm_le (1 : ℂ) z
  rw [norm_one] at this
  linarith

lemma sub_ne {z : ℂ} (h : ‖z‖ ≤ 1 / 2) : 1 - z ≠ 0 := by
  intro h0
  have := sub_norm h
  rw [h0, norm_zero] at this
  linarith

lemma sub_slit {z : ℂ} (h : ‖z‖ ≤ 1 / 2) : 1 - z ∈ slitPlane := by
  left
  have := (Complex.abs_re_le_norm z).trans h
  rw [sub_re, one_re]
  linarith [(abs_le.mp this).2]

lemma norm_multiset_map_sum_le_card_mul₂ {α : Type} (m : Multiset α) (f : α → ℂ) (B : ℝ) (h : ∀ a ∈ m, ‖f a‖ ≤ B) :
    ‖(m.map f).sum‖ ≤ m.card * B := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
    have h1 := h a (Multiset.mem_cons_self a m)
    have h2 := ih fun b hb => h b (Multiset.mem_cons_of_mem hb)
    push_cast
    linarith [norm_add_le (f a) (m.map f).sum]

def lg (p : ℕ) (m : Multiset ℂ) (s : ℂ) : ℂ := (m.map fun a => -Complex.log (1 - x p a s)).sum
def dl (p : ℕ) (m : Multiset ℂ) (s : ℂ) : ℂ := (m.map fun a => x p a s / (1 - x p a s)).sum * (Real.log p : ℂ)
def hh (p : ℕ) (m : Multiset ℂ) (s : ℂ) : ℂ :=
  (m.map fun a => x p a s ^ 2 / (1 - x p a s)).sum * (Real.log p : ℂ)

lemma exp_logEulerFactor {p : ℕ} (hp : p.Prime) {m : Multiset ℂ} (hm : ∀ a ∈ m, ‖a‖ ≤ 1) {s : ℂ} (hs : 1 ≤ s.re) :
    cexp (lg p m s) = (m.map fun a => 1 - a * (p : ℂ) ^ (-s)).prod⁻¹ := by
  induction m using Multiset.induction_on with
  | empty => simp [lg]
  | cons a m ih =>
    have h1 := x_half hp (hm a (Multiset.mem_cons_self a m)) hs
    have h2 := ih fun b hb => hm b (Multiset.mem_cons_of_mem hb)
    rw [lg] at h2 ⊢
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.prod_cons, Complex.exp_add, h2, mul_inv,
      Complex.exp_neg]
    rw [Complex.exp_log (sub_ne h1), x]

lemma norm_logEulerFactor_le {p : ℕ} (hp : p.Prime) {m : Multiset ℂ} (hm : ∀ a ∈ m, ‖a‖ ≤ 1) {s : ℂ} (hs : 1 ≤ s.re) :
    ‖lg p m s‖ ≤ m.card * (3 / 2 * (p : ℝ) ^ (-s.re)) := by
  refine norm_multiset_map_sum_le_card_mul₂ _ _ _ fun a ha => ?_
  have h1 := x_half hp (hm a ha) hs
  have h2 : ‖Complex.log (1 - x p a s)‖ ≤ 3 / 2 * ‖x p a s‖ := by
    simpa [sub_eq_add_neg] using Complex.norm_log_one_add_half_le_self (z := -x p a s) (by rwa [norm_neg])
  show ‖-Complex.log (1 - x p a s)‖ ≤ _
  rw [norm_neg]
  exact h2.trans (by linarith [x_norm hp (hm a ha) s])

lemma hasDeriv_x {p : ℕ} (hp : p.Prime) (a s : ℂ) :
    HasDerivAt (x p a) (-(x p a s * (Real.log p : ℂ))) s := by
  have h0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h1 : HasDerivAt (fun w => a * (p : ℂ) ^ (-w)) (a * ((p : ℂ) ^ (-s) * Complex.log p * (-1))) s :=
    ((hasDerivAt_neg s).const_cpow (Or.inl h0)).const_mul a
  have e : -(x p a s * (Real.log p : ℂ)) = a * ((p : ℂ) ^ (-s) * Complex.log p * (-1)) := by
    rw [Complex.natCast_log, x]; ring
  rw [e]
  exact h1

lemma cont_x {p : ℕ} (hp : p.Prime) (a : ℂ) : Continuous (x p a) :=
  continuous_iff_continuousAt.2 fun s => (hasDeriv_x hp a s).continuousAt

lemma hasDeriv_one {p : ℕ} (hp : p.Prime) {a s : ℂ} (ha : ‖a‖ ≤ 1) (hs : 1 ≤ s.re) :
    HasDerivAt (fun w => -Complex.log (1 - x p a w)) (-(x p a s / (1 - x p a s) * (Real.log p : ℂ))) s := by
  have h1 := x_half hp ha hs
  have h2 := (((hasDeriv_x hp a s).const_sub 1).clog (sub_slit h1)).neg
  have e : -(x p a s / (1 - x p a s) * (Real.log p : ℂ)) =
      -(-(-(x p a s * (Real.log p : ℂ))) / (1 - x p a s)) := by ring
  rw [e]
  exact h2

lemma hasDerivAt_logEulerFactor {p : ℕ} (hp : p.Prime) {m : Multiset ℂ} (hm : ∀ a ∈ m, ‖a‖ ≤ 1) {s : ℂ} (hs : 1 ≤ s.re) :
    HasDerivAt (lg p m) (-dl p m s) s := by
  induction m using Multiset.induction_on with
  | empty =>
    have e1 : lg p 0 = fun _ => 0 := by funext w; simp [lg]
    have e2 : dl p 0 s = 0 := by simp [dl]
    rw [e1, e2, neg_zero]
    exact hasDerivAt_const s 0
  | cons a m ih =>
    have h1 := hasDeriv_one hp (hm a (Multiset.mem_cons_self a m)) hs
    have h2 := h1.add (ih fun b hb => hm b (Multiset.mem_cons_of_mem hb))
    have e1 : lg p (a ::ₘ m) = (fun w => -Complex.log (1 - x p a w)) + lg p m := by
      funext w; simp [lg]
    have e2 : -dl p (a ::ₘ m) s = -(x p a s / (1 - x p a s) * (Real.log p : ℂ)) + -dl p m s := by
      simp only [dl, Multiset.map_cons, Multiset.sum_cons]; ring
    rw [e1, e2]
    exact h2

lemma logDeriv_sub_higherTerms {p : ℕ} (hp : p.Prime) {m : Multiset ℂ} (hm : ∀ a ∈ m, ‖a‖ ≤ 1) {s : ℂ} (hs : 1 ≤ s.re) :
    dl p m s - hh p m s = m.sum * (Real.log p : ℂ) * (p : ℂ) ^ (-s) := by
  induction m using Multiset.induction_on with
  | empty => simp [dl, hh]
  | cons a m ih =>
    have h1 := sub_ne (x_half hp (hm a (Multiset.mem_cons_self a m)) hs)
    have ih' := ih fun b hb => hm b (Multiset.mem_cons_of_mem hb)
    have single : x p a s / (1 - x p a s) - x p a s ^ 2 / (1 - x p a s) = x p a s := by
      field_simp
    have hxd : x p a s = a * (p : ℂ) ^ (-s) := rfl
    simp only [dl, hh, Multiset.map_cons, Multiset.sum_cons] at ih' ⊢
    linear_combination ih' + (Real.log p : ℂ) * single + (Real.log p : ℂ) * hxd

lemma hh_cont {p : ℕ} (hp : p.Prime) {m : Multiset ℂ} (hm : ∀ a ∈ m, ‖a‖ ≤ 1) :
    ContinuousOn (hh p m) {s | 1 ≤ s.re} := by
  induction m using Multiset.induction_on with
  | empty =>
    have e : hh p 0 = fun _ => 0 := by funext w; simp [hh]
    rw [e]
    exact continuousOn_const
  | cons a m ih =>
    have ha := hm a (Multiset.mem_cons_self a m)
    have hd : ContinuousOn (fun w => 1 - x p a w) {s | 1 ≤ s.re} :=
      (continuous_const.sub (cont_x hp a)).continuousOn
    have h1 : ContinuousOn (fun w => x p a w ^ 2 / (1 - x p a w) * (Real.log p : ℂ)) {s | 1 ≤ s.re} :=
      (((cont_x hp a).pow 2).continuousOn.div hd
        fun w hw => sub_ne (x_half hp ha hw)).mul continuousOn_const
    have h2 := h1.add (ih fun b hb => hm b (Multiset.mem_cons_of_mem hb))
    refine h2.congr fun w _ => ?_
    simp only [Pi.add_apply, hh, Multiset.map_cons, Multiset.sum_cons]; ring

lemma norm_higherTerms_le {p : ℕ} (hp : p.Prime) {m : Multiset ℂ} (hm : ∀ a ∈ m, ‖a‖ ≤ 1) {s : ℂ} (hs : 1 ≤ s.re) :
    ‖hh p m s‖ ≤ m.card * (4 * (p : ℝ) ^ (-(3 / 2) : ℝ)) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
  have hl0 : 0 ≤ Real.log p := Real.log_nonneg hp1
  have hl : Real.log p ≤ 2 * (p : ℝ) ^ (1 / 2 : ℝ) := by
    have := Real.log_le_rpow_div hp0.le (by norm_num : (0 : ℝ) < 1 / 2)
    linarith
  have hq : (p : ℝ) ^ (-2 : ℝ) * (p : ℝ) ^ (1 / 2 : ℝ) = (p : ℝ) ^ (-(3 / 2) : ℝ) := by
    rw [← Real.rpow_add hp0]; norm_num
  have h1 : ‖(m.map fun a => x p a s ^ 2 / (1 - x p a s)).sum‖ ≤ m.card * (2 * (p : ℝ) ^ (-2 : ℝ)) := by
    refine norm_multiset_map_sum_le_card_mul₂ _ _ _ fun a ha => ?_
    have h2 := x_half hp (hm a ha) hs
    have h3 := sub_norm h2
    have h4 : ‖x p a s‖ ≤ (p : ℝ) ^ (-1 : ℝ) :=
      (x_norm hp (hm a ha) s).trans (Real.rpow_le_rpow_of_exponent_le hp1 (by linarith))
    have h5 : ‖x p a s‖ ^ 2 ≤ (p : ℝ) ^ (-2 : ℝ) := by
      calc ‖x p a s‖ ^ 2 ≤ ((p : ℝ) ^ (-1 : ℝ)) ^ 2 := by gcongr
        _ = (p : ℝ) ^ (-2 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le]; norm_num
    rw [norm_div, norm_pow, div_le_iff₀ (by linarith)]
    nlinarith [Real.rpow_nonneg hp0.le (-2 : ℝ)]
  rw [hh, norm_mul, Complex.norm_real, Real.norm_of_nonneg hl0]
  calc _ ≤ (m.card * (2 * (p : ℝ) ^ (-2 : ℝ))) * (2 * (p : ℝ) ^ (1 / 2 : ℝ)) := by gcongr
    _ = _ := by rw [← hq]; ring

end ArtinSatoTate.LogarithmicDerivative₂
end
end
section
open Filter Topology Set Complex
noncomputable section
namespace ArtinSatoTate.LogarithmicDerivative₂

def H (c : ℕ → Multiset ℂ) (s : ℂ) : ℂ := ∑' p : Nat.Primes, hh p (c p) s

def hu (n : ℕ) (p : Nat.Primes) : ℝ := n * (4 * ((p : ℕ) : ℝ) ^ (-(3 / 2) : ℝ))

lemma summable_higherTermsBound (n : ℕ) : Summable (hu n) :=
  ((Nat.Primes.summable_rpow.mpr (by norm_num)).mul_left 4).mul_left _

lemma norm_higherTerms_le_higherTermsBound {c : ℕ → Multiset ℂ} {n : ℕ} (hc : ∀ p, (c p).card ≤ n ∧ ∀ a ∈ c p, ‖a‖ ≤ 1)
    (p : Nat.Primes) {s : ℂ} (hs : 1 ≤ s.re) : ‖hh p (c p) s‖ ≤ hu n p := by
  refine (norm_higherTerms_le p.2 (hc p).2 hs).trans ?_
  rw [hu]
  have := (hc p).1
  gcongr

lemma H_cont {c : ℕ → Multiset ℂ} {n : ℕ} (hc : ∀ p, (c p).card ≤ n ∧ ∀ a ∈ c p, ‖a‖ ≤ 1) :
    ContinuousOn (H c) {s | 1 ≤ s.re} :=
  continuousOn_tsum (fun p : Nat.Primes => hh_cont p.2 (hc p).2) (summable_higherTermsBound n)
    fun p _ hs => norm_higherTerms_le_higherTermsBound hc p hs

lemma lseries_eq (c : ℕ → Multiset ℂ) (s : ℂ) :
    LSeries (fun p => if p.Prime then (c p).sum * Real.log p else 0) s =
      ∑' p : Nat.Primes, (c p).sum * (Real.log (p : ℕ) : ℂ) * ((p : ℕ) : ℂ) ^ (-s) := by
  rw [LSeries, ← (Subtype.val_injective (p := Nat.Prime)).tsum_eq]
  · refine tsum_congr fun p => ?_
    have hp : (p : ℕ).Prime := p.2
    rw [LSeries.term_of_ne_zero hp.ne_zero, if_pos hp, Complex.cpow_neg, div_eq_mul_inv]
  · intro k hk
    by_cases h : k.Prime
    · exact ⟨⟨k, h⟩, rfl⟩
    · exact absurd (by simp [LSeries.term_def, h]) hk

theorem key {c : ℕ → Multiset ℂ} {n : ℕ} (hc : ∀ p, (c p).card ≤ n ∧ ∀ a ∈ c p, ‖a‖ ≤ 1) {L : ℂ → ℂ}
    (hprod : ∀ s : ℂ, 1 < s.re →
      HasProd (fun p : Nat.Primes => ((c p).map fun a => 1 - a * ((p : ℕ) : ℂ) ^ (-s)).prod⁻¹) (L s))
    {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun p => if p.Prime then (c p).sum * Real.log p else 0) s = -deriv L s / L s - H c s := by
  set σ : ℝ := (1 + s.re) / 2 with hσ
  have hσ1 : 1 < σ := by rw [hσ]; linarith
  set Ω : Set ℂ := {w | σ < w.re} with hΩ
  have hΩo : IsOpen Ω := isOpen_lt continuous_const Complex.continuous_re
  have hsΩ : s ∈ Ω := by
    show σ < s.re
    rw [hσ]; linarith
  have hre : ∀ w ∈ Ω, 1 ≤ w.re := fun w hw => by
    have : σ < w.re := hw
    linarith
  let u : Nat.Primes → ℝ := fun p => n * (3 / 2 * ((p : ℕ) : ℝ) ^ (-σ))
  have hu' : Summable u := ((Nat.Primes.summable_rpow.mpr (by linarith)).mul_left _).mul_left _
  have hb : ∀ (p : Nat.Primes) (w : ℂ), w ∈ Ω → ‖lg p (c p) w‖ ≤ u p := fun p w hw => by
    refine (norm_logEulerFactor_le p.2 (hc p).2 (hre w hw)).trans ?_
    have h1 := (hc p).1
    have hp1 : (1 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.2.one_le
    have hw' : σ < w.re := hw
    have h2 : ((p : ℕ) : ℝ) ^ (-w.re) ≤ ((p : ℕ) : ℝ) ^ (-σ) :=
      Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
    show _ ≤ (n : ℝ) * _
    gcongr
  have hd : ∀ p : Nat.Primes, DifferentiableOn ℂ (lg p (c p)) Ω := fun p w hw =>
    (hasDerivAt_logEulerFactor p.2 (hc p).2 (hre w hw)).differentiableAt.differentiableWithinAt
  let U : ℂ → ℂ := fun w => ∑' p : Nat.Primes, lg p (c p) w
  have hUd : DifferentiableOn ℂ U Ω := differentiableOn_tsum_of_summable_norm hu' hd hΩo hb
  have hS := hasSum_deriv_of_summable_norm hu' hd hΩo hb hsΩ
  have hLU : ∀ w ∈ Ω, L w = cexp (U w) := fun w hw => by
    have h1 : Summable fun p : Nat.Primes => lg p (c p) w :=
      Summable.of_norm_bounded hu' fun p => hb p w hw
    refine (hprod w (by linarith [hre w hw, (show σ < w.re from hw)])).unique ?_
    have h2 := h1.hasSum.cexp
    convert h2 using 2 with p
    exact (exp_logEulerFactor p.2 (hc p).2 (hre w hw)).symm
  have hUs : HasDerivAt U (deriv U s) s :=
    ((hUd s hsΩ).differentiableAt (hΩo.mem_nhds hsΩ)).hasDerivAt
  have hL : deriv L s = cexp (U s) * deriv U s := by
    have e : L =ᶠ[𝓝 s] fun w => cexp (U w) := by
      filter_upwards [hΩo.mem_nhds hsΩ] with w hw using hLU w hw
    rw [e.deriv_eq]
    exact hUs.cexp.deriv
  have hLs : -deriv L s / L s = -deriv U s := by
    rw [hL, hLU s hsΩ]
    field_simp [Complex.exp_ne_zero]
  have hS2 : HasSum (fun p : Nat.Primes => dl p (c p) s) (-deriv U s) := by
    have h := hS.neg
    have e : (fun p : Nat.Primes => -deriv (lg p (c p)) s) =
        fun p : Nat.Primes => dl p (c p) s := by
      funext p
      rw [(hasDerivAt_logEulerFactor p.2 (hc p).2 (hre s hsΩ)).deriv, neg_neg]
    rw [e] at h
    exact h
  have hH : HasSum (fun p : Nat.Primes => hh p (c p) s) (H c s) :=
    (Summable.of_norm_bounded (summable_higherTermsBound n) fun p => norm_higherTerms_le_higherTermsBound hc p (hre s hsΩ)).hasSum
  have hD := hS2.sub hH
  rw [lseries_eq, hLs, ← hD.tsum_eq]
  exact tsum_congr fun p => (logDeriv_sub_higherTerms p.2 (hc p).2 (hre s hsΩ)).symm

end ArtinSatoTate.LogarithmicDerivative₂
end
end
section
open Filter Topology Set Complex ArithmeticFunction
noncomputable section
namespace ArtinSatoTate

theorem logDer : LogDer := by
  rintro c n hc ⟨f, hf, hne, hprod⟩
  refine ⟨fun s => -deriv f s / f s - LogarithmicDerivative₂.H c s, ?_, fun s hs => (LogarithmicDerivative₂.key hc hprod hs).symm⟩
  have hdc : Continuous (deriv f) := (hf.contDiff (n := 1)).continuous_deriv le_rfl
  exact (hdc.neg.continuousOn.div hf.continuous.continuousOn fun s hs => hne s hs).sub (LogarithmicDerivative₂.H_cont hc)

theorem logDerZ : LogDerZ := by
  let c : ℕ → Multiset ℂ := fun _ => {1}
  have hc : ∀ p, (c p).card ≤ 1 ∧ ∀ a ∈ c p, ‖a‖ ≤ 1 := by simp [c]
  have hprod : ∀ s : ℂ, 1 < s.re → HasProd
      (fun p : Nat.Primes => ((c p).map fun a => 1 - a * ((p : ℕ) : ℂ) ^ (-s)).prod⁻¹) (riemannZeta s) :=
    fun s hs => by simpa [c] using riemannZeta_eulerProduct_hasProd hs
  refine ⟨fun s => vonMangoldt.LFunctionResidueClassAux (q := 1) 1 s - LogarithmicDerivative₂.H c s,
    (vonMangoldt.continuousOn_LFunctionResidueClassAux (q := 1) 1).sub (LogarithmicDerivative₂.H_cont hc), fun s hs => ?_⟩
  have h1 := LogarithmicDerivative₂.key hc hprod hs
  have e1 : (fun p : ℕ => if p.Prime then (c p).sum * (Real.log p : ℂ) else 0) =
      fun p : ℕ => if p.Prime then (Real.log p : ℂ) else 0 := by simp [c]
  rw [e1] at h1
  have h2 : vonMangoldt.LFunctionResidueClassAux (q := 1) 1 s = _ :=
    vonMangoldt.eqOn_LFunctionResidueClassAux (q := 1) isUnit_one hs
  have e2 : (fun n : ℕ => (vonMangoldt.residueClass (1 : ZMod 1) n : ℂ)) = fun n : ℕ => (vonMangoldt n : ℂ) := by
    funext k
    simp [vonMangoldt.residueClass, Subsingleton.elim (k : ZMod 1) 1]
  have h3 := LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs
  simp only [e2, h3, Nat.totient_one, Nat.cast_one, inv_one] at h2
  show _ - _ = _
  rw [h1, h2]
  ring

end ArtinSatoTate

end
end
section
open Filter Topology MeasureTheory Set Complex
noncomputable section
namespace ArtinSatoTate
namespace WienerIkeharaTauberian

def S (b : ℕ → ℝ) (x : ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, b n

def phi (b : ℕ → ℝ) (A : ℝ) (u : ℝ) : ℂ := ((S b (Real.exp u) * Real.exp (-u) - A : ℝ) : ℂ)

variable {b : ℕ → ℝ} {A C : ℝ}

theorem S_mono (hb : ∀ n, 0 ≤ b n) : Monotone (S b) := fun _ _ h =>
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.floor_le_floor h))
    (fun i _ _ => hb i)

theorem S_nonneg (hb : ∀ n, 0 ≤ b n) (x : ℝ) : 0 ≤ S b x := Finset.sum_nonneg fun i _ => hb i

theorem C_nonneg (hb : ∀ n, 0 ≤ b n) (hC : ∀ X : ℕ, ∑ n ∈ Finset.Icc 1 X, b n ≤ C * X) : 0 ≤ C := by
  have := hC 1
  simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, mul_one] at this
  exact (hb 1).trans this

theorem S_le (hb : ∀ n, 0 ≤ b n) (hC : ∀ X : ℕ, ∑ n ∈ Finset.Icc 1 X, b n ≤ C * X) {x : ℝ}
    (hx : 0 ≤ x) : S b x ≤ C * x :=
  (hC ⌊x⌋₊).trans (mul_le_mul_of_nonneg_left (Nat.floor_le hx) (C_nonneg hb hC))

theorem S_exp_bound (hb : ∀ n, 0 ≤ b n) (hC : ∀ X : ℕ, ∑ n ∈ Finset.Icc 1 X, b n ≤ C * X) (u : ℝ) :
    |S b (Real.exp u) * Real.exp (-u)| ≤ C := by
  have h0 : 0 ≤ S b (Real.exp u) * Real.exp (-u) :=
    mul_nonneg (S_nonneg hb _) (Real.exp_pos _).le
  rw [abs_of_nonneg h0]
  have h1 := S_le hb hC (Real.exp_pos u).le
  calc S b (Real.exp u) * Real.exp (-u) ≤ C * Real.exp u * Real.exp (-u) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = C := by rw [mul_assoc, ← Real.exp_add]; simp

theorem phi_bound (hb : ∀ n, 0 ≤ b n) (hC : ∀ X : ℕ, ∑ n ∈ Finset.Icc 1 X, b n ≤ C * X) (u : ℝ) :
    ‖phi b A u‖ ≤ C + |A| := by
  rw [phi, Complex.norm_real, Real.norm_eq_abs]
  exact (abs_sub _ _).trans (add_le_add_left (S_exp_bound hb hC u) _)

theorem meas_main (hb : ∀ n, 0 ≤ b n) :
    Measurable fun u : ℝ => S b (Real.exp u) * Real.exp (-u) :=
  ((S_mono hb).measurable.comp Real.measurable_exp).mul
    (Real.measurable_exp.comp measurable_neg)

theorem phi_meas (hb : ∀ n, 0 ≤ b n) : Measurable (phi b A) :=
  Complex.measurable_ofReal.comp ((meas_main hb).sub_const A)

theorem exp_image : Real.exp '' Ioi (0 : ℝ) = Ioi 1 := by
  ext t
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact Real.one_lt_exp_iff.2 hu
  · intro ht
    have ht' : (1 : ℝ) < t := ht
    exact ⟨Real.log t, Real.log_pos ht', Real.exp_log (by linarith)⟩

theorem cpow_exp (u : ℝ) (w : ℂ) : ((Real.exp u : ℝ) : ℂ) ^ w = cexp (u * w) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos u).ne'),
    ← Complex.ofReal_log (Real.exp_pos u).le, Real.log_exp]

theorem subst (z : ℂ) :
    ∫ t in Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (b k : ℂ)) * (t : ℂ) ^ (-((1 + z) + 1)) =
      ∫ u in Ioi (0 : ℝ), ((S b (Real.exp u) * Real.exp (-u) : ℝ) : ℂ) * cexp (-z * u) := by
  have h := integral_image_eq_integral_abs_deriv_smul (s := Ioi (0 : ℝ)) (f := Real.exp)
    (f' := Real.exp) measurableSet_Ioi (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt)
    Real.exp_injective.injOn
    (fun t : ℝ => (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (b k : ℂ)) * (t : ℂ) ^ (-((1 + z) + 1)))
  rw [exp_image] at h
  rw [h]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  have hs : (∑ k ∈ Finset.Icc 1 ⌊Real.exp u⌋₊, (b k : ℂ)) = ((S b (Real.exp u) : ℝ) : ℂ) := by
    simp [S]
  have he : cexp (u : ℂ) * cexp (u * (-((1 + z) + 1))) = cexp (-(u : ℂ)) * cexp (-z * u) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  simp only [hs, cpow_exp, abs_of_pos (Real.exp_pos u), Complex.real_smul]
  push_cast
  linear_combination ((S b (Real.exp u) : ℝ) : ℂ) * he

theorem lseries_eq (hb : ∀ n, 0 ≤ b n) (hC : ∀ X : ℕ, ∑ n ∈ Finset.Icc 1 X, b n ≤ C * X) {z : ℂ}
    (hz : 0 < z.re) : LSeries (fun n => (b n : ℂ)) (1 + z) = (1 + z) *
      ∫ u in Ioi (0 : ℝ), ((S b (Real.exp u) * Real.exp (-u) : ℝ) : ℂ) * cexp (-z * u) := by
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, b k) =O[atTop] fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
    refine Asymptotics.IsBigO.of_bound C (Eventually.of_forall fun n => ?_)
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => hb i), Real.rpow_one,
      Real.norm_of_nonneg (Nat.cast_nonneg n)]
    exact hC n
  rw [LSeries_eq_mul_integral_of_nonneg b zero_le_one (by simpa using hz) hO hb, subst]

theorem lap_eq (hb : ∀ n, 0 ≤ b n) (hC : ∀ X : ℕ, ∑ n ∈ Finset.Icc 1 X, b n ≤ C * X) {G : ℂ → ℂ}
    (hG : ∀ s : ℂ, 1 < s.re → G s = LSeries (fun n => (b n : ℂ)) s - A / (s - 1)) {z : ℂ}
    (hz : 0 < z.re) :
    (G (1 + z) - A) / (1 + z) = ∫ u in Ioi (0 : ℝ), phi b A u * cexp (-z * u) := by
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have hz1 : 1 + z ≠ 0 := fun h => by
    have := congrArg Complex.re h
    simp at this
    linarith
  have hre : (-z).re < 0 := by simpa using hz
  have hi : IntegrableOn (fun u : ℝ => cexp (-z * u)) (Ioi 0) :=
    integrableOn_exp_mul_complex_Ioi hre 0
  have hi1 : IntegrableOn
      (fun u : ℝ => ((S b (Real.exp u) * Real.exp (-u) : ℝ) : ℂ) * cexp (-z * u)) (Ioi 0) := by
    refine Integrable.bdd_mul (c := C) hi
      (Complex.measurable_ofReal.comp (meas_main hb)).aestronglyMeasurable
      (Eventually.of_forall fun u => ?_)
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact S_exp_bound hb hC u
  have hi2 : IntegrableOn (fun u : ℝ => (A : ℂ) * cexp (-z * u)) (Ioi 0) := hi.const_mul _
  have hsplit : ∫ u in Ioi (0 : ℝ), phi b A u * cexp (-z * u) =
      (∫ u in Ioi (0 : ℝ), ((S b (Real.exp u) * Real.exp (-u) : ℝ) : ℂ) * cexp (-z * u)) - A / z := by
    have h2 : ∫ u in Ioi (0 : ℝ), (A : ℂ) * cexp (-z * u) = A / z := by
      rw [integral_const_mul, integral_exp_mul_complex_Ioi hre 0]
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
      field_simp
    rw [← h2, ← integral_sub hi1 hi2]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    simp only [phi]
    push_cast
    ring
  rw [hsplit, hG (1 + z) (by simpa using hz), lseries_eq hb hC hz]
  have : (1 + z - 1) = z := by ring
  rw [this]
  field_simp
  ring

theorem cont {G' : ℂ → ℂ} (hG : ContinuousOn G' {s : ℂ | 1 ≤ s.re}) (A : ℝ) :
    ContinuousOn (fun z : ℂ => (G' (1 + z) - A) / (1 + z)) {z | 0 ≤ z.re} := by
  have hm : MapsTo (fun z : ℂ => 1 + z) {z | 0 ≤ z.re} {s : ℂ | 1 ≤ s.re} := fun z hz => by
    simpa using hz
  have h1 : ContinuousOn (fun z : ℂ => 1 + z) {z | 0 ≤ z.re} := by fun_prop
  refine ((hG.comp h1 hm).sub continuousOn_const).div h1 fun z hz h => ?_
  have := congrArg Complex.re h
  have hz' : 0 ≤ z.re := hz
  simp at this
  linarith

end WienerIkeharaTauberian

theorem wI (h1 : Lap) (h2 : TauberianTheorem) : WienerIkeharaChebyshev := by
  intro b A C G hb hC hGc hG
  have hT := h2 (WienerIkeharaTauberian.S b) A C (WienerIkeharaTauberian.S_mono hb) (WienerIkeharaTauberian.S_nonneg hb)
    (fun x hx => WienerIkeharaTauberian.S_le hb hC (by linarith))
    (fun ψ hψ => h1 (WienerIkeharaTauberian.phi b A) (fun z => (G (1 + z) - A) / (1 + z)) (C + |A|)
      (WienerIkeharaTauberian.phi_meas hb) (WienerIkeharaTauberian.phi_bound hb hC) (WienerIkeharaTauberian.cont hGc A)
      (fun z hz => WienerIkeharaTauberian.lap_eq hb hC hG hz) ψ hψ)
  have := hT.comp tendsto_natCast_atTop_atTop
  refine this.congr fun X => ?_
  simp [WienerIkeharaTauberian.S, Nat.floor_natCast]

end ArtinSatoTate
end
end
section
open Filter Topology Finset
noncomputable section
namespace ArtinSatoTate
namespace Pn

lemma log_split {x p δ : ℝ} (hδ : 0 ≤ δ) (hp : 1 ≤ p) (hpx : p ≤ x) :
    Real.log x - Real.log p ≤ δ * Real.log x + (if p ≤ x ^ (1 - δ) then Real.log x else 0) := by
  have hx : 0 < x := by linarith
  have hlx : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hlp : 0 ≤ Real.log p := Real.log_nonneg hp
  split_ifs with h
  · nlinarith [mul_nonneg hδ hlx]
  · push Not at h
    have := Real.log_lt_log (Real.rpow_pos_of_pos hx _) h
    rw [Real.log_rpow hx] at this
    nlinarith

lemma card_le (X : ℕ) (Z : ℝ) (hZ : 0 ≤ Z) :
    (((Nat.primesLE X).filter (fun p : ℕ => (p : ℝ) ≤ Z)).card : ℝ) ≤ Z := by
  have hsub : (Nat.primesLE X).filter (fun p : ℕ => (p : ℝ) ≤ Z) ⊆ Finset.Icc 1 ⌊Z⌋₊ := by
    intro p hp
    rw [Finset.mem_filter] at hp
    rw [Finset.mem_Icc]
    exact ⟨(Nat.one_lt_of_mem_primesLE hp.1).le, Nat.le_floor hp.2⟩
  have h := Finset.card_le_card hsub
  rw [Nat.card_Icc] at h
  have h2 : ((((Nat.primesLE X).filter (fun p : ℕ => (p : ℝ) ≤ Z)).card : ℕ) : ℝ) ≤ (⌊Z⌋₊ : ℝ) := by
    exact_mod_cast (by omega)
  exact h2.trans (Nat.floor_le hZ)

lemma key (u : ℕ → ℂ) (K δ : ℝ) (hu : ∀ p, ‖u p‖ ≤ K) (hδ : 0 ≤ δ) (X : ℕ) (hX : 1 ≤ X) :
    ‖∑ p ∈ Nat.primesLE X, u p‖ * Real.log X ≤ ‖∑ p ∈ Nat.primesLE X, u p * Real.log p‖ +
      K * (δ * Real.log X * Nat.primeCounting X + Real.log X * (X : ℝ) ^ (1 - δ)) := by
  have hK : 0 ≤ K := (norm_nonneg _).trans (hu 0)
  have hX0 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hlx : 0 ≤ Real.log X := Real.log_nonneg hX0
  have e : (∑ p ∈ Nat.primesLE X, u p) * (Real.log X : ℂ) = ∑ p ∈ Nat.primesLE X, u p * Real.log p +
      ∑ p ∈ Nat.primesLE X, u p * ((Real.log X - Real.log p : ℝ) : ℂ) := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    push_cast; ring
  have b : ‖∑ p ∈ Nat.primesLE X, u p * ((Real.log X - Real.log p : ℝ) : ℂ)‖ ≤
      K * (δ * Real.log X * Nat.primeCounting X + Real.log X * (X : ℝ) ^ (1 - δ)) := by
    refine (norm_sum_le _ _).trans ?_
    have h1 : ∀ p ∈ Nat.primesLE X, ‖u p * ((Real.log X - Real.log p : ℝ) : ℂ)‖ ≤
        K * (δ * Real.log X + (if (p : ℝ) ≤ (X : ℝ) ^ (1 - δ) then Real.log X else 0)) := by
      intro p hp
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.one_lt_of_mem_primesLE hp).le
      have hpX : (p : ℝ) ≤ X := by exact_mod_cast Nat.le_of_mem_primesLE hp
      have h0 : 0 ≤ Real.log X - Real.log p :=
        sub_nonneg.2 (Real.log_le_log (by linarith) hpX)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0]
      exact mul_le_mul (hu p) (log_split hδ hp1 hpX) h0 hK
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hK
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Nat.primesLE_card_eq_primeCounting,
      ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have := card_le X ((X : ℝ) ^ (1 - δ)) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right this hlx]
  calc ‖∑ p ∈ Nat.primesLE X, u p‖ * Real.log X
      = ‖(∑ p ∈ Nat.primesLE X, u p) * (Real.log X : ℂ)‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlx]
    _ ≤ _ := by rw [e]; exact (norm_add_le _ _).trans (by linarith)

lemma lower : ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop, c * X ≤ Nat.primeCounting X * Real.log X := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨Real.log 2 / 2, by positivity, ?_⟩
  have h := Real.isLittleO_log_id_atTop.def (c := Real.log 2 / 4) (by positivity)
  have ht : Tendsto (fun X : ℕ => (X : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually h, eventually_ge_atTop 1] with X hX h1
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast h1
  have a := Chebyshev.psi_ge X
  have b := Chebyshev.psi_le_primeCounting_mul_log X
  have hlog : Real.log ((X : ℝ) + 1) ≤ Real.log 2 / 4 * ((X : ℝ) + 1) := by
    have h0 : 0 ≤ Real.log ((X : ℝ) + 1) := Real.log_nonneg (by linarith)
    simpa [Real.norm_of_nonneg h0, abs_of_pos (show (0 : ℝ) < X + 1 by linarith)] using hX
  nlinarith

theorem unlog : LogPrimePartialSummation := by
  intro u K hu hS
  obtain ⟨c, hc, hlow⟩ := lower
  have hK : 0 ≤ K := (norm_nonneg _).trans (hu 0)
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ : ℝ := ε / (2 * (K + 1)) with hδd
  have hδ : 0 < δ := by positivity
  have hKδ : K * δ ≤ ε / 2 := by
    rw [hδd, show K * (ε / (2 * (K + 1))) = ε / 2 * (K / (K + 1)) by field_simp]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
  have t1 : Tendsto (fun X : ℕ => ‖∑ p ∈ Nat.primesLE X, u p * Real.log p‖ / X) atTop (𝓝 0) := by
    have := hS.norm
    simpa using this
  have t2 : Tendsto (fun X : ℕ => Real.log X / (X : ℝ) ^ δ) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop hδ).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have t3 := t1.add (t2.const_mul K)
  simp only [mul_zero, add_zero] at t3
  filter_upwards [t3.eventually (gt_mem_nhds (show 0 < c * (ε / 2) by positivity)), hlow,
    eventually_ge_atTop 2] with X h3 hl hX2
  have hX : (2 : ℝ) ≤ X := by exact_mod_cast hX2
  have hX0 : (0 : ℝ) < X := by linarith
  have hlx : 0 < Real.log X := Real.log_pos (by linarith)
  have hpi : (0 : ℝ) < Nat.primeCounting X := by
    by_contra h
    have : (Nat.primeCounting X : ℝ) = 0 := le_antisymm (not_lt.1 h) (by positivity)
    rw [this] at hl
    nlinarith [mul_pos hc hX0]
  have k := key u K δ hu hδ.le X (by omega)
  have hxd : (X : ℝ) ^ (1 - δ) = X / (X : ℝ) ^ δ := by
    rw [Real.rpow_sub hX0, Real.rpow_one]
  set A := ‖∑ p ∈ Nat.primesLE X, u p * Real.log p‖
  set B := Real.log X / (X : ℝ) ^ δ with hB
  have h4 : A + K * (Real.log X * (X : ℝ) ^ (1 - δ)) < c * (ε / 2) * X := by
    have e : A + K * (Real.log X * (X : ℝ) ^ (1 - δ)) = (A / X + K * B) * X := by
      rw [hxd, hB]; field_simp
    rw [e]
    exact mul_lt_mul_of_pos_right h3 hX0
  have h5 : ‖∑ p ∈ Nat.primesLE X, u p‖ * Real.log X < ε * (Nat.primeCounting X * Real.log X) := by
    have h6 : K * δ * (Nat.primeCounting X * Real.log X) ≤ ε / 2 * (Nat.primeCounting X * Real.log X) :=
      mul_le_mul_of_nonneg_right hKδ (by positivity)
    have h7 : c * (ε / 2) * X ≤ ε / 2 * (Nat.primeCounting X * Real.log X) := by
      have := mul_le_mul_of_nonneg_left hl (show 0 ≤ ε / 2 by positivity)
      nlinarith
    nlinarith
  have h8 : ‖∑ p ∈ Nat.primesLE X, u p‖ < ε * Nat.primeCounting X := by
    have : ‖∑ p ∈ Nat.primesLE X, u p‖ * Real.log X < (ε * Nat.primeCounting X) * Real.log X := by
      linarith [h5, mul_assoc ε (Nat.primeCounting X : ℝ) (Real.log X)]
    exact lt_of_mul_lt_mul_right this hlx.le
  rw [dist_zero_right, norm_div, Complex.norm_natCast, div_lt_iff₀ hpi]
  exact h8

end Pn
end ArtinSatoTate
end
end
section
open Filter Topology Finset
open scoped ComplexConjugate
noncomputable section
namespace ArtinSatoTate
namespace Pn

lemma sum_icc (g : ℕ → ℝ) (X : ℕ) :
    ∑ m ∈ Finset.Icc 1 X, (if m.Prime then g m else 0) = ∑ p ∈ Nat.primesLE X, g p := by
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨_, h⟩, hp⟩; exact ⟨h, hp⟩
  · rintro ⟨h, hp⟩; exact ⟨⟨hp.one_lt.le, h⟩, hp⟩

lemma lSeriesSummable_of_norm_le_log (f : ℕ → ℂ) (K : ℝ) (hf : ∀ m, ‖f m‖ ≤ K * Real.log m) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable f s := by
  obtain ⟨x, h1, h2⟩ := exists_between hs
  refine LSeriesSummable_of_isBigO_rpow h2 ?_
  have a : f =O[atTop] fun m : ℕ => Real.log m := by
    refine Asymptotics.IsBigO.of_bound K ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have : 0 ≤ Real.log m := Real.log_natCast_nonneg m
    rw [Real.norm_of_nonneg this]
    exact hf m
  have b : (fun m : ℕ => Real.log m) =O[atTop] fun m : ℕ => (m : ℝ) ^ (x - 1) :=
    ((isLittleO_log_rpow_atTop (by linarith : 0 < x - 1)).comp_tendsto
      tendsto_natCast_atTop_atTop).isBigO
  exact a.trans b

lemma lseries_conj (a : ℕ → ℂ) (s : ℂ) :
    LSeries (fun m => conj (a m)) s = conj (LSeries a (conj s)) := by
  rw [LSeries, LSeries, Complex.conj_tsum]
  refine tsum_congr fun m => ?_
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · rw [LSeries.term_of_ne_zero hm, LSeries.term_of_ne_zero hm, map_div₀]
    congr 1
    rw [Complex.cpow_conj _ _ (by rw [Complex.natCast_arg]; exact Real.pi_pos.ne), Complex.conj_conj,
      Complex.conj_natCast]

lemma sum_norm_le (m : Multiset ℂ) (h : ∀ a ∈ m, ‖a‖ ≤ 1) : ‖m.sum‖ ≤ m.card := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    rw [Multiset.sum_cons, Multiset.card_cons]
    push_cast
    have h1 := h a (Multiset.mem_cons_self a m)
    have h2 := ih fun b hb => h b (Multiset.mem_cons_of_mem hb)
    exact (norm_add_le _ _).trans (by linarith)

lemma real_limit (h1 : WienerIkeharaChebyshev) (v : ℕ → ℝ) (n : ℝ) (hv : ∀ p, |v p| ≤ n) (H G0 : ℂ → ℂ)
    (hH : ContinuousOn H {s | 1 ≤ s.re})
    (hL : ∀ s : ℂ, 1 < s.re → H s = LSeries (fun m => if m.Prime then (v m : ℂ) * Real.log m else 0) s)
    (hG : ContinuousOn G0 {s | 1 ≤ s.re})
    (hZ : ∀ s : ℂ, 1 < s.re → G0 s = LSeries (fun p => if p.Prime then (Real.log p : ℂ) else 0) s - 1 / (s - 1)) :
    Tendsto (fun X : ℕ => (∑ p ∈ Nat.primesLE X, v p * Real.log p) / X) atTop (𝓝 0) := by
  have hn : 0 ≤ n := (abs_nonneg _).trans (hv 0)
  have hth : ∀ X : ℕ, ∑ p ∈ Nat.primesLE X, Real.log p ≤ Real.log 4 * X := fun X => by
    rw [← Chebyshev.theta_eq_sum_primesLE_log]
    exact Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg X)
  have hlog : ∀ m : ℕ, 0 ≤ Real.log m := Real.log_natCast_nonneg
  have t0 : Tendsto (fun X : ℕ => (∑ p ∈ Nat.primesLE X, Real.log p) / X) atTop (𝓝 1) := by
    have := h1 (fun m => if m.Prime then Real.log m else 0) 1 (Real.log 4) G0
      (fun m => by split_ifs; exacts [hlog m, le_rfl])
      (fun X => by rw [sum_icc]; exact hth X) hG
      (fun s hs => by
        rw [hZ s hs]
        congr 1
        · refine LSeries_congr (fun {m} _ => ?_) s
          split_ifs <;> simp)
    simpa only [sum_icc] using this
  have t1 : Tendsto (fun X : ℕ => (∑ p ∈ Nat.primesLE X, (n + v p) * Real.log p) / X) atTop (𝓝 n) := by
    have := h1 (fun m => if m.Prime then (n + v m) * Real.log m else 0) n (2 * n * Real.log 4)
      (fun s => H s + n * G0 s)
      (fun m => by
        split_ifs
        · exact mul_nonneg (by linarith [neg_abs_le (v m), hv m]) (hlog m)
        · exact le_rfl)
      (fun X => by
        rw [sum_icc]
        have : ∑ p ∈ Nat.primesLE X, (n + v p) * Real.log p ≤ ∑ p ∈ Nat.primesLE X, 2 * n * Real.log p :=
          Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right
            (by linarith [le_abs_self (v p), hv p]) (hlog p)
        rw [← Finset.mul_sum] at this
        nlinarith [hth X, mul_le_mul_of_nonneg_left (hth X) (by positivity : 0 ≤ 2 * n)])
      (hH.add (continuousOn_const.mul hG))
      (fun s hs => by
        have s1 : LSeriesSummable (fun m => if m.Prime then (v m : ℂ) * Real.log m else 0) s := by
          refine lSeriesSummable_of_norm_le_log _ n (fun m => ?_) hs
          split_ifs
          · rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (hlog m)]
            exact mul_le_mul_of_nonneg_right (hv m) (hlog m)
          · simpa using mul_nonneg hn (hlog m)
        have s2 : LSeriesSummable (fun p => if p.Prime then (Real.log p : ℂ) else 0) s := by
          refine lSeriesSummable_of_norm_le_log _ 1 (fun m => ?_) hs
          split_ifs
          · rw [Complex.norm_real, Real.norm_of_nonneg (hlog m), one_mul]
          · simpa using hlog m
        have e : (fun m : ℕ => (((if m.Prime then (n + v m) * Real.log m else 0 : ℝ)) : ℂ)) =
            (fun m : ℕ => if m.Prime then (v m : ℂ) * Real.log m else 0) +
              (n : ℂ) • (fun p : ℕ => if p.Prime then (Real.log p : ℂ) else 0) := by
          funext m
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          split_ifs
          · push_cast; ring
          · simp
        rw [e, LSeries_add s1 (s2.smul _), LSeries_smul, hL s hs, hZ s hs]
        ring)
    simpa only [sum_icc] using this
  have t2 := t1.sub (t0.const_mul n)
  rw [mul_one, sub_self] at t2
  refine t2.congr fun X => ?_
  rw [← mul_div_assoc, ← sub_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun p _ => by ring

lemma tendsto_weighted_prime_log_sum_div_zero (h1 : WienerIkeharaChebyshev) (u : ℕ → ℂ) (n : ℝ) (hb : ∀ p, ‖u p‖ ≤ n) (G G0 : ℂ → ℂ)
    (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hGs : ∀ s : ℂ, 1 < s.re → G s = LSeries (fun p => if p.Prime then u p * Real.log p else 0) s)
    (hG0 : ContinuousOn G0 {s | 1 ≤ s.re})
    (hZ : ∀ s : ℂ, 1 < s.re → G0 s = LSeries (fun p => if p.Prime then (Real.log p : ℂ) else 0) s - 1 / (s - 1)) :
    Tendsto (fun X : ℕ => (∑ p ∈ Nat.primesLE X, u p * Real.log p) / X) atTop (𝓝 0) := by
  have hlog : ∀ m : ℕ, 0 ≤ Real.log m := Real.log_natCast_nonneg
  have hn : 0 ≤ n := (norm_nonneg _).trans (hb 0)
  set a : ℕ → ℂ := fun p => if p.Prime then u p * Real.log p else 0 with ha
  have hbd : ∀ m, ‖a m‖ ≤ n * Real.log m := fun m => by
    simp only [ha]
    split_ifs
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hlog m)]
      exact mul_le_mul_of_nonneg_right (hb m) (hlog m)
    · simpa using mul_nonneg hn (hlog m)
  have sa : ∀ s : ℂ, 1 < s.re → LSeriesSummable a s := fun s hs => lSeriesSummable_of_norm_le_log a n hbd hs
  have sc : ∀ s : ℂ, 1 < s.re → LSeriesSummable (fun m => conj (a m)) s := fun s hs =>
    lSeriesSummable_of_norm_le_log _ n (fun m => by rw [Complex.norm_conj]; exact hbd m) hs
  have hcc : Continuous (fun s : ℂ => conj s) := Complex.continuous_conj
  have hGc : ContinuousOn (fun s => conj (G (conj s))) {s | 1 ≤ s.re} :=
    hcc.comp_continuousOn (hG.comp hcc.continuousOn (fun s hs => by simpa using hs))
  have hGcs : ∀ s : ℂ, 1 < s.re → conj (G (conj s)) = LSeries (fun m => conj (a m)) s := fun s hs => by
    rw [lseries_conj, hGs (conj s) (by simpa using hs)]
  have tre := real_limit h1 (fun p => (u p).re) n (fun p => (Complex.abs_re_le_norm _).trans (hb p))
    (fun s => (1 / 2 : ℂ) * (G s + conj (G (conj s)))) G0
    (continuousOn_const.mul (hG.add hGc))
    (fun s hs => by
      have e : (fun m : ℕ => if m.Prime then (((u m).re : ℝ) : ℂ) * Real.log m else 0) =
          (1 / 2 : ℂ) • (a + fun m => conj (a m)) := by
        funext m
        simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, ha]
        split_ifs
        · rw [Complex.re_eq_add_conj, map_mul, Complex.conj_ofReal]; ring
        · simp
      rw [e, LSeries_smul, LSeries_add (sa s hs) (sc s hs), ← hGs s hs, ← hGcs s hs])
    hG0 hZ
  have tim := real_limit h1 (fun p => (u p).im) n (fun p => (Complex.abs_im_le_norm _).trans (hb p))
    (fun s => (1 / (2 * Complex.I)) * (G s - conj (G (conj s)))) G0
    (continuousOn_const.mul (hG.sub hGc))
    (fun s hs => by
      have e : (fun m : ℕ => if m.Prime then (((u m).im : ℝ) : ℂ) * Real.log m else 0) =
          (1 / (2 * Complex.I)) • (a - fun m => conj (a m)) := by
        funext m
        simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ha]
        split_ifs
        · rw [Complex.im_eq_sub_conj, map_mul, Complex.conj_ofReal]; ring
        · simp
      rw [e, LSeries_smul, LSeries_sub (sa s hs) (sc s hs), ← hGs s hs, ← hGcs s hs])
    hG0 hZ
  have t := ((Complex.continuous_ofReal.tendsto 0).comp tre).add
    (((Complex.continuous_ofReal.tendsto 0).comp tim).mul_const Complex.I)
  simp only [Complex.ofReal_zero, zero_mul, add_zero] at t
  refine t.congr fun X => ?_
  simp only [Function.comp, Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_natCast]
  rw [div_mul_eq_mul_div, ← add_div, Finset.sum_mul, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  linear_combination (Real.log p : ℂ) * Complex.re_add_im (u p)

theorem pnt (h1 : WienerIkeharaChebyshev) (h2 : LogDer) (h3 : LogDerZ) : PrimeNumberTheoremForL := by
  intro c n hc hN
  obtain ⟨G, hG, hGs⟩ := h2 c n hc hN
  obtain ⟨G0, hG0, hZ⟩ := h3
  exact tendsto_weighted_prime_log_sum_div_zero h1 (fun p => (c p).sum) n
    (fun p => (sum_norm_le _ (hc p).2).trans (by exact_mod_cast (hc p).1)) G G0 hG hGs hG0 hZ

end Pn
end ArtinSatoTate
end
end
section
noncomputable section
namespace ArtinSatoTate

theorem pNT (h1 : WienerIkeharaChebyshev) (h2 : LogDer) (h3 : LogDerZ) : PrimeNumberTheoremForL := Pn.pnt h1 h2 h3

theorem unlog : LogPrimePartialSummation := Pn.unlog

end ArtinSatoTate
end
end
section
open Filter Topology MeasureTheory Set
noncomputable section
namespace ArtinSatoTate
namespace WeylEquidistribution

lemma sqrt_part (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi) :
    √(4 - (2 * Real.cos θ) ^ 2) = 2 * Real.sin θ := by
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi h0 h1
  have : 4 - (2 * Real.cos θ) ^ 2 = (2 * Real.sin θ) ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq θ]
  rw [this, Real.sqrt_sq (by positivity)]

lemma cos_int (n : ℕ) (hn : n ≠ 0) : ∫ θ in (0 : ℝ)..Real.pi, Real.cos ((n : ℝ) * θ) = 0 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [intervalIntegral.integral_comp_mul_left (fun t => Real.cos t) hn']
  simp [Real.sin_nat_mul_pi]

lemma prod_sin (k : ℕ) (θ : ℝ) : 2 * (Real.sin (((k : ℝ) + 1) * θ) * Real.sin θ) =
    Real.cos ((k : ℝ) * θ) - Real.cos (((k + 2 : ℕ) : ℝ) * θ) := by
  have h1 : (k : ℝ) * θ = ((k : ℝ) + 1) * θ - θ := by ring
  have h2 : ((k + 2 : ℕ) : ℝ) * θ = ((k : ℝ) + 1) * θ + θ := by push_cast; ring
  rw [h1, h2, Real.cos_sub, Real.cos_add]
  ring

lemma subst_eq (k : ℕ) (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi) :
    ((Polynomial.Chebyshev.S ℝ k).eval (2 * Real.cos θ) *
      (1 / (2 * Real.pi) * √(4 - (2 * Real.cos θ) ^ 2))) * (2 * Real.sin θ) =
    1 / Real.pi * (Real.cos ((k : ℝ) * θ) - Real.cos (((k + 2 : ℕ) : ℝ) * θ)) := by
  have hS := Polynomial.Chebyshev.S_two_mul_real_cos θ (k : ℤ)
  have hp := Real.pi_ne_zero
  rw [← prod_sin, sqrt_part θ h0 h1]
  push_cast at hS
  rw [← hS]
  field_simp

theorem orth : Orth := by
  intro k
  set G : ℝ → ℝ := fun t => (Polynomial.Chebyshev.S ℝ k).eval t * (1 / (2 * Real.pi) * √(4 - t ^ 2))
    with hG
  have hGc : Continuous G := by
    rw [hG]; fun_prop
  have key := intervalIntegral.integral_comp_mul_deriv (a := Real.pi) (b := 0)
    (f := fun θ => 2 * Real.cos θ) (f' := fun θ => -(2 * Real.sin θ)) (g := G)
    (fun x _ => (Real.hasDerivAt_cos x).const_mul 2 |>.congr_deriv (by ring))
    (by fun_prop) hGc
  simp only [Real.cos_pi, Real.cos_zero, mul_neg, mul_one] at key
  have e1 : (2 : ℝ) * -1 = -2 := by norm_num
  have hI : ∫ θ in (0 : ℝ)..Real.pi, G (2 * Real.cos θ) * (2 * Real.sin θ) =
      ∫ θ in (0 : ℝ)..Real.pi,
        1 / Real.pi * (Real.cos ((k : ℝ) * θ) - Real.cos (((k + 2 : ℕ) : ℝ) * θ)) := by
    apply intervalIntegral.integral_congr
    intro θ hθ
    rw [uIcc_of_le Real.pi_pos.le] at hθ
    exact subst_eq k θ hθ.1 hθ.2
  have hL : ∫ θ in (Real.pi : ℝ)..0, (G ∘ fun θ => 2 * Real.cos θ) θ * -(2 * Real.sin θ) =
      ∫ θ in (0 : ℝ)..Real.pi, G (2 * Real.cos θ) * (2 * Real.sin θ) := by
    rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
    simp
  have hm : ∫ u in (-2 : ℝ)..2, G u = ∫ θ in (0 : ℝ)..Real.pi,
      1 / Real.pi * (Real.cos ((k : ℝ) * θ) - Real.cos (((k + 2 : ℕ) : ℝ) * θ)) := by
    rw [← hI, ← hL]
    simpa using key.symm
  show ∫ u in (-2 : ℝ)..2, G u = _
  rw [hm, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
    cos_int (k + 2) (by omega)]
  split_ifs with h
  · subst h
    simp [Real.pi_ne_zero]
  · rw [cos_int k h]; simp

end WeylEquidistribution
end ArtinSatoTate
end
end
section
open Filter Topology MeasureTheory Set Polynomial
noncomputable section
namespace ArtinSatoTate
namespace WeylEquidistribution

def w (t : ℝ) : ℝ := 1 / (2 * Real.pi) * √(4 - t ^ 2)

lemma w_cont : Continuous w := by unfold w; fun_prop

lemma w_nonneg (t : ℝ) : 0 ≤ w t := by unfold w; positivity

def A (x : ℕ → ℝ) (f : ℝ → ℝ) (X : ℕ) : ℝ :=
  (∑ p ∈ Nat.primesLE X, f (x p)) / Nat.primeCounting X

def mu (f : ℝ → ℝ) : ℝ := ∫ t in (-2 : ℝ)..2, f t * w t

def Good (x : ℕ → ℝ) (f : ℝ → ℝ) : Prop := Tendsto (A x f) atTop (𝓝 (mu f))

lemma mu_S (k : ℕ) : mu (fun t => (Chebyshev.S ℝ k).eval t) = if k = 0 then 1 else 0 := orth k

lemma mu_one : mu (fun _ => 1) = 1 := by
  simpa using mu_S 0

lemma mu_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    mu (fun t => f t + g t) = mu f + mu g := by
  unfold mu
  simp only [add_mul]
  exact intervalIntegral.integral_add ((hf.mul w_cont).intervalIntegrable _ _)
    ((hg.mul w_cont).intervalIntegrable _ _)

lemma mu_smul (c : ℝ) (f : ℝ → ℝ) : mu (fun t => c * f t) = c * mu f := by
  unfold mu
  simp only [mul_assoc, intervalIntegral.integral_const_mul]

lemma mu_const (c : ℝ) : mu (fun _ => c) = c := by
  simpa [mu_one] using mu_smul c (fun _ => 1)

lemma mu_mono {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ t ∈ Icc (-2 : ℝ) 2, f t ≤ g t) : mu f ≤ mu g := by
  apply intervalIntegral.integral_mono_on (by norm_num) ((hf.mul w_cont).intervalIntegrable _ _)
    ((hg.mul w_cont).intervalIntegrable _ _)
  intro t ht
  exact mul_le_mul_of_nonneg_right (h t ht) (w_nonneg t)

lemma A_add (x : ℕ → ℝ) (f g : ℝ → ℝ) (X : ℕ) :
    A x (fun t => f t + g t) X = A x f X + A x g X := by
  unfold A
  rw [Finset.sum_add_distrib, add_div]

lemma A_smul (x : ℕ → ℝ) (c : ℝ) (f : ℝ → ℝ) (X : ℕ) :
    A x (fun t => c * f t) X = c * A x f X := by
  unfold A
  rw [← Finset.mul_sum, mul_div_assoc]

lemma A_mono {x : ℕ → ℝ} (hx : ∀ p, x p ∈ Icc (-2 : ℝ) 2) {f g : ℝ → ℝ}
    (h : ∀ t ∈ Icc (-2 : ℝ) 2, f t ≤ g t) (X : ℕ) : A x f X ≤ A x g X := by
  unfold A
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun p _ => h _ (hx p)) (by positivity)

lemma good_add {x : ℕ → ℝ} {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h1 : Good x f) (h2 : Good x g) : Good x (fun t => f t + g t) := by
  unfold Good
  rw [mu_add hf hg, show A x (fun t => f t + g t) = fun X => A x f X + A x g X from
    funext (A_add x f g)]
  exact Tendsto.add h1 h2

lemma good_smul {x : ℕ → ℝ} (c : ℝ) {f : ℝ → ℝ} (h : Good x f) : Good x (fun t => c * f t) := by
  unfold Good
  rw [mu_smul, show A x (fun t => c * f t) = fun X => c * A x f X from funext (A_smul x c f)]
  exact Tendsto.const_mul c h

lemma good_S {x : ℕ → ℝ} (hk : ∀ k : ℕ, 1 ≤ k → Tendsto (fun X : ℕ =>
    (∑ p ∈ Nat.primesLE X, (Chebyshev.S ℝ k).eval (x p)) / Nat.primeCounting X) atTop (𝓝 0))
    (k : ℕ) : Good x (fun t => (Chebyshev.S ℝ k).eval t) := by
  unfold Good
  rw [mu_S]
  split_ifs with h
  · subst h
    have : ∀ᶠ X in atTop, (1 : ℝ) = A x (fun t => (Chebyshev.S ℝ (0 : ℕ)).eval t) X := by
      filter_upwards [Nat.tendsto_primeCounting.eventually_gt_atTop 0] with X hX
      have hX' : (Nat.primeCounting X : ℝ) ≠ 0 := by exact_mod_cast hX.ne'
      simp [A, Nat.primesLE_card_eq_primeCounting, hX']
    exact tendsto_const_nhds.congr' this
  · exact hk k (Nat.one_le_iff_ne_zero.2 h)

def W : Submodule ℝ ℝ[X] := Submodule.span ℝ (range fun k : ℕ => Chebyshev.S ℝ (k : ℤ))

lemma S_mem (k : ℕ) : Chebyshev.S ℝ (k : ℤ) ∈ W := Submodule.subset_span ⟨k, rfl⟩

lemma X_mul_S (k : ℕ) : X * Chebyshev.S ℝ (k : ℤ) ∈ W := by
  cases k with
  | zero => simpa using S_mem 1
  | succ k =>
    have h := Chebyshev.S_add_two ℝ (k : ℤ)
    have : X * Chebyshev.S ℝ ((k + 1 : ℕ) : ℤ) =
        Chebyshev.S ℝ ((k + 2 : ℕ) : ℤ) + Chebyshev.S ℝ (k : ℤ) := by
      push_cast
      rw [h]; ring
    rw [this]
    exact W.add_mem (S_mem _) (S_mem _)

lemma X_mul_mem {p : ℝ[X]} (hp : p ∈ W) : X * p ∈ W := by
  induction hp using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨k, rfl⟩ := hq
    exact X_mul_S k
  | zero => simp
  | add a b _ _ ha hb => rw [mul_add]; exact W.add_mem ha hb
  | smul c a _ ha => rw [mul_smul_comm]; exact W.smul_mem c ha

lemma X_pow_mem (n : ℕ) : (X : ℝ[X]) ^ n ∈ W := by
  induction n with
  | zero => simpa using S_mem 0
  | succ n ih => rw [pow_succ']; exact X_mul_mem ih

lemma all_mem (p : ℝ[X]) : p ∈ W := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => exact W.add_mem hp hq
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul]
    exact W.smul_mem a (X_pow_mem n)

lemma good_poly {x : ℕ → ℝ} (hk : ∀ k : ℕ, 1 ≤ k → Tendsto (fun X : ℕ =>
    (∑ p ∈ Nat.primesLE X, (Chebyshev.S ℝ k).eval (x p)) / Nat.primeCounting X) atTop (𝓝 0))
    (p : ℝ[X]) : Good x (fun t => p.eval t) := by
  have hp : p ∈ W := all_mem p
  induction hp using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨k, rfl⟩ := hq
    exact good_S hk k
  | zero =>
    have := good_smul (x := x) 0 (good_S hk 0)
    simpa using this
  | add a b _ _ ha hb =>
    have := good_add a.continuous b.continuous ha hb
    simpa using this
  | smul c a _ ha =>
    have := good_smul c ha
    simpa using this

end WeylEquidistribution
end ArtinSatoTate
end
end
section
open Filter Topology MeasureTheory Set Polynomial
noncomputable section
namespace ArtinSatoTate
namespace WeylEquidistribution

lemma sandwich {x : ℕ → ℝ} (hx : ∀ p, x p ∈ Icc (-2 : ℝ) 2) (I : ℝ → ℝ) (m : ℝ)
    (H : ∀ ε > 0, ∃ g h, Good x g ∧ Good x h ∧ (∀ t ∈ Icc (-2 : ℝ) 2, g t ≤ I t ∧ I t ≤ h t) ∧
      m - ε ≤ mu g ∧ mu h ≤ m + ε) : Tendsto (A x I) atTop (𝓝 m) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨g, h, hg, -, hb, h1, -⟩ := H ((m - a) / 2) (by linarith)
    filter_upwards [(tendsto_order.1 hg).1 a (by linarith)] with X hX
    exact hX.trans_le (A_mono hx (fun t ht => (hb t ht).1) X)
  · intro a ha
    obtain ⟨g, h, -, hh, hb, -, h2⟩ := H ((a - m) / 2) (by linarith)
    filter_upwards [(tendsto_order.1 hh).2 a (by linarith)] with X hX
    exact (A_mono hx (fun t ht => (hb t ht).2) X).trans_lt hX

lemma good_cont {x : ℕ → ℝ} (hx : ∀ p, x p ∈ Icc (-2 : ℝ) 2)
    (hk : ∀ k : ℕ, 1 ≤ k → Tendsto (fun X : ℕ =>
      (∑ p ∈ Nat.primesLE X, (Chebyshev.S ℝ k).eval (x p)) / Nat.primeCounting X) atTop (𝓝 0))
    {f : ℝ → ℝ} (hf : Continuous f) : Good x f := by
  refine sandwich hx f (mu f) fun ε hε => ?_
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn (-2) 2 f hf.continuousOn (ε / 2)
    (by linarith)
  refine ⟨fun t => (P - C (ε / 2)).eval t, fun t => (P + C (ε / 2)).eval t, good_poly hk _,
    good_poly hk _, fun t ht => ?_, ?_, ?_⟩
  · have := abs_lt.1 (hP t ht)
    simp only [eval_sub, eval_add, eval_C]
    constructor <;> linarith [this.1, this.2]
  · have h1 : mu (fun t => f t + (-ε)) ≤ mu (fun t => (P - C (ε / 2)).eval t) := by
      refine mu_mono (by fun_prop) (P - C (ε / 2)).continuous fun t ht => ?_
      have := abs_lt.1 (hP t ht)
      simp only [eval_sub, eval_C]
      linarith [this.1]
    rw [mu_add hf continuous_const, mu_const] at h1
    linarith
  · have h1 : mu (fun t => (P + C (ε / 2)).eval t) ≤ mu (fun t => f t + ε) := by
      refine mu_mono (P + C (ε / 2)).continuous (by fun_prop) fun t ht => ?_
      have := abs_lt.1 (hP t ht)
      simp only [eval_add, eval_C]
      linarith [this.2]
    rw [mu_add hf continuous_const, mu_const] at h1
    linarith

def cl (s : ℝ) : ℝ := max 0 (min 1 s)

lemma cl_cont : Continuous cl := by unfold cl; fun_prop

lemma cl_nonneg (s : ℝ) : 0 ≤ cl s := le_max_left _ _

lemma cl_le_one (s : ℝ) : cl s ≤ 1 := max_le zero_le_one (min_le_left _ _)

lemma cl_of_one_le {s : ℝ} (h : 1 ≤ s) : cl s = 1 := by simp [cl, h]

lemma cl_of_nonpos {s : ℝ} (h : s ≤ 0) : cl s = 0 := by
  unfold cl
  exact max_eq_left ((min_le_right _ _).trans h)

lemma cl_lim (c s : ℝ) (hs : s ≠ 0) :
    Tendsto (fun n : ℕ => cl (c + n * s)) atTop (𝓝 (if 0 < s then 1 else 0)) := by
  split_ifs with h
  · obtain ⟨N, hN⟩ := exists_nat_gt ((1 - c) / s)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    have : 1 - c < n * s := (div_lt_iff₀ h).1 (hN.trans_le hn')
    exact (cl_of_one_le (by linarith)).symm
  · have h' : 0 < -s := by
      have := lt_of_le_of_ne (not_lt.1 h) hs
      linarith
    obtain ⟨N, hN⟩ := exists_nat_gt (c / -s)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    have : c < n * -s := (div_lt_iff₀ h').1 (hN.trans_le hn')
    exact (cl_of_nonpos (by linarith)).symm

def e (α β t : ℝ) : ℝ := min (t - α) (β - t)

lemma e_cont (α β : ℝ) : Continuous (e α β) := by unfold e; fun_prop

lemma mu_lim {α β : ℝ} (h1 : -2 ≤ α) (h2 : α ≤ β) (h3 : β ≤ 2) (c : ℝ) :
    Tendsto (fun n : ℕ => mu (fun t => cl (c + n * e α β t))) atTop (𝓝 (∫ t in α..β, w t)) := by
  have hc : ∀ n : ℕ, Continuous fun t => cl (c + n * e α β t) * w t := fun n =>
    (cl_cont.comp (continuous_const.add (continuous_const.mul (e_cont α β)))).mul w_cont
  have hT := intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume)
    (a := (-2 : ℝ)) (b := 2) (l := atTop) (f := (Ioc α β).indicator w)
    (F := fun (n : ℕ) t => cl (c + n * e α β t) * w t) w
    (Eventually.of_forall fun n => (hc n).aestronglyMeasurable)
    (Eventually.of_forall fun n => Eventually.of_forall fun t _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (cl_nonneg _) (w_nonneg t))]
      exact mul_le_of_le_one_left (w_nonneg t) (cl_le_one _))
    (w_cont.intervalIntegrable _ _)
    (by
      filter_upwards [((Set.finite_singleton β).insert α).countable.ae_notMem volume] with t ht _
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at ht
      have hne : e α β t ≠ 0 := by
        unfold e
        rcases min_choice (t - α) (β - t) with h | h <;> rw [h]
        · exact sub_ne_zero.2 ht.1
        · exact sub_ne_zero.2 (Ne.symm ht.2)
      have := (cl_lim c _ hne).mul_const (w t)
      convert this using 2
      by_cases hm : t ∈ Ioc α β
      · have hp : 0 < e α β t := by
          refine lt_min (by linarith [hm.1]) (lt_of_le_of_ne (by linarith [hm.2]) ?_)
          exact fun h => ht.2 (by linarith)
        simp [hm, hp]
      · have hp : ¬ 0 < e α β t := by
          intro hp
          have a1 := (lt_min_iff.1 hp).1
          have a2 := (lt_min_iff.1 hp).2
          exact hm ⟨by linarith, by linarith⟩
        simp [hm, hp])
  have hE : ∫ t in (-2 : ℝ)..2, (Ioc α β).indicator w t = ∫ t in α..β, w t := by
    rw [intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_of_le h2,
      setIntegral_indicator measurableSet_Ioc, inter_eq_right.2]
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [hE] at hT
  exact hT

end WeylEquidistribution
end ArtinSatoTate
end
end
section
open Filter Topology MeasureTheory Set Polynomial
noncomputable section
namespace ArtinSatoTate

theorem orth : Orth := WeylEquidistribution.orth

theorem weyl : Weyl := by
  classical
  intro x hx hk α β h1 h2 h3
  set I : ℝ → ℝ := (Icc α β).indicator (fun _ => 1) with hI
  have hA : (fun X : ℕ => ({p : ℕ | p ≤ X ∧ p.Prime ∧ x p ∈ Icc α β}.ncard : ℝ) /
      Nat.primeCounting X) = WeylEquidistribution.A x I := by
    funext X
    have hs : {p : ℕ | p ≤ X ∧ p.Prime ∧ x p ∈ Icc α β} =
        ↑((Nat.primesLE X).filter fun p => x p ∈ Icc α β) := by
      ext p
      simp [Nat.mem_primesLE, and_assoc]
    rw [hs, Set.ncard_coe_finset]
    unfold WeylEquidistribution.A
    simp only [hI, Set.indicator_apply]
    rw [Finset.sum_boole]
  rw [hA]
  refine WeylEquidistribution.sandwich hx I _ fun ε hε => ?_
  obtain ⟨N, hN1, hN2⟩ := (((tendsto_order.1 (WeylEquidistribution.mu_lim h1 h2 h3 0)).1 _
    (sub_lt_self _ hε)).and ((tendsto_order.1 (WeylEquidistribution.mu_lim h1 h2 h3 1)).2 _
    (lt_add_of_pos_right _ hε))).exists
  have hc : ∀ c : ℝ, Continuous fun t => WeylEquidistribution.cl (c + N * WeylEquidistribution.e α β t) := fun c =>
    WeylEquidistribution.cl_cont.comp (continuous_const.add (continuous_const.mul (WeylEquidistribution.e_cont α β)))
  refine ⟨_, _, WeylEquidistribution.good_cont hx hk (hc 0), WeylEquidistribution.good_cont hx hk (hc 1), fun t _ => ?_, hN1.le, hN2.le⟩
  by_cases ht : t ∈ Icc α β
  · have he : 0 ≤ WeylEquidistribution.e α β t := le_min (by linarith [ht.1]) (by linarith [ht.2])
    have hn : 0 ≤ (N : ℝ) * WeylEquidistribution.e α β t := by positivity
    simp only [hI, Set.indicator_of_mem ht]
    exact ⟨WeylEquidistribution.cl_le_one _, (WeylEquidistribution.cl_of_one_le (by linarith)).ge⟩
  · have he : WeylEquidistribution.e α β t ≤ 0 := by
      by_contra hp
      have hp' := not_le.1 hp
      have a1 := (lt_min_iff.1 hp').1
      have a2 := (lt_min_iff.1 hp').2
      exact ht ⟨by linarith, by linarith⟩
    have hn : (N : ℝ) * WeylEquidistribution.e α β t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) he
    simp only [hI, Set.indicator_of_notMem ht]
    exact ⟨(WeylEquidistribution.cl_of_nonpos (by linarith)).le, WeylEquidistribution.cl_nonneg _⟩

end ArtinSatoTate
end
end
section
open Filter Topology Polynomial.Chebyshev
noncomputable section
namespace ArtinSatoTate
namespace ChebyshevRecursion

def h (a b : ℂ) (k : ℕ) : ℂ := ∑ j ∈ Finset.range (k + 1), a ^ (k - j) * b ^ j

theorem h_succ (a b : ℂ) (k : ℕ) : h a b (k + 1) = a * h a b k + b ^ (k + 1) := by
  unfold h
  rw [Finset.sum_range_succ, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    have : k + 1 - j = (k - j) + 1 := by
      have := Finset.mem_range.1 hj
      omega
    rw [this]
    ring
  · simp

theorem h_rec (a b : ℂ) (hab : a * b = 1) (k : ℕ) :
    h a b (k + 2) = (a + b) * h a b (k + 1) - h a b k := by
  have h1 := h_succ a b (k + 1)
  have h2 := h_succ a b k
  have h3 : b * h a b (k + 1) = h a b k + b ^ (k + 2) := by
    rw [h2]
    linear_combination (h a b k) * hab
  rw [show k + 2 = k + 1 + 1 from rfl] at h3 ⊢
  rw [h1]
  linear_combination -h3

theorem h_eq_S (a b : ℂ) (hab : a * b = 1) (k : ℕ) :
    h a b k = (S ℂ (k : ℤ)).eval (a + b) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [h]
  | one => simp [h, Finset.sum_range_succ]
  | more n ih1 ih2 =>
    have e := S_add_two ℂ (n : ℤ)
    rw [h_rec a b hab, ih1, ih2]
    push_cast
    rw [e]
    simp

theorem re_add_inv {a : ℂ} (ha : ‖a‖ = 1) : (((a + a⁻¹).re : ℝ) : ℂ) = a + a⁻¹ := by
  rw [Complex.inv_eq_conj ha, Complex.add_conj]
  simp

theorem re_mem {a : ℂ} (ha : ‖a‖ = 1) : (a + a⁻¹).re ∈ Set.Icc (-2 : ℝ) 2 := by
  have h1 : |a.re| ≤ 1 := ha ▸ Complex.abs_re_le_norm a
  have h2 := abs_le.1 h1
  rw [Complex.inv_eq_conj ha]
  simp only [Complex.add_re, Complex.conj_re, Set.mem_Icc]
  constructor <;> linarith [h2.1, h2.2]

theorem hs_sum {a : ℂ} (ha : ‖a‖ = 1) (k : ℕ) :
    (hs a k).sum = (((S ℝ (k : ℤ)).eval (a + a⁻¹).re : ℝ) : ℂ) := by
  have hne : a ≠ 0 := by
    intro e
    simp [e] at ha
  have e1 : (hs a k).sum = h a a⁻¹ k := rfl
  have er := re_add_inv ha
  generalize (a + a⁻¹).re = r at er ⊢
  rw [e1, h_eq_S a a⁻¹ (mul_inv_cancel₀ hne), ← er, ← map_S Complex.ofRealHom]
  exact Polynomial.eval_map_apply (f := Complex.ofRealHom) r

theorem hs_bd {a : ℂ} (ha : ‖a‖ = 1) (k : ℕ) :
    (hs a k).card ≤ k + 1 ∧ ∀ z ∈ hs a k, ‖z‖ ≤ 1 := by
  refine ⟨by simp [hs], ?_⟩
  intro z hz
  obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hz
  simp [ha]

theorem norm_sum_le' (s : Multiset ℂ) (hs : ∀ z ∈ s, ‖z‖ ≤ 1) : ‖s.sum‖ ≤ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.sum_cons, Multiset.card_cons]
    push_cast
    have h1 := hs a (Multiset.mem_cons_self a s)
    have h2 := ih fun z hz => hs z (Multiset.mem_cons_of_mem hz)
    linarith [norm_add_le a s.sum]

theorem tendsto_congr_fin (u v : ℕ → ℝ) (B : Finset ℕ) (L : ℝ)
    (hB : ∀ p : ℕ, p.Prime → p ∉ B → u p = v p)
    (hu : Tendsto (fun X : ℕ => (∑ p ∈ Nat.primesLE X, u p) / Nat.primeCounting X) atTop (𝓝 L)) :
    Tendsto (fun X : ℕ => (∑ p ∈ Nat.primesLE X, v p) / Nat.primeCounting X) atTop (𝓝 L) := by
  have hb : ∀ X : ℕ, ‖∑ p ∈ Nat.primesLE X, (v p - u p)‖ ≤ ∑ p ∈ B, ‖v p - u p‖ := by
    intro X
    have e : ∑ p ∈ Nat.primesLE X ∩ B, (v p - u p) = ∑ p ∈ Nat.primesLE X, (v p - u p) := by
      apply Finset.sum_subset Finset.inter_subset_left
      intro p hp hn
      have hpB : p ∉ B := fun hpB => hn (Finset.mem_inter.2 ⟨hp, hpB⟩)
      rw [hB p (Nat.prime_of_mem_primesLE hp) hpB, sub_self]
    rw [← e]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
      fun _ _ _ => norm_nonneg _)
  have hπ : Tendsto (fun X : ℕ => (Nat.primeCounting X : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp Nat.tendsto_primeCounting
  have h0 : Tendsto (fun X : ℕ => (∑ p ∈ Nat.primesLE X, (v p - u p)) / Nat.primeCounting X)
      atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun X : ℕ => (∑ p ∈ B, ‖v p - u p‖) / Nat.primeCounting X)
    · intro X
      rw [norm_div, Real.norm_natCast]
      exact div_le_div_of_nonneg_right (hb X) (Nat.cast_nonneg _)
    · exact tendsto_const_nhds.div_atTop hπ
  have := hu.add h0
  rw [add_zero] at this
  refine this.congr fun X => ?_
  rw [Finset.sum_sub_distrib]
  ring

open Classical in
theorem ncard_eq (P : ℕ → Prop) (X : ℕ) : ({p : ℕ | p ≤ X ∧ p.Prime ∧ P p}.ncard : ℝ) =
    ∑ p ∈ Nat.primesLE X, if P p then (1 : ℝ) else 0 := by
  have : {p : ℕ | p ≤ X ∧ p.Prime ∧ P p} = ↑((Nat.primesLE X).filter P) := by
    ext p
    simp [Nat.mem_primesLE, and_assoc]
  rw [this, Set.ncard_coe_finset, Finset.sum_boole]

theorem weyl_sum (α : ℕ → ℂ) (hα : ∀ p, ‖α p‖ = 1) (h2 : PrimeNumberTheoremForL) (h3 : LogPrimePartialSummation) (k : ℕ) (B : Finset ℕ)
    (c : ℕ → Multiset ℂ) (hc0 : ∀ p ∈ B, c p = 0) (hc1 : ∀ p, p ∉ B → c p = hs (α p) k)
    (hL : EntireNonvanishingEulerProduct c) : Tendsto (fun X : ℕ => (∑ p ∈ Nat.primesLE X,
      (S ℝ (k : ℤ)).eval (α p + (α p)⁻¹).re) / Nat.primeCounting X) atTop (𝓝 0) := by
  have hbd : ∀ p, (c p).card ≤ k + 1 ∧ ∀ z ∈ c p, ‖z‖ ≤ 1 := by
    intro p
    by_cases hp : p ∈ B
    · simp [hc0 p hp]
    · rw [hc1 p hp]
      exact hs_bd (hα p) k
  have t1 := h2 c (k + 1) hbd hL
  have t2 := h3 (fun p => (c p).sum) ((k + 1 : ℕ) : ℝ) (fun p => (norm_sum_le' _ (hbd p).2).trans
    (by exact_mod_cast (hbd p).1)) t1
  have t3 := (Complex.continuous_re.tendsto _).comp t2
  refine tendsto_congr_fin (fun p => ((c p).sum).re) _ B 0 ?_ ?_
  · intro p _ hp
    simp only [hc1 p hp, hs_sum (hα p), Complex.ofReal_re]
  · simp only [Complex.zero_re] at t3
    refine t3.congr fun X => ?_
    simp [Complex.div_natCast_re, Complex.re_sum]

end ChebyshevRecursion

theorem satoTate_of (h1 : SymmetricPowerLFunctions₂) (h2 : PrimeNumberTheoremForL) (h3 : LogPrimePartialSummation) (h4 : Weyl) : SatoTate := by
  classical
  intro N lam f a hN hm hl hh hd A Bb hA hAB hB
  obtain ⟨α, hα, hfin, hk⟩ := h1 N lam f a hN hm hl hh hd
  have hW := h4 (fun p => (α p + (α p)⁻¹).re) (fun p => ChebyshevRecursion.re_mem (hα p)) (fun k hk1 => by
    obtain ⟨B, hB'⟩ := hk k hk1
    exact ChebyshevRecursion.weyl_sum α hα h2 h3 k B _ (fun p hp => if_pos hp) (fun p hp => if_neg hp) hB')
    A Bb hA hAB hB
  simp only [ChebyshevRecursion.ncard_eq] at hW ⊢
  refine ChebyshevRecursion.tendsto_congr_fin _ _ hfin.toFinset _ ?_ hW
  intro p hp hE
  have e : a p = α p + (α p)⁻¹ := by
    by_contra hne
    exact hE (hfin.mem_toFinset.2 ⟨hp, hne⟩)
  have e2 : a p = (((α p + (α p)⁻¹).re : ℝ) : ℂ) := by rw [ChebyshevRecursion.re_add_inv (hα p), e]
  have iff : (α p + (α p)⁻¹).re ∈ Set.Icc A Bb ↔ ∃ x ∈ Set.Icc A Bb, a p = (x : ℝ) := by
    constructor
    · exact fun h => ⟨_, h, e2⟩
    · rintro ⟨y, hy, ey⟩
      rw [e2] at ey
      rwa [Complex.ofReal_injective ey]
  simp only [iff]

theorem satoTate_first_form_of_satoTate (h : SatoTate) : ArtinStatement.SatoTate :=
  fun N lam f a hN hm hl hh hd => h N lam f a hN hm hl hh hd

theorem satoTate_second_form_of_satoTate (h : SatoTate) : ArtinStatementVariant.SatoTate :=
  fun N lam f a hN hm hl hh hd => h N lam f a hN hm hl hh hd

end ArtinSatoTate

end
end
section
open scoped Classical
noncomputable section
namespace ArtinSatoTate

theorem fusion_rules_hold : Fus := by
  intro C ten wt o π τ hτ hrec hne hW ho hten
  by_cases hB : ∃ B, B ≠ o ∧ ten B = {π} ∧ (wt B).card = 1
  · exact Or.inr hB
  left
  let inv : ℕ → C × C → Prop := fun k p => wt p.1 = FusionRules.w τ k ∧ wt p.2 = FusionRules.w τ (k + 1) ∧
    (ten p.2).count p.1 = 1 ∧ (k = 0 → p = (o, π))
  have hπ : wt π = FusionRules.w τ 1 := by
    have h := hW o
    rw [hten, Multiset.singleton_bind, ho] at h
    rw [h, FusionRules.w_succ', FusionRules.w_zero]
    simp
  have hc0 : (ten π).count o = 1 := by
    rw [← hrec o π, hten]
    simp
  have h0 : inv 0 (o, π) := ⟨ho, hπ, hc0, fun _ => rfl⟩
  have stp : ∀ (k : ℕ) (p : {p : C × C // inv k p}), ∃ q : {q : C × C // inv (k + 1) q},
      q.1.1 = p.1.2 ∧ ten p.1.2 = {q.1.2, p.1.1} := by
    rintro k ⟨⟨a, b⟩, ha, hb, hc, hz⟩
    rcases FusionRules.step hτ hrec hne hW ha hb hc with ⟨c, hc1, hc2⟩ | ⟨hk, B, h1, h2, h3⟩
    · have hca : c ≠ a := by
        rintro rfl
        have h := congrArg Multiset.card (ha.symm.trans hc1)
        rw [FusionRules.w_card, FusionRules.w_card] at h
        omega
      refine ⟨⟨(b, c), hb, hc1, ?_, fun h => absurd h (Nat.succ_ne_zero k)⟩, rfl, hc2⟩
      show (ten c).count b = 1
      rw [← hrec b c, hc2, Multiset.insert_eq_cons, Multiset.count_cons_self,
        Multiset.count_singleton, if_neg hca]
    · exfalso
      have e := hz hk
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact hB ⟨B, h1, h2, h3⟩
  choose nxt n1 n2 using stp
  let s : ∀ k, {p : C × C // inv k p} := fun k => Nat.rec ⟨(o, π), h0⟩ nxt k
  have s1 : ∀ k, (s (k + 1)).1.1 = (s k).1.2 := fun k => n1 k (s k)
  have s2 : ∀ k, ten (s k).1.2 = {(s (k + 1)).1.2, (s k).1.1} := fun k => n2 k (s k)
  refine ⟨fun k => (s k).1.1, rfl, s1 0, ?_, ?_⟩
  · intro k
    show ten (s (k + 1)).1.1 = {(s (k + 2)).1.1, (s (k + 1 - 1)).1.1}
    rw [s1 (k + 1), s1 k, s2 k]
    rfl
  · intro k
    show (wt (s k).1.1).card = k + 1
    rw [(s k).2.1, FusionRules.w_card]

end ArtinSatoTate

end
end
section
open Filter Topology MeasureTheory Set Complex
open scoped FourierTransform SchwartzMap
noncomputable section

theorem ArtinSatoTate.lap : ArtinSatoTate.Lap := by
  intro φ G C hφ hC hGc hG ψ hψ
  have key : ∀ y : ℝ, ∫ u in Ioi (0 : ℝ), φ u * 𝓕 (ψ : ℝ → ℂ) (u - y) =
      ∫ t : ℝ, (ψ t * G (2 * Real.pi * t * I)) * ArtinSatoTate.LaplaceFourierPhase.ph t (-y) := fun y => by
    refine tendsto_nhds_unique (ArtinSatoTate.LaplaceFourierPhase.limL φ C hφ hC ψ y) ?_
    refine (ArtinSatoTate.LaplaceFourierPhase.tendsto_integral_schwartz_vertical_line G hGc ψ hψ y).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (ArtinSatoTate.LaplaceFourierPhase.fubini_integral_laplace_mul_fourier_eq φ G C hφ hC hG ψ hε y).symm
  exact (ArtinSatoTate.LaplaceFourierPhase.rl fun t => ψ t * G (2 * Real.pi * t * I)).congr fun y => (key y).symm

end
end
section
open Filter Topology
noncomputable section
namespace ArtinSatoTate

theorem tauberianTheorem_holds : TauberianTheorem := by
  intro S A C hS hS0 hSC T
  refine ((TauberianKernels.tendsto_mul_exp_neg_of_fourier_kernel S A C hS hS0 hSC T).comp Real.tendsto_log_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  simp [Function.comp, Real.exp_log hx, Real.exp_neg, div_eq_mul_inv]

end ArtinSatoTate

end
end
