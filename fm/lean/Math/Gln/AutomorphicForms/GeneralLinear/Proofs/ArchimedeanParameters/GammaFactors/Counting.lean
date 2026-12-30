import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.GammaZeroCount

open Filter Complex
open scoped Topology Classical ComplexConjugate

namespace GeneralLinearForms.Proofs₂.GammaFactorCounting
open GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ConverseTheoremPreliminaries

theorem dd2 : dd ℂ = 2 := Complex.finrank_real_complex

theorem gz (s : ℂ) : (Gammaℂ s)⁻¹ = 0 ↔ ∃ m : ℕ, s = -m := by
  rw [inv_eq_zero, Complex.Gammaℂ_def, mul_eq_zero, Complex.Gamma_eq_zero_iff]
  constructor
  · rintro (h | h)
    · exfalso
      rcases mul_eq_zero.1 h with h | h
      · norm_num at h
      · have : (2 * (Real.pi : ℂ)) ≠ 0 := by
          simp [Real.pi_ne_zero]
        exact (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (x := 2 * (Real.pi : ℂ)) (y := -s)
          (by intro t; rw [t, Complex.cpow_zero] at h; exact one_ne_zero h)).2 this h
    · exact h
  · exact Or.inr

theorem iLC (x : CharacterEntry) : iL ℂ x = (Gammaℂ (x.2 + (x.1.natAbs : ℂ) / 2))⁻¹ := by
  unfold iL wt
  simp only [dd2, show (2 : ℕ) ≠ 1 by norm_num, if_false]

theorem ord_mprod {α : Type} (T : Multiset α) (f : α → ℂ → ℂ) (z : ℂ) (hf : ∀ t, Differentiable ℂ (f t)) :
    Differentiable ℂ (fun s => (T.map fun t => f t s).prod) ∧
    analyticOrderAt (fun s => (T.map fun t => f t s).prod) z = (T.map fun t => analyticOrderAt (f t) z).sum := by
  induction T using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.sum_zero]
    exact ⟨differentiable_const _, (analyticAt_const.analyticOrderAt_eq_zero).2 one_ne_zero⟩
  | cons a T ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    refine ⟨(hf a).mul ih.1, ?_⟩
    rw [← ih.2]
    exact analyticOrderAt_mul ((hf a).analyticAt z) (ih.1.analyticAt z)

theorem cnt_le {α : Type} [DecidableEq α] (T : Multiset α) (g : α → ℕ∞) (a : α) (h : 1 ≤ g a) : (T.count a : ℕ∞) ≤ (T.map g).sum := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons t T ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.count_cons]
    by_cases e : a = t
    · subst e
      simp only [if_true, Nat.cast_add, Nat.cast_one]
      rw [add_comm]; exact add_le_add h ih
    · simp only [e, if_false, add_zero]
      exact le_trans ih le_add_self

theorem tenE_eq_tR_swap (Q X : Multiset CharacterEntry) : ArchimedeanWhittaker.entrySums Q X = tR X Q := by
  unfold ArchimedeanWhittaker.entrySums tR
  have : (Q ×ˢ X) = Q.bind fun b => X.map (Prod.mk b) := rfl
  rw [this, Multiset.map_bind]
  simp only [Multiset.map_map, Function.comp]
  rw [Multiset.bind_map_comm]
  refine Multiset.bind_congr fun x _ => Multiset.map_congr rfl fun b _ => add_comm _ _

theorem main : ArchimedeanParameters.St_cnt := by
  intro P Q s₁ hP hQ hm h1 h2
  let pr : CharacterEntry → Prop := fun x => ∃ y ∈ Q, x + y = (0, -s₁)
  have hneg : ∀ x, pr x → x.2.re < 0 := by
    rintro x ⟨y, hy, e⟩
    have e2 : x.2 + y.2 = -s₁ := congrArg Prod.snd e
    have e3 := congrArg Complex.re e2
    simp only [Complex.add_re, Complex.neg_re] at e3
    have := abs_lt.1 (hQ y hy)
    linarith [this.1]
  refine ⟨(P.filter fun x => ¬ pr x).toList, (P.filter pr).toList, ?_, ?_, ?_⟩
  · rw [← Multiset.coe_add, Multiset.coe_toList, Multiset.coe_toList, add_comm, Multiset.filter_add_not]
  · rw [Multiset.length_toList]
    have a1 : P.filter pr ≤ P.filter fun x => x.2.re < 0 := Multiset.monotone_filter_right P hneg
    have a2 : (P.filter pr).map (fun x => (x.1, -conj x.2)) ≤ P.filter fun x => ¬ x.2.re < 0 := by
      rw [Multiset.le_filter]
      refine ⟨?_, ?_⟩
      · calc (P.filter pr).map (fun x => (x.1, -conj x.2)) ≤ P.map (fun x => (x.1, -conj x.2)) := Multiset.map_le_map (Multiset.filter_le _ _)
          _ = P := hm
      · intro a ha
        obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 ha
        have := hneg x (Multiset.mem_filter.1 hx).2
        simp only [Complex.neg_re, Complex.conj_re]; linarith
    have c1 := Multiset.card_le_card a1
    have c2 := Multiset.card_le_card a2
    rw [Multiset.card_map] at c2
    have c3 : (P.filter fun x => x.2.re < 0).card + (P.filter fun x => ¬ x.2.re < 0).card = P.card := by
      rw [← Multiset.card_add, Multiset.filter_add_not]
    omega
  · intro β hβ
    rw [Multiset.coe_toList, hβ]
    constructor
    · unfold GaussianGammaProductRight
      apply Multiset.prod_ne_zero
      intro h0
      obtain ⟨t, ht, e⟩ := Multiset.mem_map.1 h0
      rw [tenE_eq_tR_swap] at ht
      obtain ⟨x, hx, ht⟩ := Multiset.mem_bind.1 ht
      obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 ht
      rcases mul_eq_zero.1 e with e | e
      · exact Complex.exp_ne_zero _ e
      · unfold iR at e
        rcases mul_eq_zero.1 e with e | e
        · exact zpow_ne_zero _ Complex.I_ne_zero e
        · rw [iLC, gz] at e
          obtain ⟨m, e⟩ := e
          obtain ⟨y, hy, ey⟩ := (Multiset.mem_filter.1 hx).2
          have e2 : x.2 + y.2 = -s₁ := congrArg Prod.snd ey
          have e3 := congrArg Complex.re e2
          have e4 := congrArg Complex.re e
          simp only [Complex.add_re, Complex.neg_re, Complex.sub_re, Complex.one_re, Prod.snd_add, Complex.natCast_re] at e3 e4
          have r1 : (((-(x + b).1).natAbs : ℂ) / 2).re = ((-(x + b).1).natAbs : ℝ) / 2 := by
            rw [show (((-(x + b).1).natAbs : ℂ) / 2) = ((((-(x + b).1).natAbs : ℝ) / 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
          rw [r1] at e4
          have p1 : (0 : ℝ) ≤ ((-(x + b).1).natAbs : ℝ) / 2 := by positivity
          have p2 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
          have q1 := abs_lt.1 (hQ y hy)
          have q2 := abs_lt.1 (hQ b hb)
          linarith [q1.1, q2.2]
    · have hf : ∀ t : CharacterEntry, Differentiable ℂ fun s : ℂ => exp ((s + t.2) ^ 2) * iL ℂ (t.1, s + t.2) := by
        intro t
        refine Differentiable.mul (by fun_prop) ?_
        have : (fun s : ℂ => iL ℂ (t.1, s + t.2)) = fun s => (Gammaℂ (s + t.2 + (t.1.natAbs : ℂ) / 2))⁻¹ := by
          funext s; rw [iLC]
        rw [this]
        exact Complex.differentiable_Gammaℂ_inv.comp (by fun_prop)
      have o := (ord_mprod (ArchimedeanWhittaker.entrySums Q (P.filter pr)) (fun t s => exp ((s + t.2) ^ 2) * iL ℂ (t.1, s + t.2)) s₁ hf).2
      have o' : analyticOrderAt (GaussianGammaProductLeft ℂ (ArchimedeanWhittaker.entrySums Q (P.filter pr))) s₁ = _ := o
      rw [o']
      have c0 : (tR P Q).count (0, -s₁) = (ArchimedeanWhittaker.entrySums Q (P.filter pr)).count (0, -s₁) := by
        rw [tenE_eq_tR_swap]
        conv_lhs => rw [← Multiset.filter_add_not pr P]
        unfold tR
        rw [Multiset.add_bind, Multiset.count_add]
        have z : ((P.filter fun x => ¬ pr x).bind fun x => Q.map (x + ·)).count (0, -s₁) = 0 := by
          rw [Multiset.count_eq_zero]
          intro hmem
          obtain ⟨x, hx, ht⟩ := Multiset.mem_bind.1 hmem
          obtain ⟨b, hb, e⟩ := Multiset.mem_map.1 ht
          exact (Multiset.mem_filter.1 hx).2 ⟨b, hb, e⟩
        rw [z, add_zero]
      rw [c0]
      refine cnt_le _ _ _ ?_
      rw [ENat.one_le_iff_ne_zero, ((hf (0, -s₁)).analyticAt s₁).analyticOrderAt_ne_zero]
      show exp ((s₁ + -s₁) ^ 2) * iL ℂ (0, s₁ + -s₁) = 0
      rw [iLC, (gz _).2 ⟨0, by simp⟩, mul_zero]

end GeneralLinearForms.Proofs₂.GammaFactorCounting
