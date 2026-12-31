import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.RealGammaFactors

open Filter Complex
open scoped Topology Classical

namespace GeneralLinearForms.Proofs₂.GammaFactorRealDivisor
open GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanWhittaker

noncomputable def hh (w : ℂ) : ℂ := (Gammaℂ w)⁻¹
noncomputable def aa (w : ℂ) : ℕ := if ∃ m : ℕ, w = -m then 1 else 0

theorem gz (s : ℂ) : hh s = 0 ↔ ∃ m : ℕ, s = -m := by
  unfold hh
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

theorem hd : Differentiable ℂ hh := Complex.differentiable_Gammaℂ_inv

theorem pi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero

theorem hrec (w : ℂ) : hh w = hh (w + 1) * w / (2 * Real.pi) := by
  by_cases h : w = 0
  · subst h; rw [(gz 0).2 ⟨0, by simp⟩]; simp
  · unfold hh
    rw [Complex.Gammaℂ_add_one h]
    by_cases g : Gammaℂ w = 0
    · rw [g]; simp
    · have := pi0
      field_simp

theorem fac (m : ℕ) : ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ (∀ w, hh w = (w + m) * g w) ∧ g (-m) ≠ 0 := by
  induction m with
  | zero =>
    refine ⟨fun w => hh (w + 1) / (2 * Real.pi), ?_, ?_, ?_⟩
    · exact (hd.comp (by fun_prop)).div_const _
    · intro w; rw [hrec w]; push_cast; ring
    · simp only [Nat.cast_zero, neg_zero, zero_add]
      refine div_ne_zero ?_ (mul_ne_zero two_ne_zero pi0)
      intro h
      obtain ⟨m, hm⟩ := (gz 1).1 h
      have := congrArg Complex.re hm
      simp only [Complex.one_re, Complex.neg_re, Complex.natCast_re] at this
      have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
  | succ m ih =>
    obtain ⟨g, g1, g2, g3⟩ := ih
    refine ⟨fun w => g (w + 1) * w / (2 * Real.pi), ?_, ?_, ?_⟩
    · exact ((g1.comp (by fun_prop)).mul differentiable_id).div_const _
    · intro w; rw [hrec w, g2 (w + 1)]; push_cast; ring
    · have e : (-((m + 1 : ℕ) : ℂ) + 1) = -(m : ℂ) := by push_cast; ring
      show g (-((m + 1 : ℕ) : ℂ) + 1) * (-((m + 1 : ℕ) : ℂ)) / (2 * Real.pi) ≠ 0
      rw [e]
      refine div_ne_zero (mul_ne_zero g3 ?_) (mul_ne_zero two_ne_zero pi0)
      rw [neg_ne_zero]; exact_mod_cast Nat.succ_ne_zero m

theorem analyticOrderAt_invGamma_affine (ε q s₀ : ℂ) (hε : ε ≠ 0) : analyticOrderAt (fun s => hh (ε * s + q)) s₀ = (aa (ε * s₀ + q) : ℕ∞) := by
  have hdf : Differentiable ℂ fun s => hh (ε * s + q) := hd.comp (by fun_prop)
  unfold aa
  by_cases h : ∃ m : ℕ, ε * s₀ + q = -m
  · rw [if_pos h]
    obtain ⟨m, hm⟩ := h
    obtain ⟨g, g1, g2, g3⟩ := fac m
    rw [(hdf.analyticAt s₀).analyticOrderAt_eq_natCast]
    refine ⟨fun s => ε * g (ε * s + q), ((g1.comp (by fun_prop : Differentiable ℂ fun s => ε * s + q)).const_mul ε).analyticAt s₀, ?_, ?_⟩
    · show ε * g (ε * s₀ + q) ≠ 0
      rw [hm]; exact mul_ne_zero hε g3
    · refine Eventually.of_forall fun s => ?_
      show hh (ε * s + q) = (s - s₀) ^ 1 • (ε * g (ε * s + q))
      rw [g2, pow_one, smul_eq_mul]
      have : (m : ℂ) = -(ε * s₀ + q) := by rw [hm]; ring
      rw [this]; ring
  · rw [if_neg h, Nat.cast_zero, (hdf.analyticAt s₀).analyticOrderAt_eq_zero]
    exact fun e => h ((gz _).1 e)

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

noncomputable def hR (w : ℂ) : ℂ := (Gammaℝ w)⁻¹
noncomputable def al (w : ℂ) : ℕ := if ∃ m : ℕ, w = -(2 * m) then 1 else 0

theorem hRd : Differentiable ℂ hR := Complex.differentiable_Gammaℝ_inv
theorem hRz (w : ℂ) : hR w = 0 ↔ ∃ m : ℕ, w = -(2 * m) := by unfold hR; rw [inv_eq_zero, Complex.Gammaℝ_eq_zero_iff]
theorem gg (w : ℂ) : hR w * hR (w + 1) = hh w := by
  unfold hh hR; rw [← mul_inv, Complex.Gammaℝ_mul_Gammaℝ_add_one]

theorem ordR (ε q s₀ : ℂ) (hε : ε ≠ 0) : analyticOrderAt (fun s => hR (ε * s + q)) s₀ = (al (ε * s₀ + q) : ℕ∞) := by
  have d1 : Differentiable ℂ fun s => hR (ε * s + q) := hRd.comp (by fun_prop)
  have d2 : Differentiable ℂ fun s => hR (ε * s + q + 1) := hRd.comp (by fun_prop)
  unfold al
  by_cases h : ∃ m : ℕ, ε * s₀ + q = -(2 * m)
  · rw [if_pos h]
    obtain ⟨m, hm⟩ := h
    have o := analyticOrderAt_mul (d1.analyticAt s₀) (d2.analyticAt s₀)
    have e : ((fun s => hR (ε * s + q)) * fun s => hR (ε * s + q + 1)) = fun s => hh (ε * s + q) := by
      funext s; exact gg _
    rw [e, analyticOrderAt_invGamma_affine ε q s₀ hε] at o
    have o2 : analyticOrderAt (fun s => hR (ε * s + q + 1)) s₀ = 0 := by
      rw [(d2.analyticAt s₀).analyticOrderAt_eq_zero]
      intro t
      obtain ⟨k, hk⟩ := (hRz _).1 t
      rw [hm] at hk
      have := congrArg Complex.re hk
      simp only [Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.re_ofNat, Complex.natCast_re, Complex.im_ofNat, Complex.natCast_im, mul_zero, sub_zero, Complex.one_re] at this
      have h3 : (2 * (k : ℤ) + 1 : ℤ) = 2 * m := by exact_mod_cast (by linarith : (2 * (k : ℝ) + 1) = 2 * m)
      omega
    have a1 : aa (ε * s₀ + q) = 1 := by
      unfold aa; rw [if_pos ⟨2 * m, by rw [hm]; push_cast; ring⟩]
    rw [o2, add_zero, a1] at o
    exact o.symm
  · rw [if_neg h, Nat.cast_zero, (d1.analyticAt s₀).analyticOrderAt_eq_zero]
    exact fun e => h ((hRz _).1 e)

theorem dd1 : dd ℝ = 1 := Module.finrank_self ℝ
theorem iLR (x : CharacterEntry) : iL ℝ x = hR (x.2 + (wt ℝ x.1 : ℂ)) := by
  unfold iL hR; simp only [dd1, if_true]

theorem analyticOrderAt_exp_sq_mul_iL_real (x : CharacterEntry) (s₀ : ℂ) : Differentiable ℂ (fun s : ℂ => exp ((s + x.2) ^ 2) * iL ℝ (x.1, s + x.2)) ∧
    analyticOrderAt (fun s : ℂ => exp ((s + x.2) ^ 2) * iL ℝ (x.1, s + x.2)) s₀ = (al (s₀ + x.2 + (wt ℝ x.1 : ℂ)) : ℕ∞) := by
  have e : (fun s : ℂ => iL ℝ (x.1, s + x.2)) = fun s => hR (1 * s + (x.2 + (wt ℝ x.1 : ℂ))) := by
    funext s; rw [iLR]; congr 1; simp only; ring
  have d0 : Differentiable ℂ fun s : ℂ => exp ((s + x.2) ^ 2) := by fun_prop
  have d1 : Differentiable ℂ fun s : ℂ => iL ℝ (x.1, s + x.2) := by rw [e]; exact hRd.comp (by fun_prop)
  refine ⟨d0.mul d1, ?_⟩
  have o := analyticOrderAt_mul (d0.analyticAt s₀) (d1.analyticAt s₀)
  have o0 : analyticOrderAt (fun s : ℂ => exp ((s + x.2) ^ 2)) s₀ = 0 := ((d0.analyticAt s₀).analyticOrderAt_eq_zero).2 (Complex.exp_ne_zero _)
  have o1 : analyticOrderAt (fun s : ℂ => iL ℝ (x.1, s + x.2)) s₀ = (al (s₀ + x.2 + (wt ℝ x.1 : ℂ)) : ℕ∞) := by
    rw [e, ordR 1 _ s₀ one_ne_zero]; congr 2; ring
  rw [o0, zero_add, o1] at o
  exact o

theorem analyticOrderAt_exp_sq_mul_invRightGamma (x : CharacterEntry) (s₀ : ℂ) : Differentiable ℂ (fun s : ℂ => exp ((s + x.2) ^ 2) * iR ℝ (x.1, s + x.2)) ∧
    analyticOrderAt (fun s : ℂ => exp ((s + x.2) ^ 2) * iR ℝ (x.1, s + x.2)) s₀ = (al (1 - s₀ - x.2 + (wt ℝ (-x.1) : ℂ)) : ℕ∞) := by
  have e : (fun s : ℂ => exp ((s + x.2) ^ 2) * iR ℝ (x.1, s + x.2)) = fun s => (exp ((s + x.2) ^ 2) * I ^ (-(wt ℝ x.1 : ℤ))) * hR (-1 * s + (1 - x.2 + (wt ℝ (-x.1) : ℂ))) := by
    funext s; unfold iR; rw [iLR]; simp only
    rw [show 1 - (s + x.2) + (wt ℝ (-x.1) : ℂ) = -1 * s + (1 - x.2 + (wt ℝ (-x.1) : ℂ)) by ring]; ring
  have d0 : Differentiable ℂ fun s : ℂ => exp ((s + x.2) ^ 2) * I ^ (-(wt ℝ x.1 : ℤ)) := by fun_prop
  have d1 : Differentiable ℂ fun s : ℂ => hR (-1 * s + (1 - x.2 + (wt ℝ (-x.1) : ℂ))) := hRd.comp (by fun_prop)
  rw [e]
  refine ⟨d0.mul d1, ?_⟩
  have o := analyticOrderAt_mul (d0.analyticAt s₀) (d1.analyticAt s₀)
  have o0 : analyticOrderAt (fun s : ℂ => exp ((s + x.2) ^ 2) * I ^ (-(wt ℝ x.1 : ℤ))) s₀ = 0 :=
    ((d0.analyticAt s₀).analyticOrderAt_eq_zero).2 (mul_ne_zero (Complex.exp_ne_zero _) (zpow_ne_zero _ Complex.I_ne_zero))
  rw [o0, zero_add, ordR (-1) _ s₀ (neg_ne_zero.2 one_ne_zero)] at o
  rw [show 1 - s₀ - x.2 + (wt ℝ (-x.1) : ℂ) = -1 * s₀ + (1 - x.2 + (wt ℝ (-x.1) : ℂ)) by ring]
  exact o

noncomputable def LeftOrderSum (R : Multiset CharacterEntry) (s : ℂ) : ℕ := (R.map fun x => al (s + x.2 + (wt ℝ x.1 : ℂ))).sum
noncomputable def RightOrderSum (R : Multiset CharacterEntry) (s : ℂ) : ℕ := (R.map fun x => al (1 - s - x.2 + (wt ℝ (-x.1) : ℂ))).sum

theorem oEL (R : Multiset CharacterEntry) (s₀ : ℂ) : Differentiable ℂ (GaussianGammaProductLeft ℝ R) ∧ analyticOrderAt (GaussianGammaProductLeft ℝ R) s₀ = (LeftOrderSum R s₀ : ℕ∞) := by
  have h := ord_mprod R (fun x s => exp ((s + x.2) ^ 2) * iL ℝ (x.1, s + x.2)) s₀ fun x => (analyticOrderAt_exp_sq_mul_iL_real x s₀).1
  refine ⟨h.1, ?_⟩
  have h2 : analyticOrderAt (GaussianGammaProductLeft ℝ R) s₀ = _ := h.2
  rw [h2]; unfold LeftOrderSum
  rw [Nat.cast_multiset_sum, Multiset.map_map]
  exact congrArg _ (Multiset.map_congr rfl fun x _ => (analyticOrderAt_exp_sq_mul_iL_real x s₀).2)
theorem oER (R : Multiset CharacterEntry) (s₀ : ℂ) : Differentiable ℂ (GaussianGammaProductRight ℝ R) ∧ analyticOrderAt (GaussianGammaProductRight ℝ R) s₀ = (RightOrderSum R s₀ : ℕ∞) := by
  have h := ord_mprod R (fun x s => exp ((s + x.2) ^ 2) * iR ℝ (x.1, s + x.2)) s₀ fun x => (analyticOrderAt_exp_sq_mul_invRightGamma x s₀).1
  refine ⟨h.1, ?_⟩
  have h2 : analyticOrderAt (GaussianGammaProductRight ℝ R) s₀ = _ := h.2
  rw [h2]; unfold RightOrderSum
  rw [Nat.cast_multiset_sum, Multiset.map_map]
  exact congrArg _ (Multiset.map_congr rfl fun x _ => (analyticOrderAt_exp_sq_mul_invRightGamma x s₀).2)

theorem weight_eq_of_eq_zero_or_one (i : ℤ) (h : i = 0 ∨ i = 1) : (wt ℝ i : ℂ) = (i : ℂ) ∧ (wt ℝ (-i) : ℂ) = (i : ℂ) := by
  unfold wt; simp only [dd1, if_true]
  rcases h with rfl | rfl <;> simp

theorem int_eq_zero_of_neg_one_lt_of_lt_one (d : ℤ) (r : ℝ) (h : r = (d : ℝ)) (h1 : -1 < r) (h2 : r < 1) : d = 0 := by
  rw [h] at h1 h2
  have a : (-1 : ℤ) < d := by exact_mod_cast h1
  have b : d < 1 := by exact_mod_cast h2
  omega

theorem order_eq_ite_eq_of_abs_re_lt_half (x x₀ : CharacterEntry) (hx : (x.1 = 0 ∨ x.1 = 1) ∧ |x.2.re| < 1 / 2) (hx₀ : (x₀.1 = 0 ∨ x₀.1 = 1) ∧ |x₀.2.re| < 1 / 2) :
    al (-x₀.2 - (x₀.1 : ℂ) + x.2 + (wt ℝ x.1 : ℂ)) = if x = x₀ then 1 else 0 := by
  rw [(weight_eq_of_eq_zero_or_one x.1 hx.1).1]
  unfold al
  have b1 := abs_lt.1 hx.2
  have b2 := abs_lt.1 hx₀.2
  by_cases e : x = x₀
  · subst e; rw [if_pos rfl, if_pos ⟨0, by push_cast; ring⟩]
  · rw [if_neg e, if_neg]
    rintro ⟨m, hm⟩
    apply e
    have hr := congrArg Complex.re hm
    simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.intCast_re, Complex.mul_re, Complex.re_ofNat, Complex.natCast_re, Complex.im_ofNat, Complex.natCast_im, mul_zero, sub_zero] at hr
    have d0 := int_eq_zero_of_neg_one_lt_of_lt_one (x₀.1 - x.1 - 2 * m) (x.2.re - x₀.2.re) (by push_cast; linarith) (by linarith [b1.1, b2.2]) (by linarith [b1.2, b2.1])
    have e1 : x.1 = x₀.1 ∧ m = 0 := by
      rcases hx.1 with h | h <;> rcases hx₀.1 with h' | h' <;> rw [h, h'] at d0 <;> rw [h, h'] <;> omega
    refine Prod.ext e1.1 ?_
    rw [e1.1, e1.2] at hm
    push_cast at hm
    linear_combination hm

theorem order_one_sub_eq_zero_of_abs_re_lt_half (x x₀ : CharacterEntry) (hx : (x.1 = 0 ∨ x.1 = 1) ∧ |x.2.re| < 1 / 2) (hx₀ : (x₀.1 = 0 ∨ x₀.1 = 1) ∧ |x₀.2.re| < 1 / 2) :
    al (1 - (-x₀.2 - (x₀.1 : ℂ)) - x.2 + (wt ℝ (-x.1) : ℂ)) = 0 := by
  rw [(weight_eq_of_eq_zero_or_one x.1 hx.1).2]
  unfold al
  have b1 := abs_lt.1 hx.2
  have b2 := abs_lt.1 hx₀.2
  rw [if_neg]
  rintro ⟨m, hm⟩
  have hr := congrArg Complex.re hm
  simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.intCast_re, Complex.mul_re, Complex.re_ofNat, Complex.natCast_re, Complex.im_ofNat, Complex.natCast_im, mul_zero, sub_zero, Complex.one_re] at hr
  have p1 : (0 : ℝ) ≤ (x.1 : ℝ) := by rcases hx.1 with h | h <;> rw [h] <;> simp
  have p2 : (0 : ℝ) ≤ (x₀.1 : ℝ) := by rcases hx₀.1 with h | h <;> rw [h] <;> simp
  have p3 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  linarith [b1.2, b2.1]

theorem cnt (S : Multiset CharacterEntry) (x₀ : CharacterEntry) : (S.map fun x => if x = x₀ then 1 else 0).sum = S.count x₀ := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons t S ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.count_cons, add_comm]
    congr 1
    by_cases e : t = x₀
    · rw [if_pos e, if_pos e.symm]
    · rw [if_neg e, if_neg fun h => e h.symm]

theorem main : RealGammaQuotientDeterminesEntries := by
  intro R R' c b hc hp h
  have key : ∀ s, RightOrderSum R s + LeftOrderSum R' s = LeftOrderSum R s + RightOrderSum R' s := by
    intro s₀
    have e : (fun s => GaussianGammaProductRight ℝ R s * GaussianGammaProductLeft ℝ R' s) = fun s => c * exp (b * s) * (GaussianGammaProductLeft ℝ R s * GaussianGammaProductRight ℝ R' s) := funext h
    have o1 := analyticOrderAt_mul ((oER R s₀).1.analyticAt s₀) ((oEL R' s₀).1.analyticAt s₀)
    have o2 := analyticOrderAt_mul ((oEL R s₀).1.analyticAt s₀) ((oER R' s₀).1.analyticAt s₀)
    have d0 : Differentiable ℂ fun s => c * exp (b * s) := by fun_prop
    have o3 := analyticOrderAt_mul (d0.analyticAt s₀) (((oEL R s₀).1.mul (oER R' s₀).1).analyticAt s₀)
    have o4 : analyticOrderAt (fun s => c * exp (b * s)) s₀ = 0 :=
      ((d0.analyticAt s₀).analyticOrderAt_eq_zero).2 (mul_ne_zero hc (Complex.exp_ne_zero _))
    have f1 : analyticOrderAt (fun s => GaussianGammaProductRight ℝ R s * GaussianGammaProductLeft ℝ R' s) s₀ = (RightOrderSum R s₀ : ℕ∞) + LeftOrderSum R' s₀ := by
      rw [← (oER R s₀).2, ← (oEL R' s₀).2]; exact o1
    have f2 : analyticOrderAt (fun s => c * exp (b * s) * (GaussianGammaProductLeft ℝ R s * GaussianGammaProductRight ℝ R' s)) s₀ = (LeftOrderSum R s₀ : ℕ∞) + RightOrderSum R' s₀ := by
      rw [← (oEL R s₀).2, ← (oER R' s₀).2, ← zero_add (analyticOrderAt _ s₀ + analyticOrderAt _ s₀), ← o4, ← o2]; exact o3
    rw [e, f2] at f1
    exact_mod_cast f1.symm
  have cA : ∀ (S : Multiset CharacterEntry) (x₀ : CharacterEntry), (∀ x ∈ S, (x.1 = 0 ∨ x.1 = 1) ∧ |x.2.re| < 1 / 2) → ((x₀.1 = 0 ∨ x₀.1 = 1) ∧ |x₀.2.re| < 1 / 2) →
      LeftOrderSum S (-x₀.2 - (x₀.1 : ℂ)) = S.count x₀ ∧ RightOrderSum S (-x₀.2 - (x₀.1 : ℂ)) = 0 := by
    intro S x₀ hS hx₀
    constructor
    · unfold LeftOrderSum; rw [← cnt]
      exact congrArg _ (Multiset.map_congr rfl fun x hx => order_eq_ite_eq_of_abs_re_lt_half x x₀ (hS x hx) hx₀)
    · unfold RightOrderSum
      rw [Multiset.map_congr rfl fun x hx => order_one_sub_eq_zero_of_abs_re_lt_half x x₀ (hS x hx) hx₀]
      simp
  ext x₀
  by_cases hm : x₀ ∈ R + R'
  · have hx₀ := hp x₀ hm
    have a1 := cA R x₀ (fun x hx => hp x (Multiset.mem_add.2 (Or.inl hx))) hx₀
    have a2 := cA R' x₀ (fun x hx => hp x (Multiset.mem_add.2 (Or.inr hx))) hx₀
    have k := key (-x₀.2 - (x₀.1 : ℂ))
    rw [a1.1, a1.2, a2.1, a2.2] at k
    omega
  · rw [Multiset.mem_add, not_or] at hm
    rw [Multiset.count_eq_zero_of_notMem hm.1, Multiset.count_eq_zero_of_notMem hm.2]

end GeneralLinearForms.Proofs₂.GammaFactorRealDivisor
