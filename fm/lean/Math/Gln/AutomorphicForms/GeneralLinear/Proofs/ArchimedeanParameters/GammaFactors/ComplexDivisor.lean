import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.CMComparison

open Filter Complex
open scoped Topology Classical

namespace GeneralLinearForms.Proofs₂.GammaFactorComplexDivisor
open GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanWhittaker

noncomputable def hh (w : ℂ) : ℂ := (Gammaℂ w)⁻¹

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

theorem invGamma_add_one_mul_neg_reflection (A : ℂ) : hh (A + 1) * hh (-A) = -(hh A * hh (1 - A)) := by
  have h1 := hrec A
  have h2 := hrec (-A)
  rw [show -A + 1 = 1 - A by ring] at h2
  rw [h1, h2]; ring

theorem fn (n : ℕ) (A : ℂ) : hh (A + n) * hh (1 - A - n) = (-1) ^ n * (hh A * hh (1 - A)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := invGamma_add_one_mul_neg_reflection (A + n)
    rw [show A + (n : ℂ) + 1 = A + ((n + 1 : ℕ) : ℂ) by push_cast; ring, show -(A + (n : ℂ)) = 1 - A - ((n + 1 : ℕ) : ℂ) by push_cast; ring,
      show 1 - (A + (n : ℂ)) = 1 - A - n by ring, ih] at this
    rw [this, pow_succ]; ring

theorem dd2 : dd ℂ = 2 := Complex.finrank_real_complex
theorem dd1 : dd ℝ = 1 := Module.finrank_self ℝ
theorem rA_complex_eq_add_half (x : CharacterEntry) : rA ℂ x = x.2 + (x.1 : ℂ) / 2 := by unfold rA; rw [dd2]; push_cast; ring
theorem rB_complex_eq_sub_half (x : CharacterEntry) : rB ℂ x = x.2 - (x.1 : ℂ) / 2 := by unfold rB; rw [dd2]; push_cast; ring
theorem iLC (x : CharacterEntry) : iL ℂ x = hh (x.2 + (x.1.natAbs : ℂ) / 2) := by
  unfold iL wt hh
  simp only [dd2, show (2 : ℕ) ≠ 1 by norm_num, if_false]
theorem iRC (x : CharacterEntry) : iR ℂ x = I ^ (-(x.1.natAbs : ℤ)) * hh (1 - x.2 + (x.1.natAbs : ℂ) / 2) := by
  unfold iR; rw [iLC]
  have : wt ℂ x.1 = x.1.natAbs := by unfold wt; simp only [dd2, show (2 : ℕ) ≠ 1 by norm_num, if_false]
  rw [this]; simp only [Int.natAbs_neg]

theorem pairC (x : CharacterEntry) (s : ℂ) : hh (s + rA ℂ x) * hh (s + rB ℂ x) * (exp ((s + x.2) ^ 2) * iR ℂ (x.1, s + x.2)) ^ 2 =
    ((-1) ^ x.1.natAbs * (I ^ (-(x.1.natAbs : ℤ))) ^ 2) * (hh (1 - s - rA ℂ x) * hh (1 - s - rB ℂ x) * (exp ((s + x.2) ^ 2) * iL ℂ (x.1, s + x.2)) ^ 2) := by
  rw [iLC, iRC]
  simp only
  set n := x.1.natAbs with hn
  set A : ℂ := s + (x.2 - (n : ℂ) / 2) with hA
  have f := fn n A
  have hε : ((-1 : ℂ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  have e1 : s + x.2 + (n : ℂ) / 2 = A + n := by rw [hA]; ring
  have e2 : 1 - (s + x.2) + (n : ℂ) / 2 = 1 - A := by rw [hA]; ring
  rw [e1, e2]
  have key : ∀ a1 a2 a3 a4 E J ε : ℂ, a1 * a4 = ε * (a2 * a3) → ε ^ 2 = 1 → a1 * a2 * (E * (J * a3)) ^ 2 = (ε * J ^ 2) * (a4 * a3 * (E * a1) ^ 2) := by
    intro a1 a2 a3 a4 E J ε h1 h2
    linear_combination (-ε * J ^ 2 * E ^ 2 * a1 * a3) * h1 - (E ^ 2 * J ^ 2 * a1 * a2 * a3 ^ 2) * h2
  rcases le_total 0 x.1 with h | h
  · have c : (x.1 : ℂ) = (n : ℂ) := by
      have : ((n : ℕ) : ℤ) = x.1 := Int.natAbs_of_nonneg h
      exact_mod_cast this.symm
    rw [rA_complex_eq_add_half, rB_complex_eq_sub_half, c, show s + (x.2 + (n : ℂ) / 2) = A + n by rw [hA]; ring, show s + (x.2 - (n : ℂ) / 2) = A from rfl,
      show 1 - s - (x.2 + (n : ℂ) / 2) = 1 - A - n by rw [hA]; ring, show 1 - s - (x.2 - (n : ℂ) / 2) = 1 - A by rw [hA]; ring]
    exact key _ _ _ _ _ _ _ f hε
  · have c : (x.1 : ℂ) = -(n : ℂ) := by
      have : ((n : ℕ) : ℤ) = -x.1 := Int.ofNat_natAbs_of_nonpos h
      have : x.1 = -((n : ℕ) : ℤ) := by omega
      rw [this]; push_cast; ring
    rw [rA_complex_eq_add_half, rB_complex_eq_sub_half, c, show s + (x.2 + -(n : ℂ) / 2) = A by rw [hA]; ring, show s + (x.2 - -(n : ℂ) / 2) = A + n by rw [hA]; ring,
      show 1 - s - (x.2 + -(n : ℂ) / 2) = 1 - A by rw [hA]; ring, show 1 - s - (x.2 - -(n : ℂ) / 2) = 1 - A - n by rw [hA]; ring,
      mul_comm (hh A), mul_comm (hh (1 - A))]
    exact key _ _ _ _ _ _ _ f hε

theorem weightAux (ε : ℤ) : (wt ℝ ε = 0 ∧ wt ℝ (ε + 1) = 1 ∧ wt ℝ (-ε) = 0 ∧ wt ℝ (-(ε + 1)) = 1) ∨ (wt ℝ ε = 1 ∧ wt ℝ (ε + 1) = 0 ∧ wt ℝ (-ε) = 1 ∧ wt ℝ (-(ε + 1)) = 0) := by
  unfold wt
  simp only [dd1, if_true]
  rcases Int.emod_two_eq_zero_or_one ε with h | h
  · left
    have a : (ε + 1) % 2 = 1 := by omega
    have b : (-ε) % 2 = 0 := by omega
    have c : (-(ε + 1)) % 2 = 1 := by omega
    rw [h, a, b, c]; simp
  · right
    have a : (ε + 1) % 2 = 0 := by omega
    have b : (-ε) % 2 = 1 := by omega
    have c : (-(ε + 1)) % 2 = 0 := by omega
    rw [h, a, b, c]; simp

theorem gg (w : ℂ) : (Gammaℝ w)⁻¹ * (Gammaℝ (w + 1))⁻¹ = hh w := by
  unfold hh; rw [← mul_inv, Complex.Gammaℝ_mul_Gammaℝ_add_one]

theorem iL_real_mul_iL_real_succ (ε : ℤ) (w : ℂ) : iL ℝ (ε, w) * iL ℝ (ε + 1, w) = hh w := by
  unfold iL; simp only [dd1, if_true]
  rcases weightAux ε with ⟨a, b, _, _⟩ | ⟨a, b, _, _⟩
  · rw [a, b]; simpa using gg w
  · rw [a, b, mul_comm]; simpa using gg w

theorem pairR (ε : ℤ) (w : ℂ) : iR ℝ (ε, w) * iR ℝ (ε + 1, w) = I ^ (-1 : ℤ) * hh (1 - w) := by
  unfold iR iL; simp only [dd1, if_true]
  rcases weightAux ε with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
  · rw [a, b, c, d]
    have := gg (1 - w)
    simp only [Nat.cast_zero, Nat.cast_one, neg_zero, zpow_zero, one_mul, add_zero]
    rw [← this]; ring
  · rw [a, b, c, d]
    have := gg (1 - w)
    simp only [Nat.cast_zero, Nat.cast_one, neg_zero, zpow_zero, one_mul, add_zero]
    rw [← this]; ring

theorem dprod {α : Type} (T : Multiset α) (f : α → ℂ → ℂ) (hf : ∀ t, Differentiable ℂ (f t)) : Differentiable ℂ (fun s => (T.map fun t => f t s).prod) := by
  induction T using Multiset.induction_on with
  | empty => simp only [Multiset.map_zero, Multiset.prod_zero]; exact differentiable_const _
  | cons a T ih => simp only [Multiset.map_cons, Multiset.prod_cons]; exact (hf a).mul ih

theorem mp2 (C : Multiset CharacterEntry) (f g : CharacterEntry → ℂ) : (C.map f).prod * ((C.map g).prod) ^ 2 = (C.map fun x => f x * (g x) ^ 2).prod := by
  rw [← Multiset.prod_map_pow, ← Multiset.prod_map_mul]
theorem mpT (C : Multiset CharacterEntry) (φ : ℂ → ℂ) : ((C.map (rA ℂ) + C.map (rB ℂ)).map φ).prod = (C.map fun x => φ (rA ℂ x) * φ (rB ℂ x)).prod := by
  rw [Multiset.map_add, Multiset.prod_add, Multiset.map_map, Multiset.map_map, ← Multiset.prod_map_mul]; rfl

theorem main : ComplexGammaQuotientDeterminesShifts → ComplexRealGammaQuotientComparison := by
  intro hdvG C R c b hc h
  set T := R.map Prod.snd with hT
  set T' := C.map (rA ℂ) + C.map (rB ℂ) with hT'
  let P : ℂ → ℂ := fun s => (T.map fun p => hh (s + p)).prod
  let Q : ℂ → ℂ := fun s => (T.map fun p => hh (1 - s - p)).prod
  let U : ℂ → ℂ := fun s => (T'.map fun p => hh (s + p)).prod
  let V : ℂ → ℂ := fun s => (T'.map fun p => hh (1 - s - p)).prod
  let eR : ℂ → ℂ := fun s => (R.map fun y => exp ((s + y.2) ^ 2) ^ 2).prod
  let cR : ℂ := (R.map fun _ => I ^ (-1 : ℤ)).prod
  let K : ℂ := (C.map fun x => (-1 : ℂ) ^ x.1.natAbs * (I ^ (-(x.1.natAbs : ℤ))) ^ 2).prod
  have heR : ∀ s, eR s ≠ 0 := fun s => Multiset.prod_ne_zero fun h0 => by
    obtain ⟨y, _, e⟩ := Multiset.mem_map.1 h0
    exact pow_ne_zero 2 (Complex.exp_ne_zero _) e
  have hcR : cR ≠ 0 := Multiset.prod_ne_zero fun h0 => by
    obtain ⟨y, _, e⟩ := Multiset.mem_map.1 h0
    exact zpow_ne_zero _ Complex.I_ne_zero e
  have hK : K ≠ 0 := Multiset.prod_ne_zero fun h0 => by
    obtain ⟨y, _, e⟩ := Multiset.mem_map.1 h0
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) (pow_ne_zero 2 (zpow_ne_zero _ Complex.I_ne_zero)) e
  have L1 : ∀ s, GaussianGammaProductLeft ℝ R s * GaussianGammaProductLeft ℝ (R.map (· + (1, 0))) s = eR s * P s := by
    intro s
    show _ = (R.map fun y => exp ((s + y.2) ^ 2) ^ 2).prod * ((R.map Prod.snd).map fun p => hh (s + p)).prod
    unfold GaussianGammaProductLeft
    rw [Multiset.map_map, Multiset.map_map, ← Multiset.prod_map_mul, ← Multiset.prod_map_mul]
    refine congrArg _ (Multiset.map_congr rfl fun y _ => ?_)
    simp only [Function.comp, Prod.fst_add, Prod.snd_add, add_zero]
    linear_combination (exp ((s + y.2) ^ 2)) ^ 2 * iL_real_mul_iL_real_succ y.1 (s + y.2)
  have L2 : ∀ s, GaussianGammaProductRight ℝ R s * GaussianGammaProductRight ℝ (R.map (· + (1, 0))) s = eR s * cR * Q s := by
    intro s
    show _ = (R.map fun y => exp ((s + y.2) ^ 2) ^ 2).prod * (R.map fun _ => I ^ (-1 : ℤ)).prod * ((R.map Prod.snd).map fun p => hh (1 - s - p)).prod
    unfold GaussianGammaProductRight
    rw [Multiset.map_map, Multiset.map_map, ← Multiset.prod_map_mul, ← Multiset.prod_map_mul, ← Multiset.prod_map_mul]
    refine congrArg _ (Multiset.map_congr rfl fun y _ => ?_)
    simp only [Function.comp, Prod.fst_add, Prod.snd_add, add_zero]
    rw [show 1 - s - y.2 = 1 - (s + y.2) by ring]
    linear_combination (exp ((s + y.2) ^ 2)) ^ 2 * pairR y.1 (s + y.2)
  have L3 : ∀ s, U s * (GaussianGammaProductRight ℂ C s) ^ 2 = K * (V s * (GaussianGammaProductLeft ℂ C s) ^ 2) := by
    intro s
    show ((C.map (rA ℂ) + C.map (rB ℂ)).map fun p => hh (s + p)).prod * _ = (C.map fun x => (-1 : ℂ) ^ x.1.natAbs * (I ^ (-(x.1.natAbs : ℤ))) ^ 2).prod * (((C.map (rA ℂ) + C.map (rB ℂ)).map fun p => hh (1 - s - p)).prod * _)
    rw [mpT, mpT]
    unfold GaussianGammaProductRight GaussianGammaProductLeft
    rw [mp2, mp2, ← Multiset.prod_map_mul]
    exact congrArg _ (Multiset.map_congr rfl fun x _ => pairC x s)
  let Gf : ℂ → ℂ := fun s => K * (P s * V s) - c * cR * exp (b * s) * (U s * Q s)
  have hz : ∀ s, (GaussianGammaProductRight ℂ C s) ^ 2 * Gf s = 0 := by
    intro s
    have h' := h s
    rw [L1, L2] at h'
    have l3 := L3 s
    refine (mul_eq_zero.1 (?_ : eR s * ((GaussianGammaProductRight ℂ C s) ^ 2 * Gf s) = 0)).resolve_left (heR s)
    show eR s * ((GaussianGammaProductRight ℂ C s) ^ 2 * (K * (P s * V s) - c * cR * exp (b * s) * (U s * Q s))) = 0
    linear_combination (K * V s) * h' - (c * cR * exp (b * s) * eR s * Q s) * l3
  have dh : ∀ (ε q : ℂ), Differentiable ℂ fun s => hh (ε * s + q) := fun ε q => hd.comp (by fun_prop)
  have dP : Differentiable ℂ P := dprod T _ fun p => hd.comp (by fun_prop)
  have dQ : Differentiable ℂ Q := dprod T _ fun p => hd.comp (by fun_prop)
  have dU : Differentiable ℂ U := dprod T' _ fun p => hd.comp (by fun_prop)
  have dV : Differentiable ℂ V := dprod T' _ fun p => hd.comp (by fun_prop)
  have dG : Differentiable ℂ Gf := ((dP.mul dV).const_mul K).sub (Differentiable.mul (by fun_prop) (dU.mul dQ))
  set t₀ : ℝ := (C.map fun x => |x.2.im|).sum with ht₀
  have hne : ∀ s : ℂ, t₀ < s.im → GaussianGammaProductRight ℂ C s ≠ 0 := by
    intro s hs
    unfold GaussianGammaProductRight
    refine Multiset.prod_ne_zero fun h0 => ?_
    obtain ⟨x, hx, e⟩ := Multiset.mem_map.1 h0
    rcases mul_eq_zero.1 e with e | e
    · exact Complex.exp_ne_zero _ e
    · rw [iRC] at e
      rcases mul_eq_zero.1 e with e | e
      · exact zpow_ne_zero _ Complex.I_ne_zero e
      · obtain ⟨m, hm⟩ := (gz _).1 e
        have i1 := congrArg Complex.im hm
        have r1 : (((x.1.natAbs : ℂ)) / 2).im = 0 := by
          rw [show ((x.1.natAbs : ℂ) / 2) = (((x.1.natAbs : ℝ) / 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_im]
        simp only [Complex.add_im, Complex.sub_im, Complex.one_im, Complex.neg_im, Complex.natCast_im, r1] at i1
        have : |x.2.im| ≤ t₀ := by
          refine Multiset.single_le_sum (fun y hy => ?_) _ (Multiset.mem_map_of_mem (fun x : CharacterEntry => |x.2.im|) hx)
          obtain ⟨z, _, rfl⟩ := Multiset.mem_map.1 hy
          exact abs_nonneg _
        have := neg_abs_le x.2.im
        linarith
  have hG0 : Gf = 0 := by
    have a1 : AnalyticOnNhd ℂ Gf Set.univ := fun z _ => dG.analyticAt z
    refine a1.eq_of_eventuallyEq (fun z _ => analyticAt_const) (z₀ := ((t₀ + 1 : ℝ) : ℂ) * I) ?_
    have ho : IsOpen {s : ℂ | t₀ < s.im} := isOpen_lt continuous_const Complex.continuous_im
    have hm : ((t₀ + 1 : ℝ) : ℂ) * I ∈ {s : ℂ | t₀ < s.im} := by
      show t₀ < (((t₀ + 1 : ℝ) : ℂ) * I).im
      simp
    filter_upwards [ho.mem_nhds hm] with s hs
    exact (mul_eq_zero.1 (hz s)).resolve_left (pow_ne_zero 2 (hne s hs))
  refine hdvG T T' (c * cR / K) b (div_ne_zero (mul_ne_zero hc hcR) hK) fun s => ?_
  have := congrFun hG0 s
  show P s * V s = c * cR / K * exp (b * s) * (U s * Q s)
  have g0 : K * (P s * V s) - c * cR * exp (b * s) * (U s * Q s) = 0 := this
  field_simp
  linear_combination g0

end GeneralLinearForms.Proofs₂.GammaFactorComplexDivisor
