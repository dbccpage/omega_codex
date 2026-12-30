import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewforms.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Conductor.FunctionalEquationUniqueness

open Filter Complex Maass.Further.Relation FiniteCoverTheory.Completion
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.ClassicalNewforms
open GeneralLinearForms.EpsilonFactors₂ GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Local GeneralLinearForms.Link GeneralLinearForms.Proofs₂.SelbergMembership_one
open GeneralLinearForms.SelbergMembership (ig)
open GeneralLinearForms.EpsilonFactors₂.cancel (U_diff ord_far red)
open GeneralLinearForms.EpsilonFactors₂.eqn (pole pole_diff pole_ne pole_refl conj_rpow)
variable {S : Finset Nat.Primes} {β β' : Nat.Primes → Multiset ℂ} {μ μ' : Multiset ℂ} {N N' : ℝ} {ε ε' s : ℂ}

theorem WeakFunctionalEquation.of_eqn (h : HasRationalFunctionalEquation β μ N ε) : WeakFunctionalEquation β μ N ε := by
  obtain ⟨⟨D, r⟩, m, hN, hε, T, Λ, d, f, e⟩ := h
  refine ⟨⟨D, fun p => ⟨(r p).1, fun z hz => ⟨((r p).2 z hz).1, ((r p).2 z hz).2.trans_lt ?_⟩⟩⟩, m, hN, hε, T, Λ, d, f, by simpa only [ofReal_natCast] using e⟩
  exact Real.lt_sqrt_of_sq_lt (by exact_mod_cast p.2.one_lt)

namespace Uniq

theorem eul_ne (p : Nat.Primes) {a : Multiset ℂ} (h : ∀ z ∈ a, ‖z‖ < √((p : ℕ) : ℝ)) (hs : 1 / 2 ≤ s.re) : eulerFactorPolynomial a (((p : ℕ) : ℂ) ^ (-s)) ≠ 0 := Multiset.prod_ne_zero fun z => by
  obtain ⟨x, hx, z⟩ := Multiset.mem_map.1 z
  have p1 : (1 : ℝ) < (p : ℕ) := by exact_mod_cast p.2.one_lt
  have := congrArg norm (sub_eq_zero.1 z)
  rw [norm_one, norm_mul, norm_natCast_cpow_of_pos p.2.pos, neg_re, Real.rpow_neg (by linarith), eq_mul_inv_iff_mul_eq₀ (by positivity), one_mul] at this
  have h1 := h x hx
  rw [Real.sqrt_eq_rpow, ← this] at h1
  exact h1.not_ge (Real.rpow_le_rpow_of_exponent_le p1.le hs)

theorem U_ne (h : ∀ p ∈ S, ∀ z ∈ β p, ‖z‖ < √((p : ℕ) : ℝ)) (m : ∀ x ∈ μ, 0 ≤ x.re) (s : ℂ) (hs : 1 / 2 ≤ s.re) : U S β μ s ≠ 0 :=
  mul_ne_zero (invGammaProd_ne_zero_of_re_pos μ m s (by linarith)) (Finset.prod_ne_zero_iff.2 fun p hp => eul_ne p (h p hp) hs)

theorem st_ne {f : ℂ → ℂ} (h : ∀ s : ℂ, 1 / 2 ≤ s.re → f s ≠ 0) (s : ℂ) (hs : s.re ≤ 1 / 2) : st f s ≠ 0 :=
  (map_ne_zero _).2 (h _ (by simp only [sub_re, one_re, conj_re]; linarith))

theorem euler_ne {D : ℕ} {x : ℂ} (h : ∀ p, (β p).card ≤ D ∧ ∀ z ∈ β p, z ≠ 0 ∧ ‖z‖ < √((p : ℕ) : ℝ))
    (e : HasProd (fun p => (eulerFactorPolynomial (β p) (((p : ℕ) : ℂ) ^ (-3 : ℂ)))⁻¹) x) : x ≠ 0 := by
  refine eqn.euler_ne (D := D) (s := 2) (β := fun p => (β p).map (· / (p : ℕ))) (fun p => ⟨by simpa using (h p).1, Multiset.forall_mem_map_iff.2 fun z hz => ?_⟩) (by norm_num) ?_
  · have p1 : (1 : ℝ) < (p : ℕ) := by exact_mod_cast p.2.one_lt
    refine ⟨div_ne_zero ((h p).2 z hz).1 (Nat.cast_ne_zero.2 p.2.ne_zero), ?_⟩
    rw [norm_div, norm_natCast, div_le_one (by linarith)]
    exact ((h p).2 z hz).2.le.trans (Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩)
  · convert e using 3 with p
    simp only [eulerFactorPolynomial, Multiset.map_map]
    congr 2; ext z
    have := (Nat.cast_ne_zero (R := ℂ)).2 p.2.ne_zero
    simp only [Function.comp, cpow_neg, cpow_ofNat]
    field_simp

theorem cancel (hβ : ∀ p ∈ S, ∀ z ∈ β p + β' p, z ≠ 0 ∧ ‖z‖ < √((p : ℕ) : ℝ)) (hμ : ∀ m ∈ μ + μ', 0 ≤ m.re) (hN : 0 < N) (hN' : 0 < N') (hε : ε ≠ 0)
    (e : ∀ s, ε * (N : ℂ) ^ (1 / 2 - s) * U S β μ s * conj (U S β' μ' (1 - conj s)) = ε' * (N' : ℂ) ^ (1 / 2 - s) * U S β' μ' s * conj (U S β μ (1 - conj s))) :
    (∀ p ∈ S, β p = β' p) ∧ μ = μ' ∧ N = N' ∧ ε = ε' := by
  simp only [Multiset.mem_add, or_imp, forall_and] at hβ hμ
  obtain ⟨⟨z1, z2⟩, b1, b2⟩ := hβ
  have u := U_ne b1 hμ.1
  have u' := U_ne b2 hμ.2
  have hε' : ε' ≠ 0 := fun z => mul_ne_zero (mul_ne_zero (mul_ne_zero hε (G.pow_ne hN _)) (u (1 / 2) (by simp))) (st_ne u' (1 / 2) (by norm_num)) ((e _).trans (by simp [z]))
  have dp {N : ℝ} (ε : ℂ) (hN : 0 < N) : Differentiable ℂ fun s : ℂ => ε * (N : ℂ) ^ (1 / 2 - s) :=
    ((differentiable_id.const_sub _).const_cpow (.inl (ofReal_ne_zero.2 hN.ne'))).const_mul _
  have D {N : ℝ} {ε : ℂ} {β μ} (hN : 0 < N) (hε : ε ≠ 0) (u : ∀ s : ℂ, 1 / 2 ≤ s.re → U S β μ s ≠ 0) :
      Differentiable ℂ (fun s => ε * (N : ℂ) ^ (1 / 2 - s) * st (U S β μ) s) ∧ ∀ s : ℂ, s.re ≤ 1 / 2 → ∀ z : ℂ, z.re = s.re → ε * (N : ℂ) ^ (1 / 2 - z) * st (U S β μ) z ≠ 0 :=
    ⟨(dp ε hN).mul (st_diff (U_diff S β μ)), fun s hs z hz => mul_ne_zero (mul_ne_zero hε (G.pow_ne hN _)) (st_ne u z (hz ▸ hs))⟩
  obtain ⟨d, n⟩ := D hN hε u'
  obtain ⟨d', n'⟩ := D hN' hε' u
  have E : (fun s => ε * (N : ℂ) ^ (1 / 2 - s) * st (U S β' μ') s * U S β μ s) = fun s => ε' * (N' : ℂ) ^ (1 / 2 - s) * st (U S β μ) s * U S β' μ' s :=
    funext fun s => by simp only [st]; linear_combination e s
  have eβ : ∀ p ∈ S, β p = β' p := fun p hp => Multiset.ext.2 fun z => by
    by_cases h : z ≠ 0 ∧ ‖z‖ < √((p : ℕ) : ℝ)
    · have l : 0 < Real.log p := Real.log_pos (by exact_mod_cast p.2.one_lt)
      have hs : (log z / Real.log p).re ≤ 1 / 2 := by
        rw [div_ofReal_re, log_re, div_le_iff₀ l]
        linarith [Real.log_le_log (norm_pos_iff.2 h.1) h.2.le, Real.log_sqrt (Nat.cast_nonneg (α := ℝ) (p : ℕ))]
      obtain ⟨m, h1, h2⟩ := ((ord_far (β := β) (μ := μ) d (n _ hs) hp).and (ord_far (β := β') (μ := μ') d' (n' _ hs) hp)).exists
      have := ord_uniq (E ▸ h1) h2
      rwa [Nat.cast_inj, cpow_eq_exp p.2, mul_div_cancel₀ _ (ofReal_ne_zero.2 l.ne'), exp_log h.1] at this
    · rw [Multiset.count_eq_zero.2 fun x => h ⟨z1 p hp z x, b1 p hp z x⟩, Multiset.count_eq_zero.2 fun x => h ⟨z2 p hp z x, b2 p hp z x⟩]
  have o (s : ℂ) : (μ.map (gammaOrder s)).sum = (μ'.map (gammaOrder s)).sum := by
    rcases le_or_gt s.re (1 / 2) with hs | hs
    · exact neg_injective ((red d (n s hs)).unique (red d' (n' s hs)) fun z _ => congrFun E z)
    · rw [Multiset.map_congr rfl fun m hm => gammaOrder_eq_zero (hμ.1 m hm) (one_half_pos.trans hs),
        Multiset.map_congr rfl fun m hm => gammaOrder_eq_zero (hμ.2 m hm) (one_half_pos.trans hs)]
      simp
  obtain rfl : μ = μ' := Multiset.ext.2 fun z => by
    have := o (-z + 2)
    simp only [funext (gammaOrder_add_two (-z)), Multiset.sum_map_add, o, neg_inj, sum_ite, add_right_inj, Nat.cast_inj] at this
    exact this
  have eU : U S β' μ = U S β μ := funext fun s => congrArg _ (Finset.prod_congr rfl fun p hp => by rw [eβ p hp])
  have c := entire_mul_right_cancel (dp ε hN) (dp ε' hN') ((st_diff (U_diff S β μ)).mul (U_diff S β μ))
    (fun z => mul_ne_zero (st_ne u (1 / 2) (by norm_num)) (u (1 / 2) (by simp)) (congrFun z (1 / 2))) fun s => by
      have := congrFun E s
      rw [eU] at this
      simp only [Pi.mul_apply]
      linear_combination this
  obtain rfl : ε = ε' := by simpa using c (1 / 2)
  have := mul_left_cancel₀ hε (c (-1 / 2))
  norm_num at this
  exact ⟨eβ, rfl, this, rfl⟩

end Uniq

open Uniq in
theorem s_uniq : St_uniq := fun β μ N ε β' μ' N' ε' h h' ev => by
  obtain ⟨⟨D, r⟩, m, hN, hε, T, Λ, d, f, e⟩ := h
  obtain ⟨⟨D', r'⟩, m', hN', -, T', Λ', d', f', e'⟩ := h'
  obtain ⟨S, hS⟩ : ∃ S : Finset Nat.Primes, ∀ p ∉ S, β p = β' p := ⟨(eventually_cofinite.1 ev).toFinset, by simp⟩
  have off {β : Nat.Primes → Multiset ℂ} {s x : ℂ} (r : ∀ p, ∀ z ∈ β p, z ≠ 0 ∧ ‖z‖ < √((p : ℕ) : ℝ)) (hs : 2 < s.re) (e : HasProd (fun p => (eulerFactorPolynomial (β p) (((p : ℕ) : ℂ) ^ (-s)))⁻¹) x) :
      HasProd (fun p => if p ∈ S then 1 else (eulerFactorPolynomial (β p) (((p : ℕ) : ℂ) ^ (-s)))⁻¹) (x * ∏ p ∈ S, eulerFactorPolynomial (β p) (((p : ℕ) : ℂ) ^ (-s))) := by
    convert e.mul (hasProd_prod_of_ne_finset_one (s := S) (f := fun p => if p ∈ S then eulerFactorPolynomial (β p) (((p : ℕ) : ℂ) ^ (-s)) else 1) fun p hp => ite_eq_right hp) using 2 with p
    · split_ifs <;> simp [eul_ne (s := s) p (fun z hz => (r p z hz).2) (by linarith)]
    · simp
  have E : (fun s => Λ s * U S β μ s * ((N' : ℂ) ^ (s / 2) * pole T' s)) = fun s => Λ' s * U S β' μ' s * ((N : ℂ) ^ (s / 2) * pole T s) :=
    AnalyticOnNhd.eq_of_eventuallyEq (z₀ := 3) (fun z _ => ((d.mul (U_diff S β μ)).mul ((G.pow_diff hN').mul (pole_diff T'))).analyticAt z)
      (fun z _ => ((d'.mul (U_diff S β' μ')).mul ((G.pow_diff hN).mul (pole_diff T))).analyticAt z) <| by
      filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds (show 2 < re 3 by norm_num)] with s (hs : 2 < s.re)
      have := (off (fun p => (r p).2) hs (e s hs)).unique (by
        convert off (fun p => (r' p).2) hs (e' s hs) using 2 with p
        split_ifs with hp
        exacts [rfl, by rw [hS p hp]])
      rwa [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff (mul_ne_zero (G.pow_ne hN _) (pole_ne T (one_lt_two.trans hs)))
        (mul_ne_zero (G.pow_ne hN' _) (pole_ne T' (one_lt_two.trans hs))), mul_assoc (Λ s), mul_assoc (Λ' s)] at this
  have dU {N : ℝ} (hN : 0 < N) (ε : ℂ) β μ β' μ' : Differentiable ℂ fun s => ε * (N : ℂ) ^ (1 / 2 - s) * U S β μ s * conj (U S β' μ' (1 - conj s)) :=
    ((((differentiable_id.const_sub _).const_cpow (.inl (ofReal_ne_zero.2 hN.ne'))).const_mul _).mul (U_diff S β μ)).mul (st_diff (U_diff S β' μ'))
  have cN {N : ℝ} (hN : 0 < N) (s : ℂ) : conj ((N : ℂ) ^ ((1 - conj s) / 2)) = N ^ (1 / 2 - s) * N ^ (s / 2) := by
    rw [conj_rpow hN.le, ← cpow_add _ _ (ofReal_ne_zero.2 hN.ne')]
    congr 1; simp [map_ofNat]; ring
  obtain ⟨k, k'⟩ := cancel (S := S) (ε' := ε') (fun p _ z hz => (Multiset.mem_add.1 hz).elim ((r p).2 z) ((r' p).2 z)) (fun z hz => (Multiset.mem_add.1 hz).elim (m z) (m' z)) hN hN'
    (norm_ne_zero_iff.1 (hε ▸ one_ne_zero)) (entire_mul_right_cancel (dU hN _ _ _ _ _) (dU hN' _ _ _ _ _) ((d.mul (pole_diff T')).mul ((G.pow_diff hN).mul (G.pow_diff hN')))
      (fun z => mul_ne_zero (mul_ne_zero (fun z => euler_ne r (e 3 (by norm_num)) (by simp [z])) (pole_ne T' (by norm_num)))
        (mul_ne_zero (G.pow_ne hN _) (G.pow_ne hN' _)) (congrFun z 3)) fun s => by
      have h1 := congrFun E s
      have h2 := congrArg conj (congrFun E (1 - conj s))
      simp only [map_mul, pole_refl, cN hN, cN hN', Pi.mul_apply] at h1 h2 ⊢
      rw [f s] at h1 ⊢
      rw [f' s] at h1
      linear_combination ε * (N : ℂ) ^ (s / 2) * (conj (U S β' μ' (1 - conj s)) * (N : ℂ) ^ (1 / 2 - s) * h1 - ε' * U S β' μ' s * h2))
  exact ⟨funext fun p => (em (p ∈ S)).elim (k p) (hS p), k'⟩

end GeneralLinearForms.ClassicalNewforms
