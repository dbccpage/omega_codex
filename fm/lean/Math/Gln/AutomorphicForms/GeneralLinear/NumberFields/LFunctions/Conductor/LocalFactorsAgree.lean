import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Conductor.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.EulerFactorOrders
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RiemannHypothesis.CriticalLine
import Gln.GaussianModel.FiniteCovers.InfinitePlace.Uniqueness.PoleOrders

open Filter Complex Maass.Further.Relation FiniteCoverTheory.Completion
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.EpsilonFactors₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Local GeneralLinearForms.Link GeneralLinearForms.Proofs₂.SelbergMembership_one
open GeneralLinearForms.SelbergMembership (ig)
variable {S : Finset Nat.Primes} {β : Nat.Primes → Multiset ℂ} {μ : Multiset ℂ} {g : ℂ → ℂ} {s : ℂ}
namespace cancel

theorem U_diff (S : Finset Nat.Primes) (β : Nat.Primes → Multiset ℂ) (μ : Multiset ℂ) : Differentiable ℂ (U S β μ) :=
  (invGammaProd_differentiable μ).mul (G.dprod S.val (fun p s => eulerFactorPolynomial (β p) (((p : ℕ) : ℂ) ^ (-s))) fun p => G.dprod (β p) (fun z s => 1 - z * ((p : ℕ) : ℂ) ^ (-s)) fun _ =>
    (differentiable_const _).sub ((differentiable_id.neg.const_cpow (.inl (Nat.cast_ne_zero.2 p.2.ne_zero))).const_mul _))

theorem eul_ne (p : Nat.Primes) {a : Multiset ℂ} (h : ∀ z ∈ a, ‖z‖ ≤ 1) (hs : 0 < s.re) : eulerFactorPolynomial a (((p : ℕ) : ℂ) ^ (-s)) ≠ 0 := Multiset.prod_ne_zero fun z => by
  obtain ⟨x, hx, z⟩ := Multiset.mem_map.1 z
  exact LanglandsGroupStatements.FiniteSetEulerFactors.factor_ne_zero p (h x hx) hs z

theorem U_ne (h : ∀ p ∈ S, ∀ z ∈ β p, ‖z‖ ≤ 1) (m : ∀ x ∈ μ, 0 ≤ x.re) (s : ℂ) (hs : 0 < s.re) : U S β μ s ≠ 0 :=
  mul_ne_zero (invGammaProd_ne_zero_of_re_pos μ m s hs) (Finset.prod_ne_zero_iff.2 fun p hp => eul_ne p (h p hp) hs)

theorem ord_far (d : Differentiable ℂ g) (n : ∀ z : ℂ, z.re = s.re → g z ≠ 0) {p : Nat.Primes} (hp : p ∈ S) :
    ∀ᶠ m : ℤ in cofinite, HasOrder (fun z => g z * U S β μ z) (point p s m) ((β p).count (((p : ℕ) : ℂ) ^ s)) := by
  filter_upwards [(eventually_all_finset S).2 fun l _ => ord_eul_point p.2 l.2 (β l) s, (eventually_all_finset μ.toFinset).2 fun x _ => eventually_im_ne p.2 s (-x.im)] with m h1 h2
  have i : ig μ (point p s m) ≠ 0 := Multiset.prod_ne_zero fun z => by
    obtain ⟨x, hx, z⟩ := Multiset.mem_map.1 z
    obtain ⟨j, z⟩ := Gammaℝ_eq_zero_iff.1 (inv_eq_zero.1 z)
    exact h2 x (Multiset.mem_toFinset.2 hx) (by simpa [add_eq_zero_iff_eq_neg] using congrArg im z)
  simpa [Nat.Primes.coe_nat_inj, hp, U] using (HasOrder.zero (d.analyticAt _) (n _ (point_re m))).mul ((HasOrder.zero ((invGammaProd_differentiable μ).analyticAt _) i).mul (HasOrder.prod h1))

theorem red (d : Differentiable ℂ g) (n : ∀ z : ℂ, z.re = s.re → g z ≠ 0) : Reduced (fun z => g z * U S β μ z) s (-(μ.map (gammaOrder s)).sum) := by
  simpa [Multiset.sum_map_neg, U, ig, eulerFactorPolynomial] using (Reduced.of_entire d n).mul ((Reduced.prod μ fun m => (Reduced.gamma s m).inv).mul
    (Reduced.prod S.val fun p => Reduced.prod (β p) fun x => Reduced.euler p x s))

end cancel

open cancel in
theorem s_cancel : St_cancel := fun S β β' μ μ' N N' ε ε' hβ hμ hN hN' hε e => by
  simp only [Multiset.mem_add, or_imp, forall_and] at hβ hμ
  obtain ⟨⟨z1, z2⟩, b1, b2⟩ := hβ
  have u := U_ne b1 hμ.1
  have u' := U_ne b2 hμ.2
  have hε' : ε' ≠ 0 := fun z => mul_ne_zero (mul_ne_zero (mul_ne_zero hε (G.pow_ne hN _)) (u (1 / 2) (by simp))) (st_ne u' (1 / 2) (by norm_num)) ((e _).trans (by simp [z]))
  have D {N : ℝ} {ε : ℂ} {β μ} (hN : 0 < N) (hε : ε ≠ 0) (u : ∀ s : ℂ, 0 < s.re → U S β μ s ≠ 0) :
      Differentiable ℂ (fun s => ε * (N : ℂ) ^ (1 / 2 - s) * st (U S β μ) s) ∧ ∀ s : ℂ, s.re < 1 → ∀ z : ℂ, z.re = s.re → ε * (N : ℂ) ^ (1 / 2 - z) * st (U S β μ) z ≠ 0 :=
    ⟨(((differentiable_id.const_sub _).const_cpow (.inl (ofReal_ne_zero.2 hN.ne'))).const_mul _).mul (st_diff (U_diff S β μ)),
      fun s hs z hz => mul_ne_zero (mul_ne_zero hε (G.pow_ne hN _)) (st_ne u z (hz ▸ hs))⟩
  obtain ⟨d, n⟩ := D hN hε u'
  obtain ⟨d', n'⟩ := D hN' hε' u
  have E : (fun s => ε * (N : ℂ) ^ (1 / 2 - s) * st (U S β' μ') s * U S β μ s) = fun s => ε' * (N' : ℂ) ^ (1 / 2 - s) * st (U S β μ) s * U S β' μ' s :=
    funext fun s => by simp only [st]; linear_combination e s
  have eβ : ∀ p ∈ S, β p = β' p := fun p hp => Multiset.ext.2 fun z => by
    by_cases h : z ≠ 0 ∧ ‖z‖ ≤ 1
    · have l : 0 < Real.log p := Real.log_pos (by exact_mod_cast p.2.one_lt)
      have hs : (log z / Real.log p).re < 1 := by
        rw [div_ofReal_re, log_re, div_lt_iff₀ l]
        linarith [Real.log_nonpos (norm_nonneg z) h.2]
      obtain ⟨m, h1, h2⟩ := ((ord_far (β := β) (μ := μ) d (n _ hs) hp).and (ord_far (β := β') (μ := μ') d' (n' _ hs) hp)).exists
      have := ord_uniq (E ▸ h1) h2
      rwa [Nat.cast_inj, cpow_eq_exp p.2, mul_div_cancel₀ _ (ofReal_ne_zero.2 l.ne'), exp_log h.1] at this
    · rw [Multiset.count_eq_zero.2 fun x => h ⟨z1 p hp z x, b1 p hp z x⟩, Multiset.count_eq_zero.2 fun x => h ⟨z2 p hp z x, b2 p hp z x⟩]
  have o (s : ℂ) : (μ.map (gammaOrder s)).sum = (μ'.map (gammaOrder s)).sum := by
    rcases lt_or_ge s.re 1 with hs | hs
    · exact neg_injective ((red d (n s hs)).unique (red d' (n' s hs)) fun z _ => congrFun E z)
    · rw [Multiset.map_congr rfl fun m hm => gammaOrder_eq_zero (hμ.1 m hm) (one_pos.trans_le hs),
        Multiset.map_congr rfl fun m hm => gammaOrder_eq_zero (hμ.2 m hm) (one_pos.trans_le hs)]
      simp
  obtain rfl : μ = μ' := Multiset.ext.2 fun z => by
    have := o (-z + 2)
    simp only [funext (gammaOrder_add_two (-z)), Multiset.sum_map_add, o, neg_inj, sum_ite, add_right_inj, Nat.cast_inj] at this
    exact this
  have eU : U S β' μ = U S β μ := funext fun s => congrArg _ (Finset.prod_congr rfl fun p hp => by rw [eβ p hp])
  have c (s : ℂ) (h0 : 0 < s.re) (h1 : s.re < 1) := mul_right_cancel₀ (u s h0) (mul_right_cancel₀ (st_ne u s h1) (eU ▸ e s))
  obtain rfl : ε = ε' := by simpa using c (1 / 2) (by simp) (by norm_num)
  have := congrArg norm (mul_left_cancel₀ hε (c (1 / 4) (by simp) (by norm_num)))
  rw [norm_cpow_eq_rpow_re_of_pos hN, norm_cpow_eq_rpow_re_of_pos hN', Real.rpow_left_inj hN.le hN'.le (by norm_num)] at this
  exact ⟨eβ, rfl, this, rfl⟩

end GeneralLinearForms.EpsilonFactors₂
