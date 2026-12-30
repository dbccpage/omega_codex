import Gln.AbelianVarieties.MumfordTate.TateForms.PadicHodgeTheory.HodgeTate.Defs
import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaSystems.TaylorSize

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

variable {K : IntermediateField ℚ ℂ} {ι : Type} [Fintype ι] {X : GalRep K n} {p : ℕ} [Fact p.Prime]

theorem padicComplex_norm_map_sum_le {L : Type} (s : Finset L) {f : L → ℂ} (κ : ℂ ≃+* ℂ_[p]) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ l ∈ s, ‖κ (f l)‖ ≤ B) : ‖κ (∑ l ∈ s, f l)‖ ≤ B := by
  rw [map_sum]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hB h

theorem padic_norm_iteratedDeriv_le_of_ode {V L : Type} [Fintype L] (κ : ℂ ≃+* ℂ_[p]) {w : V → ℂ → ℂ} {c : V → L → ℂ}
    {α β : V → L → V} {A : ℝ} (hA : 1 ≤ A) (an : ∀ i, AnalyticAt ℂ (w i) 0)
    (h : ∀ i, ∀ᶠ s in nhds (0 : ℂ), deriv (w i) s = ∑ l, c i l * (w (α i l) s * w (β i l) s))
    (hc : ∀ i l, ‖κ (c i l)‖ ≤ A) (h0 : ∀ i, ‖κ (w i 0)‖ ≤ A) (j : ℕ) (i : V) :
    ‖κ (iteratedDeriv j (w i) 0)‖ ≤ A ^ (2 * j + 1) := by
  have A0 : 0 ≤ A := by linarith
  induction j using Nat.strong_induction_on generalizing i with
  | _ j ih =>
    cases j with
    | zero => simpa using h0 i
    | succ j =>
      have hw : ∀ q, ContDiffAt ℂ (j : ℕ) (w q) 0 := fun q => (an q).contDiffAt
      have he := (Filter.EventuallyEq.iteratedDeriv
        (f₂ := fun s => ∑ l, c i l * (w (α i l) s * w (β i l) s)) (h i) j).eq_of_nhds
      rw [iteratedDeriv_succ', he, iteratedDeriv_fun_sum (fun l _ =>
        contDiffAt_const.mul ((hw _).mul (hw _)))]
      refine padicComplex_norm_map_sum_le _ κ (by positivity) fun l _ => ?_
      rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_mul (hw _) (hw _), map_mul, norm_mul,
        show 2 * (j + 1) + 1 = (2 * j + 2) + 1 by ring, pow_succ']
      refine mul_le_mul (hc i l) (padicComplex_norm_map_sum_le _ κ (by positivity) fun k hk => ?_) (norm_nonneg _) A0
      have hk' := Finset.mem_range.mp hk
      rw [map_mul, map_mul, norm_mul, norm_mul, map_natCast]
      have h1 := IsUltrametricDist.norm_natCast_le_one ℂ_[p] (j.choose k)
      calc _ ≤ 1 * A ^ (2 * k + 1) * A ^ (2 * (j - k) + 1) := by
            gcongr
            · exact ih k (by omega) _
            · exact ih (j - k) (by omega) _
        _ = _ := by rw [one_mul, ← pow_add]; congr 1; omega

theorem iteratedDeriv_two_mul_add_sub {f : ℂ → ℂ} (hf : Differentiable ℂ f) (s : ℂ) :
    iteratedDeriv 2 (fun e => f (s + e) * f (s - e)) 0
      = 2 * (deriv (deriv f) s * f s - deriv f s * deriv f s) := by
  have a : ∀ {F : ℂ → ℂ}, Differentiable ℂ F → ∀ e,
      HasDerivAt (fun e => F (s + e)) (deriv F (s + e)) e := fun hF e =>
    (hF (s + e)).hasDerivAt.comp_const_add s e
  have b : ∀ {F : ℂ → ℂ}, Differentiable ℂ F → ∀ e,
      HasDerivAt (fun e => F (s - e)) (-deriv F (s - e)) e := fun hF e =>
    (hF (s - e)).hasDerivAt.comp_const_sub s e
  have h1 : deriv (fun e => f (s + e) * f (s - e))
      = fun e => deriv f (s + e) * f (s - e) - f (s + e) * deriv f (s - e) := by
    funext e
    rw [((a hf e).fun_mul (b hf e)).deriv]; ring
  rw [iteratedDeriv_succ, iteratedDeriv_one, h1,
    (((a hf.deriv 0).fun_mul (b hf 0)).fun_sub ((a hf 0).fun_mul (b hf.deriv 0))).deriv]
  simp only [add_zero, sub_zero]; ring

theorem inv_norm_factorial_le_pow (a : ℕ) : ‖((a.factorial : ℕ) : ℂ_[p])‖⁻¹ ≤ (p : ℝ) ^ a := by
  have hp : p.Prime := Fact.out
  have e : ‖((a.factorial : ℕ) : ℂ_[p])‖ = ‖((a.factorial : ℕ) : ℚ_[p])‖ := by
    rw [← PadicAlgCl.norm_extends, ← PadicComplex.norm_extends]; simp
  have h0 : ((a.factorial : ℕ) : ℚ_[p]) ≠ 0 := by exact_mod_cast a.factorial_ne_zero
  rw [e, Padic.norm_eq_zpow_neg_valuation h0, Padic.valuation_natCast, _root_.zpow_neg, inv_inv,
    zpow_natCast]
  exact pow_le_pow_right₀ (by exact_mod_cast hp.one_le) (padicValNat_factorial_le p a)

theorem differentiable_thetaSystem_on_line (T : ThetaSystem₂ X g ι) (b : Fin g → ℂ) (x i) :
    Differentiable ℂ fun s : ℂ => T.Y i x (s • b) := fun s =>
  (hasDerivAt_ray_sum_partialDeriv (differentiable_of_analyticOnNhd_univ (analyticOnNhd_thetaSystem T i x)) b s).differentiableAt

theorem exists_quadratic_differential_system (T : ThetaSystem₂ X g ι) (b : Fin g → ℂ) :
    ∃ (W : ι → ι → ι × ι → ℂ) (H : ι → ι × ι → ℂ), ∀ x (f : ι → ℂ → ℂ),
      (f = fun i s => T.Y i x (s • b)) → ∀ j s,
      (∀ i, deriv (f i) s * f j s - f i s * deriv (f j) s = ∑ l, W i j l * (f l.1 s * f l.2 s)) ∧
      deriv (deriv (f j)) s * f j s - deriv (f j) s * deriv (f j) s
        = ∑ l, H j l * (f l.1 s * f l.2 s) := by
  let G : ι → ι × ι → ℂ → ℂ := fun j l e =>
    ∑ r, ∑ u, (T.B j j l.1 l.2 r u : ℂ) * (T.Y r 0 (e • b) * T.Y u 0 (e • b))
  have hG : ∀ j l, ContDiffAt ℂ (2 : ℕ) (G j l) 0 := fun j l =>
    ContDiffAt.sum fun r _ => ContDiffAt.sum fun u _ => contDiffAt_const.mul
      (((differentiable_thetaSystem_on_line T b 0 r).contDiff.contDiffAt).mul (differentiable_thetaSystem_on_line T b 0 u).contDiff.contDiffAt)
  refine ⟨fun i j l => ∑ k, b k * T.W k i j l.1 l.2, fun j l => iteratedDeriv 2 (G j l) 0 / 2,
    fun x f hf j s => ⟨fun i => ?_, ?_⟩⟩
  · subst hf
    rw [(hasDerivAt_ray_sum_partialDeriv (differentiable_of_analyticOnNhd_univ (analyticOnNhd_thetaSystem T i x)) b s).deriv,
      (hasDerivAt_ray_sum_partialDeriv (differentiable_of_analyticOnNhd_univ (analyticOnNhd_thetaSystem T j x)) b s).deriv, Finset.sum_mul, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    have := T.wr k i j x (s • b)
    rw [← Fintype.sum_prod_type'] at this
    simp only [mul_assoc (b k)]
    rw [← Finset.mul_sum, ← this]; ring
  · have h2 := iteratedDeriv_two_mul_add_sub (f := f j) (by subst hf; exact differentiable_thetaSystem_on_line T b x j) s
    have e : (fun e => f j (s + e) * f j (s - e)) = fun e => ∑ l, f l.1 s * f l.2 s * G j l e := by
      funext e
      subst hf
      have := T.fe j j x 0 (s • b) (e • b)
      rw [add_zero, sub_zero, ← add_smul, ← sub_smul, ← Fintype.sum_prod_type'] at this
      refine this.trans (Finset.sum_congr rfl fun l _ => ?_)
      simp only [G, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun u _ => by ring
    rw [e, iteratedDeriv_fun_sum (fun l _ => contDiffAt_const.mul (hG j l))] at h2
    simp only [iteratedDeriv_const_mul_field] at h2
    apply mul_left_cancel₀ (two_ne_zero' ℂ)
    rw [← h2, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring

theorem padic_norm_iteratedDeriv_le_pow (κ : ℂ ≃+* ℂ_[p]) {f : ι → ℂ → ℂ} (hf : ∀ i, Differentiable ℂ (f i)) {j : ι}
    {W : ι → ι × ι → ℂ} {H : ι × ι → ℂ} {A : ℝ} (hA : 1 ≤ A) (h0 : f j 0 ≠ 0)
    (hW : ∀ s i, deriv (f i) s * f j s - f i s * deriv (f j) s = ∑ l, W i l * (f l.1 s * f l.2 s))
    (hH : ∀ s, deriv (deriv (f j)) s * f j s - deriv (f j) s * deriv (f j) s
        = ∑ l, H l * (f l.1 s * f l.2 s))
    (bW : ∀ i l, ‖κ (W i l)‖ ≤ A) (bH : ∀ l, ‖κ (H l)‖ ≤ A) (b1 : ∀ i, ‖κ (f i 0)‖ ≤ A)
    (b2 : ∀ i, ‖κ (f i 0 / f j 0)‖ ≤ A) (b3 : ‖κ (deriv (f j) 0 / f j 0)‖ ≤ A) (a i) :
    ‖κ (iteratedDeriv a (f i) 0)‖ ≤ A ^ (2 * a + 1) := by
  let w : Option (ι ⊕ ι) → ℂ → ℂ := fun v => v.elim (fun s => deriv (f j) s / f j s)
    (Sum.elim (fun i s => f i s / f j s) f)
  let c : Option (ι ⊕ ι) → Option (ι × ι) → ℂ := fun v l => v.elim (l.elim 0 H)
    (Sum.elim (fun i => l.elim 0 (W i)) fun i => l.elim 1 (W i))
  let α : Option (ι ⊕ ι) → Option (ι × ι) → Option (ι ⊕ ι) := fun _ l =>
    l.elim none fun l => some (.inl l.1)
  let β : Option (ι ⊕ ι) → Option (ι × ι) → Option (ι ⊕ ι) := fun v l =>
    l.elim v fun l => v.elim (some (.inl l.2))
      (Sum.elim (fun _ => some (.inl l.2)) fun _ => some (.inr l.2))
  have ne : ∀ᶠ s in nhds (0 : ℂ), f j s ≠ 0 := (hf j).continuous.continuousAt.eventually_ne h0
  refine padic_norm_iteratedDeriv_le_of_ode κ (w := w) (c := c) (α := α) (β := β) hA ?_ ?_ ?_ ?_ a (some (.inr i))
  · rintro (_ | i | i)
    · exact ((hf j).deriv.analyticAt 0).fun_div ((hf j).analyticAt 0) h0
    · exact ((hf i).analyticAt 0).fun_div ((hf j).analyticAt 0) h0
    · exact (hf i).analyticAt 0
  · rintro (_ | i | i) <;> filter_upwards [ne] with s hs <;>
      simp only [w, c, α, β, Fintype.sum_option, Option.elim_none, Option.elim_some, Sum.elim_inl,
        Sum.elim_inr, zero_mul, zero_add, one_mul]
    · rw [deriv_fun_div ((hf j).deriv s) (hf j s) hs, hH, Finset.sum_div]
      exact Finset.sum_congr rfl fun l _ => by field_simp
    · rw [deriv_fun_div (hf i s) (hf j s) hs, hW, Finset.sum_div]
      exact Finset.sum_congr rfl fun l _ => by field_simp
    · have : ∑ l, W i l * (f l.1 s / f j s * f l.2 s) = (∑ l, W i l * (f l.1 s * f l.2 s)) / f j s := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun l _ => by field_simp
      rw [this, ← hW]; field_simp; ring
  · have z : (0 : ℝ) ≤ A := by linarith
    rintro (_ | i | i) (_ | l) <;> simp [c, z, hA, bW, bH]
  · rintro (_ | i | i)
    exacts [b3, b2 i, b1 i]

theorem ThetaSystem₂.Lin.co_le {T : ThetaSystem₂ X g ι} {κ : ℂ ≃+* ℂ_[p]} {t C} (h : T.Lin κ t C) {b : Fin g → ℂ}
    (hb : b ᵥ* t = 0) : ∃ A : ℝ, 1 ≤ A ∧ ∀ (N : ℕ) m i a, N ≠ 0 →
      ‖κ (co (fun s => T.Y i (rq N m) (s • b)) a)‖ ≤ A ^ (a + 1) := by
  obtain ⟨W, H, hs⟩ := exists_quadratic_differential_system T b
  obtain ⟨A₁, h₁⟩ := Finite.exists_le fun q : ι × ι × ι × ι => ‖κ (W q.1 q.2.1 q.2.2)‖
  obtain ⟨A₂, h₂⟩ := Finite.exists_le fun q : ι × ι × ι => ‖κ (H q.1 q.2)‖
  obtain ⟨A₃, h₃⟩ := Finite.exists_le fun k => ‖κ (b k)‖
  obtain ⟨A, hA⟩ := Finite.exists_le ![1, A₁, A₂, C, C * C, |A₃| * C * C]
  have a0 : 1 ≤ A := hA 0
  have p1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  refine ⟨A ^ 2 * p, one_le_mul_of_one_le_of_one_le (one_le_pow₀ a0) p1, fun N m i a hN => ?_⟩
  obtain ⟨⟨j, hj⟩, hi⟩ := h N m hN
  have C0 : 0 ≤ C := (norm_nonneg _).trans (hi j).1
  have pos : 0 < ‖κ (T.Y j (rq N m) 0)‖ := by
    rcases (norm_nonneg (κ (T.Y j (rq N m) 0))).eq_or_lt with e | e
    · rw [← e] at hj; norm_num at hj
    · exact e
  have dv : ∀ (y : ℂ) (B : ℝ), ‖κ y‖ ≤ B → ‖κ (y / T.Y j (rq N m) 0)‖ ≤ B * C := fun y B hy => by
    rw [map_div₀, norm_div, div_le_iff₀ pos, mul_assoc]
    exact hy.trans (le_mul_of_one_le_right ((norm_nonneg _).trans hy) hj)
  have key := padic_norm_iteratedDeriv_le_pow κ (f := fun i s => T.Y i (rq N m) (s • b)) (differentiable_thetaSystem_on_line T b _) (j := j)
    (W := fun i => W i j) (H := H j) a0
    (by simpa using norm_pos_iff.1 pos) (fun s i => (hs _ _ rfl j s).1 i)
    (fun s => (hs _ _ rfl j s).2) (fun i l => (h₁ (i, j, l)).trans (hA 1))
    (fun l => (h₂ (j, l)).trans (hA 2)) (fun i => by
      simp only [zero_smul]; exact (hi i).1.trans (hA 3))
    (fun i => by simp only [zero_smul]; exact (dv _ _ (hi i).1).trans (hA 4)) (by
      rw [(hasDerivAt_ray_sum_partialDeriv (differentiable_of_analyticOnNhd_univ (analyticOnNhd_thetaSystem T j _)) b 0).deriv]
      simp only [zero_smul]
      refine (dv _ (|A₃| * C) ?_).trans (hA 5)
      have z : ∑ k, b k * (t *ᵥ rq N m) k = 0 := by
        have := dotProduct_mulVec b t (rq N m)
        rw [hb, zero_dotProduct] at this
        exact this
      have e : ∑ k, b k * pd k (T.Y j (rq N m)) 0 = ∑ k, b k *
          (pd k (T.Y j (rq N m)) 0 - (t *ᵥ rq N m) k * T.Y j (rq N m) 0) := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul, z, zero_mul,
          sub_zero]
      rw [e]
      refine padicComplex_norm_map_sum_le _ κ (by positivity) fun k _ => ?_
      rw [map_mul, norm_mul]
      exact mul_le_mul ((h₃ k).trans (le_abs_self _)) ((hi j).2 k) (norm_nonneg _) (abs_nonneg _))
    a i
  rw [co, map_div₀, norm_div, map_natCast, div_eq_mul_inv, mul_pow, ← pow_mul]
  exact mul_le_mul (key.trans (pow_le_pow_right₀ a0 (by omega)))
    ((inv_norm_factorial_le_pow a).trans (pow_le_pow_right₀ p1 (by omega))) (by positivity) (by positivity)

end MumfordTateTateForms
