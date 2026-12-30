import Gln.AbelianVarieties.MumfordTate.TateForms.PadicHodgeTheory.HodgeTate.CoefficientBound
import Gln.AbelianVarieties.MumfordTate.TateForms.PadicHodgeTheory.HodgeTate.GaussNorm

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

variable {K : IntermediateField ℚ ℂ} {ι : Type} [Fintype ι] {X : GalRep K n} {p : ℕ} [Fact p.Prime]

theorem duplication_deriv_eq_quartic_sum {θ : ι → ℂ → ℂ} {γ : ℂ → ℂ} (hθ : ∀ i, Differentiable ℂ (θ i))
    (hγ : Differentiable ℂ γ) {B : ι → ι → ι → ι → ι → ι → ℂ}
    (fe : ∀ i j u u', θ i (u + u') * θ j (u - u')
      = ∑ q, ∑ r, ∑ s, ∑ t, B i j q r s t * (θ q u * θ r u * (θ s u' * θ t u')))
    {f : ι → ℂ → ℂ} (hf : ∀ i z, f i z = θ i z * γ z) (i) (z : ℂ) : ∃ d : ℂ, ∀ j,
      d * θ j 0 + γ z ^ 4 * θ i (z + z) * deriv (θ j) 0 = ∑ q, ∑ r, ∑ s, ∑ t,
        (B i j q r s t + B i j r q s t) * (deriv (f q) z * f r z * f s z * f t z) := by
  have hfd : ∀ i, Differentiable ℂ (f i) := fun i => by
    rw [show f i = fun z => θ i z * γ z from funext (hf i)]
    exact (hθ i).mul hγ
  let G : ℂ → ℂ := fun u => γ u ^ 2 * γ z ^ 2 * θ i (u + z)
  have hG : Differentiable ℂ G :=
    ((hγ.pow 2).mul_const _).mul ((hθ i).comp (differentiable_id.add_const z))
  refine ⟨deriv G z, fun j => ?_⟩
  have h1 : HasDerivAt (fun u => θ j (u - z)) (deriv (θ j) 0) z := by
    have := ((hθ j) (z - z)).hasDerivAt.comp_sub_const z z
    simpa using this
  have h2 := (hG z).hasDerivAt.fun_mul h1
  have h3 : HasDerivAt (fun u => ∑ q, ∑ r, ∑ s, ∑ t, B i j q r s t * (f q u * f r u * (f s z * f t z)))
      (∑ q, ∑ r, ∑ s, ∑ t, B i j q r s t *
        ((deriv (f q) z * f r z + f q z * deriv (f r) z) * (f s z * f t z))) z :=
    HasDerivAt.fun_sum fun q _ => HasDerivAt.fun_sum fun r _ => HasDerivAt.fun_sum fun s _ =>
      HasDerivAt.fun_sum fun t _ =>
        (((hfd q z).hasDerivAt.fun_mul (hfd r z).hasDerivAt).mul_const _).const_mul _
  have e : (fun u => G u * θ j (u - z)) =
      fun u => ∑ q, ∑ r, ∑ s, ∑ t, B i j q r s t * (f q u * f r u * (f s z * f t z)) := by
    funext u
    simp only [G]
    rw [mul_assoc, fe]
    simp only [Finset.mul_sum, hf]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ =>
      Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by ring
  rw [e] at h2
  have h4 := h2.unique h3
  rw [sub_self] at h4
  have h5 : G z = γ z ^ 4 * θ i (z + z) := by simp only [G]; ring
  rw [← h5, h4]
  simp only [add_mul, mul_add, Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ =>
      Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ =>
      Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by ring

theorem wronskian_mul_pow_four_eq_quartic_sum {θ : ι → ℂ → ℂ} (hθ : ∀ i, Differentiable ℂ (θ i))
    {B : ι → ι → ι → ι → ι → ι → ℂ} {Nu : ι → ι → ℂ}
    (fe : ∀ i j u u', θ i (u + u') * θ j (u - u')
      = ∑ q, ∑ r, ∑ s, ∑ t, B i j q r s t * (θ q u * θ r u * (θ s u' * θ t u')))
    (null : ∀ l z, θ l z ^ 4 = ∑ i, Nu l i * θ i (z + z)) (j k : ι) :
    ∃ c : ι → ι → ι → ι → ι → ℂ, ∀ (γ : ℂ → ℂ) (f : ι → ℂ → ℂ), Differentiable ℂ γ →
      (∀ i z, f i z = θ i z * γ z) → ∀ l z,
      (deriv (θ j) 0 * θ k 0 - θ j 0 * deriv (θ k) 0) * f l z ^ 4 = ∑ q, ∑ r, ∑ s, ∑ t,
        c l q r s t * (deriv (f q) z * f r z * f s z * f t z) := by
  refine ⟨fun l q r s t => ∑ i, Nu l i * (θ k 0 * (B i j q r s t + B i j r q s t)
    - θ j 0 * (B i k q r s t + B i k r q s t)), fun γ f hγ hf l z => ?_⟩
  have key : ∀ i, (deriv (θ j) 0 * θ k 0 - θ j 0 * deriv (θ k) 0) * (Nu l i * θ i (z + z) * γ z ^ 4)
      = ∑ q, ∑ r, ∑ s, ∑ t, Nu l i * (θ k 0 * (B i j q r s t + B i j r q s t)
        - θ j 0 * (B i k q r s t + B i k r q s t)) * (deriv (f q) z * f r z * f s z * f t z) := by
    intro i
    obtain ⟨d, hd⟩ := duplication_deriv_eq_quartic_sum hθ hγ fe hf i z
    have : (deriv (θ j) 0 * θ k 0 - θ j 0 * deriv (θ k) 0) * (Nu l i * θ i (z + z) * γ z ^ 4)
        = Nu l i * θ k 0 * (d * θ j 0 + γ z ^ 4 * θ i (z + z) * deriv (θ j) 0)
          - Nu l i * θ j 0 * (d * θ k 0 + γ z ^ 4 * θ i (z + z) * deriv (θ k) 0) := by ring
    rw [this, hd, hd]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ =>
      Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by ring
  rw [hf l z, mul_pow, null, Finset.sum_mul, Finset.mul_sum]
  simp only [key, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm]

theorem taylorCoeff_sum_comp_mul {α : Type} (s : Finset α) (c : α → ℂ) {F : α → ℂ → ℂ}
    (hF : ∀ m, Differentiable ℂ (F m)) (N : ℂ) (a : ℕ) :
    co (fun z => ∑ m ∈ s, c m * F m (N * z)) a = ∑ m ∈ s, c m * (N ^ a * co (F m) a) := by
  unfold co
  rw [iteratedDeriv_fun_sum (f := fun m z => c m * F m (N * z)), Finset.sum_div]
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [iteratedDeriv_const_mul_field (c m) fun z => F m (N * z),
      iteratedDeriv_comp_const_mul (hF m).contDiff]
    simp only [mul_zero]
    ring
  · intro m _
    have : Differentiable ℂ fun z => c m * F m (N * z) :=
      ((hF m).comp (differentiable_id.const_mul N)).const_mul _
    exact this.contDiff.contDiffAt

theorem ThetaSystem₂.Lin.onto {T : ThetaSystem₂ X g ι} {κ : ℂ ≃+* ℂ_[p]} {t C} (h : T.Lin κ t C) (sp : Spans T.o T.Y)
    (im : T.Imm) {b : Fin g → ℂ} (hb : b ᵥ* t = 0) : b = 0 := by
  obtain ⟨A, hA, hco⟩ := h.co_le hb
  obtain ⟨k, hk⟩ := T.nz 0
  have hY : ∀ i x, Differentiable ℂ (T.Y i x) := fun i x w =>
    (T.an i (x, w) trivial).differentiableAt.comp w
      ((differentiableAt_const x).prodMk differentiableAt_id)
  have hl : ∀ i x, Differentiable ℂ fun s : ℂ => T.Y i x (s • b) := fun i x =>
    (hY i x).comp (differentiable_id.smul_const b)
  let θ : ι → ℂ → ℂ := fun i s => T.Y i 0 (s • b)
  have hθ : ∀ i, Differentiable ℂ (θ i) := fun i => hl i 0
  have h0 : ∀ i, θ i 0 = T.Y i 0 0 := fun i => by simp [θ]
  have hd : ∀ i, deriv (θ i) 0 = fderiv ℂ (T.Y i 0) 0 b := fun i => by
    have h1 : HasDerivAt (fun s : ℂ => s • b) b 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).smul_const b
    have h2 := (hY i 0 ((0 : ℂ) • b)).hasFDerivAt.comp_hasDerivAt (0 : ℂ) h1
    rw [zero_smul] at h2
    exact h2.deriv
  let v : AbsoluteValue ℂ ℝ :=
    { toFun := fun x => ‖κ x‖
      map_mul' := fun x y => by simp
      nonneg' := fun x => norm_nonneg _
      eq_zero' := fun x => by simp
      add_le' := fun x y => by simpa using norm_add_le (κ x) (κ y) }
  have hv : ∀ x, v x = ‖κ x‖ := fun _ => rfl
  have hna : IsNonarchimedean v := fun x y => by
    simp only [hv, map_add]
    exact IsUltrametricDist.norm_add_le_max _ _
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hvp : v p = (p : ℝ)⁻¹ := by
    rw [hv, map_natCast, ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_p]
  refine im b (deriv (θ k) 0 / θ k 0) fun j => ?_
  obtain ⟨c, hc⟩ := wronskian_mul_pow_four_eq_quartic_sum (B := fun i j q r s t => T.B i j q r s t)
    (Nu := fun l i => T.Nu l i) hθ (fun i j u u' => by
      simpa [θ, add_smul, sub_smul] using T.fe i j 0 0 (u • b) (u' • b))
    (fun l z => by simpa [θ, add_smul] using T.null l 0 (z • b)) j k
  obtain ⟨A', hA'⟩ := (Set.finite_range fun x : ι × ι × ι × ι × ι =>
    v (c x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)).bddAbove
  have main : ∀ ν : ℕ, v (deriv (θ j) 0 * θ k 0 - θ j 0 * deriv (θ k) 0) * (p ^ ν / (2 * A)) ≤ A' := by
    intro ν
    have hN : p ^ ν ≠ 0 := pow_ne_zero _ hp.ne_zero
    choose M s e hM he using fun i => sp (p ^ ν) i k hN
    have hγ : Differentiable ℂ fun z => θ k z ^ ((p ^ ν) ^ 2 - 1) := (hθ k).pow _
    refine gauss_le_entire (f := fun i z => θ i z * θ k z ^ ((p ^ ν) ^ 2 - 1))
      (M := ∑ i, ∑ m ∈ s i, v (e i m) * A) hna (fun i => (hθ i).mul hγ) (by positivity)
      (fun i a => ?_) ⟨k, by simp [h0, hk]⟩ (fun l q r s t => hA' ⟨(l, q, r, s, t), rfl⟩)
      (hc _ _ hγ fun _ _ => rfl)
    have e1 : (fun z => θ i z * θ k z ^ ((p ^ ν) ^ 2 - 1)) = fun z => ∑ m ∈ s i,
        e i m * (fun s : ℂ => T.Y T.o (rq (M i) m) (s • b)) (((p ^ ν : ℕ) : ℂ) * z) := by
      funext z
      simp only [θ, he, mul_smul]
    rw [e1, taylorCoeff_sum_comp_mul (s i) (e i) (F := fun m s => T.Y T.o (rq (M i) m) (s • b)) fun m => hl _ _]
    refine le_trans ?_ (Finset.single_le_sum (f := fun i => ∑ m ∈ s i, v (e i m) * A)
      (fun i _ => Finset.sum_nonneg fun m _ => mul_nonneg (v.nonneg _) (by linarith))
      (Finset.mem_univ i))
    refine (mul_le_mul_of_nonneg_right (v.sum_le _ _) (by positivity)).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun m _ => ?_
    rw [map_mul, map_mul, mul_assoc, Nat.cast_pow, map_pow, map_pow, hvp]
    refine mul_le_mul_of_nonneg_left ?_ (v.nonneg _)
    have h1 := hco (M i) m T.o a (hM i)
    rw [← hv] at h1
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity))
      (by positivity)).trans (le_of_eq ?_)
    have h2 : ((p : ℝ)⁻¹ ^ ν) * A * (2 * (p ^ ν / (2 * A))) = 1 := by
      rw [inv_pow]
      field_simp
    calc _ = (((p : ℝ)⁻¹ ^ ν) * A * (2 * (p ^ ν / (2 * A)))) ^ a * A := by
          generalize (p : ℝ)⁻¹ ^ ν = x
          generalize 2 * ((p : ℝ) ^ ν / (2 * A)) = y
          ring
      _ = A := by rw [h2, one_pow, one_mul]
  have hw : deriv (θ j) 0 * θ k 0 - θ j 0 * deriv (θ k) 0 = 0 := by
    by_contra hne
    have hpos := v.pos hne
    obtain ⟨ν, hν⟩ := pow_unbounded_of_one_lt
      (A' * (2 * A) / v (deriv (θ j) 0 * θ k 0 - θ j 0 * deriv (θ k) 0)) hp1
    have h1 := main ν
    rw [div_lt_iff₀ hpos] at hν
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at h1
    linarith
  rw [← hd, ← h0]
  rw [← h0] at hk
  field_simp
  linear_combination hw

end MumfordTateTateForms
