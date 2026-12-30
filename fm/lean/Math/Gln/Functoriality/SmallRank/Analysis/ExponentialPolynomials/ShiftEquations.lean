import Gln.Functoriality.SmallRank.Analysis.ExponentialPolynomials.Statement
section

namespace CellEstimates.ExpPolynomialsAndLatticeHeights
open Complex MeasureTheory Set

lemma fourierCoeff_shift {T : ℝ} [Fact (0 < T)] (W : AddCircle T → ℂ) (t : AddCircle T) (j : ℤ) :
    fourierCoeff (fun z => W (z + t)) j = fourier j t * fourierCoeff W j := by
  unfold fourierCoeff
  have h := integral_add_right_eq_self (μ := (AddCircle.haarAddCircle : Measure (AddCircle T)))
    (fun z => fourier (-j) (z - t) • W z) t
  simp only [add_sub_cancel_right] at h
  rw [h, ← integral_const_mul]
  congr 1
  ext z
  have : fourier (-j) (z - t) = fourier j t * fourier (-j) z := by
    simp only [fourier_apply]
    rw [← Circle.coe_mul, ← AddCircle.toCircle_add]
    congr 2
    simp [smul_sub]; abel
  rw [this]; simp [mul_assoc]

lemma exp_inj {r : ℝ} (hr : Irrational r) :
    Function.Injective (fun j : ℤ => cexp (2 * Real.pi * I * j * r)) := by
  intro i j hij
  simp only [Complex.exp_eq_exp_iff_exists_int] at hij
  obtain ⟨m, hm⟩ := hij
  by_contra hne
  have h1 : ((i : ℂ) - j) * r = m := by
    have h2 : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    apply mul_left_cancel₀ h2
    linear_combination hm
  have h3 : ((i - j : ℤ) : ℝ) * r = m := by exact_mod_cast h1
  have h4 : Irrational (((i - j : ℤ) : ℝ) * r) := hr.intCast_mul (sub_ne_zero.mpr hne)
  exact h4.ne_int m h3

lemma per_base {T β : ℝ} (hT : 0 < T) (hirr : Irrational (β / T)) (Q : Polynomial ℂ) (hQ : Q ≠ 0)
    (γ : ℂ) (hγ : γ ≠ 0) :
    ∃ J : Finset ℤ, ∀ w : ℝ → ℂ, Continuous w → Function.Periodic w T →
      (∀ x, ∑ k ∈ Q.support, Q.coeff k * γ ^ k * w (x + k * β) = 0) →
      ∃ c : ℤ → ℂ, ∀ x : ℝ, w x = ∑ j ∈ J, c j * cexp (2 * Real.pi * I * j / T * x) := by
  haveI : Fact (0 < T) := ⟨hT⟩
  have hfin : {j : ℤ | Q.eval (γ * cexp (2 * Real.pi * I * j * (β / T : ℝ))) = 0}.Finite := by
    have hinj : Function.Injective
        (fun j : ℤ => γ * cexp (2 * Real.pi * I * j * (β / T : ℝ))) :=
      fun i j h => exp_inj hirr (mul_left_cancel₀ hγ h)
    exact (Polynomial.finite_setOf_isRoot hQ).preimage hinj.injOn
  refine ⟨hfin.toFinset, fun w hw hper hsum => ?_⟩
  let W : C(AddCircle T, ℂ) := ⟨hper.lift, continuous_coinduced_dom.mpr hw⟩
  have hW : ∀ x : ℝ, W (x : AddCircle T) = w x := fun x => hper.lift_coe x
  have key : ∀ j : ℤ, j ∉ hfin.toFinset → fourierCoeff W j = 0 := by
    intro j hj
    have h0 : (∑ k ∈ Q.support, fun z : AddCircle T =>
        (Q.coeff k * γ ^ k) * W (z + ((k * β : ℝ) : AddCircle T))) = 0 := by
      ext z
      induction z using QuotientAddGroup.induction_on with
      | H x =>
        simp only [Finset.sum_apply, Pi.zero_apply]
        rw [← hsum x]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← hW]; rfl
    have h1 := congrArg (fun f => fourierCoeff f j) h0
    rw [fourierCoeff.sum] at h1
    · simp only [Finset.sum_apply, fourierCoeff.const_mul, fourierCoeff_shift] at h1
      have h2 : Q.eval (γ * cexp (2 * Real.pi * I * j * (β / T : ℝ))) * fourierCoeff W j = 0 := by
        rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.sum_mul]
        have h3 : fourierCoeff (0 : AddCircle T → ℂ) j = 0 := by simp [fourierCoeff]
        rw [← h3, ← h1]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [fourier_coe_apply, mul_pow, ← Complex.exp_nat_mul]
        have : (k : ℂ) * (2 * Real.pi * I * j * (β / T : ℝ)) =
            2 * Real.pi * I * j * ((k * β : ℝ) : ℂ) / T := by push_cast; ring
        rw [this]; ring
      rcases mul_eq_zero.mp h2 with h | h
      · exact absurd (by simpa using h) hj
      · exact h
    · intro k _
      apply Continuous.integrable_of_hasCompactSupport
      · fun_prop
      · exact HasCompactSupport.of_compactSpace _
  have hs : Summable (fourierCoeff W) := summable_of_ne_finset_zero key
  refine ⟨fourierCoeff W, fun x => ?_⟩
  have h1 := has_pointwise_sum_fourier_series_of_summable hs (x : AddCircle T)
  have h2 : HasSum (fun i => fourierCoeff W i • fourier i (x : AddCircle T))
      (∑ j ∈ hfin.toFinset, fourierCoeff W j • fourier j (x : AddCircle T)) :=
    hasSum_sum_of_ne_finset_zero fun j hj => by rw [key j hj, zero_smul]
  rw [← hW, h1.unique h2]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [fourier_coe_apply, smul_eq_mul]
  congr 2; ring

lemma lin_base {α β : ℝ} (hirr : Irrational (α / β)) (a : ℂ) (Q : Polynomial ℂ) (hQ : Q ≠ 0) :
    ∃ Z : Finset ℂ, ∀ υ : ℝ → ℂ, Continuous υ → (∀ x, υ (x + α) = a * υ x) →
      polyShift Q β υ = 0 →
      υ ∈ Submodule.span ℂ ((fun z : ℂ => fun x : ℝ => cexp (z * x)) '' Z) := by
  classical
  by_cases ha : a = 0
  · refine ⟨∅, fun υ _ h _ => ?_⟩
    have : υ = 0 := by
      ext x; have := h (x - α); simpa [ha] using this
    rw [this]; exact Submodule.zero_mem _
  have hα : α ≠ 0 := by rintro rfl; simp at hirr
  have hαc : (α : ℂ) ≠ 0 := by exact_mod_cast hα
  set z₀ : ℂ := Complex.log a / α
  have hz : cexp (z₀ * α) = a := by
    simp only [z₀]; rw [div_mul_cancel₀ _ hαc, Complex.exp_log ha]
  have hirr' : Irrational (β / |α|) := by
    have h1 : Irrational (β / α) := by rw [← inv_div]; exact hirr.inv
    rcases abs_choice α with h | h <;> rw [h]
    · exact h1
    · rw [div_neg]; exact h1.neg
  obtain ⟨J, hJ⟩ := per_base (abs_pos.mpr hα) hirr' Q hQ (cexp (z₀ * β)) (Complex.exp_ne_zero _)
  refine ⟨J.image (fun j : ℤ => z₀ + 2 * Real.pi * I * j / (|α| : ℝ)), fun υ hc h hQυ => ?_⟩
  have hper : Function.Periodic (fun x : ℝ => cexp (-(z₀ * x)) * υ x) α := by
    intro x
    simp only [h x]
    rw [← hz, ← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hper' : Function.Periodic (fun x : ℝ => cexp (-(z₀ * x)) * υ x) |α| := by
    rcases abs_choice α with h | h <;> rw [h]
    · exact hper
    · exact hper.neg
  obtain ⟨c, hcx⟩ := hJ _ (by fun_prop) hper' (by
    intro x
    have h1 := congrFun hQυ x
    simp only [polyShift, smul_eq_mul, Pi.zero_apply] at h1
    have h2 := congrArg (fun y => cexp (-(z₀ * x)) * y) h1
    simp only [mul_zero, Finset.mul_sum] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Complex.exp_nat_mul]
    have : cexp (-(z₀ * x)) = cexp (k * (z₀ * β)) * cexp (-(z₀ * ((x + k * β : ℝ) : ℂ))) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [this]; ring)
  have : υ = ∑ j ∈ J, c j • fun x : ℝ => cexp ((z₀ + 2 * Real.pi * I * j / (|α| : ℝ)) * x) := by
    ext x
    have h1 : υ x = cexp (z₀ * x) * (cexp (-(z₀ * x)) * υ x) := by
      rw [← mul_assoc, ← Complex.exp_add]; simp
    rw [h1, hcx x, Finset.mul_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [add_mul, Complex.exp_add]; ring
  rw [this]
  refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact ⟨_, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hj), rfl⟩

end CellEstimates.ExpPolynomialsAndLatticeHeights
end
section

namespace CellEstimates.ExpPolynomialsAndLatticeHeights
open Complex Set Polynomial

def tr (t : ℝ) : Module.End ℂ (ℝ → ℂ) where
  toFun f := fun x => f (x + t)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma tr_apply (t : ℝ) (f : ℝ → ℂ) (x : ℝ) : tr t f x = f (x + t) := rfl

lemma tr_comm (s t : ℝ) : Commute (tr s) (tr t) := by
  ext f x; simp only [Module.End.mul_apply, tr_apply]; congr 1; ring

lemma tr_pow (t : ℝ) (k : ℕ) : tr t ^ k = tr (k * t) := by
  induction k with
  | zero => ext f x; simp [tr_apply]
  | succ k ih =>
    rw [pow_succ, ih]; ext f x
    simp only [Module.End.mul_apply, tr_apply]; congr 1; push_cast; ring

lemma polyShift_eq (Q : ℂ[X]) (α : ℝ) (υ : ℝ → ℂ) : polyShift Q α υ = aeval (tr α) Q υ := by
  ext x
  rw [aeval_def, eval₂_eq_sum, Polynomial.sum_def]
  simp [polyShift, LinearMap.sum_apply, Finset.sum_apply, tr_pow, tr_apply,
    Module.algebraMap_end_apply]

lemma aeval_comm {A : Module.End ℂ (ℝ → ℂ)} {t : ℝ} (h : Commute A (tr t)) (Q : ℂ[X]) :
    Commute A (aeval (tr t) Q) := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add_right hq
  | monomial n a =>
    rw [aeval_monomial]
    exact (Algebra.commute_algebraMap_right a A).mul_right (h.pow_right n)

noncomputable def pe (z : ℂ) : ℂ[X] →ₗ[ℂ] (ℝ → ℂ) where
  toFun p := fun x => p.eval (x : ℂ) * cexp (z * x)
  map_add' p q := by ext x; simp [add_mul]
  map_smul' c p := by ext x; simp [mul_assoc]

lemma polyExp_apply (z : ℂ) (p : ℂ[X]) (x : ℝ) : pe z p x = p.eval (x : ℂ) * cexp (z * x) := rfl

lemma expPolynomial_X_pow (z : ℂ) (k : ℕ) : pe z (X ^ k) = fun x : ℝ => (x : ℂ) ^ k * cexp (z * x) := by
  ext x; simp [polyExp_apply]

lemma polyExp_mem_expPoly (z : ℂ) (p : ℂ[X]) : pe z p ∈ expPoly := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n a =>
    rw [← smul_X_eq_monomial, map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, z, expPolynomial_X_pow z n⟩)

lemma translate_polyExp (t : ℝ) (z : ℂ) (p : ℂ[X]) :
    tr t (pe z p) = pe z (cexp (z * t) • taylor (t : ℂ) p) := by
  ext x
  simp only [tr_apply, polyExp_apply, eval_smul, taylor_eval, smul_eq_mul]
  push_cast
  rw [mul_add, Complex.exp_add]; ring

lemma expPoly_cont {g : ℝ → ℂ} (hg : g ∈ expPoly) : Continuous g := by
  induction hg using Submodule.span_induction with
  | mem f hf => obtain ⟨k, z, rfl⟩ := hf; fun_prop
  | zero => exact continuous_const
  | add f g _ _ hf hg => exact hf.add hg
  | smul a f _ hf => exact hf.const_smul a

lemma aeval_translate_expPolynomial_eq_zero (t : ℝ) (z : ℂ) (N : ℕ) : ∀ p : ℂ[X], p.degree < N →
    aeval (tr t) ((X - C (cexp (z * t))) ^ N) (pe z p) = 0 := by
  induction N with
  | zero =>
    intro p hp
    have : p = 0 := by simpa using hp
    simp [this]
  | succ N ih =>
    intro p hp
    by_cases h0 : p = 0
    · simp [h0]
    rw [pow_succ, map_mul, Module.End.mul_apply]
    have h1 : aeval (tr t) (X - C (cexp (z * t))) (pe z p) =
        pe z (cexp (z * t) • (taylor (t : ℂ) p - p)) := by
      simp [translate_polyExp, smul_sub, Module.algebraMap_end_apply]
    rw [h1]
    apply ih
    refine lt_of_le_of_lt (degree_smul_le _ _) ?_
    have h2 : (taylor (t : ℂ) p - p).degree < (taylor (t : ℂ) p).degree :=
      degree_sub_lt_left (degree_taylor _ _) (by simpa using h0) (leadingCoeff_taylor _ _)
    rw [degree_taylor] at h2
    have h3 : p.degree ≤ N := by
      rw [degree_eq_natDegree h0] at hp ⊢
      exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast hp)
    exact lt_of_lt_of_le h2 h3

lemma expPoly_killed (t : ℝ) {g : ℝ → ℂ} (hg : g ∈ expPoly) :
    ∃ R : ℂ[X], R ≠ 0 ∧ aeval (tr t) R g = 0 := by
  induction hg using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨k, z, rfl⟩ := hf
    refine ⟨_, pow_ne_zero (k + 1) (X_sub_C_ne_zero (cexp (z * t))), ?_⟩
    rw [← expPolynomial_X_pow]
    apply aeval_translate_expPolynomial_eq_zero
    rw [degree_X_pow]; exact_mod_cast Nat.lt_succ_self k
  | zero => exact ⟨1, one_ne_zero, by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨R, hR, h1⟩ := hf
    obtain ⟨S, hS, h2⟩ := hg
    refine ⟨R * S, mul_ne_zero hR hS, ?_⟩
    rw [map_add]
    nth_rewrite 1 [mul_comm R S]
    simp [map_mul, Module.End.mul_apply, h1, h2]
  | smul a f _ hf =>
    obtain ⟨R, hR, h1⟩ := hf
    exact ⟨R, hR, by simp [h1]⟩

lemma poly_surj (c a t : ℂ) (hc : c ≠ 0) (ht : t ≠ 0) (N : ℕ) : ∀ p : ℂ[X],
    (∀ m, N ≤ m → p.coeff m = 0) → ∃ r : ℂ[X], c • taylor t r - a • r = p := by
  induction N with
  | zero =>
    intro p hp
    exact ⟨0, by ext m; simp [hp m (Nat.zero_le m)]⟩
  | succ N ih =>
    intro p hp
    obtain ⟨r₀, h1, h2⟩ : ∃ r₀ : ℂ[X], (c • taylor t r₀ - a • r₀).coeff N ≠ 0 ∧
        ∀ m, N + 1 ≤ m → (c • taylor t r₀ - a • r₀).coeff m = 0 := by
      by_cases hca : c = a
      · refine ⟨X ^ (N + 1), ?_, fun m hm => ?_⟩
        · simp only [taylor_X_pow, coeff_sub, coeff_smul, coeff_X_add_C_pow, coeff_X_pow]
          have : ((N : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
          simp [hc, ht, this]
        · simp only [taylor_X_pow, coeff_sub, coeff_smul, coeff_X_add_C_pow, coeff_X_pow]
          rcases hm.eq_or_lt with h | h
          · subst h; simp [hca]
          · simp [Nat.choose_eq_zero_of_lt h, h.ne']
      · refine ⟨X ^ N, ?_, fun m hm => ?_⟩
        · simp only [taylor_X_pow, coeff_sub, coeff_smul, coeff_X_add_C_pow, coeff_X_pow]
          simp [sub_ne_zero.mpr hca]
        · simp only [taylor_X_pow, coeff_sub, coeff_smul, coeff_X_add_C_pow, coeff_X_pow]
          have h : N < m := hm
          simp [Nat.choose_eq_zero_of_lt h, h.ne']
    set D := c • taylor t r₀ - a • r₀ with hD
    obtain ⟨r, hr⟩ := ih (p - (p.coeff N / D.coeff N) • D) (by
      intro m hm
      rcases hm.eq_or_lt with h | h
      · subst h; rw [coeff_sub, coeff_smul, smul_eq_mul, div_mul_cancel₀ _ h1, sub_self]
      · rw [coeff_sub, coeff_smul, hp m h, h2 m h]; simp)
    refine ⟨r + (p.coeff N / D.coeff N) • r₀, ?_⟩
    have : p = (c • taylor t r - a • r) + (p.coeff N / D.coeff N) • D := by rw [hr]; abel
    conv_rhs => rw [this]
    generalize p.coeff N / D.coeff N = κ
    rw [hD, map_add, map_smul]
    module

lemma expPoly_surj {t : ℝ} (ht : t ≠ 0) (a : ℂ) {g : ℝ → ℂ} (hg : g ∈ expPoly) :
    ∃ f ∈ expPoly, aeval (tr t) (X - C a) f = g := by
  induction hg using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨k, z, rfl⟩ := hf
    obtain ⟨r, hr⟩ := poly_surj (cexp (z * t)) a t (Complex.exp_ne_zero _) (by exact_mod_cast ht)
      (k + 1) (X ^ k) (fun m hm => by
        have : k < m := hm
        simp [coeff_X_pow, this.ne'])
    refine ⟨pe z r, polyExp_mem_expPoly _ _, ?_⟩
    rw [← expPolynomial_X_pow, ← hr]
    simp [translate_polyExp, Module.algebraMap_end_apply]
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨f', h1, h2⟩ := hf
    obtain ⟨g', h3, h4⟩ := hg
    exact ⟨f' + g', add_mem h1 h3, by rw [map_add, h2, h4]⟩
  | smul b f _ hf =>
    obtain ⟨f', h1, h2⟩ := hf
    exact ⟨b • f', Submodule.smul_mem _ _ h1, by rw [map_smul, h2]⟩

end CellEstimates.ExpPolynomialsAndLatticeHeights
end
section

namespace CellEstimates.ExpPolynomialsAndLatticeHeights
open Complex Set Polynomial

lemma aeval_cont (t : ℝ) (Q : ℂ[X]) {υ : ℝ → ℂ} (h : Continuous υ) :
    Continuous (aeval (tr t) Q υ) := by
  rw [← polyShift_eq]; unfold polyShift; fun_prop

noncomputable def sol (α β : ℝ) (Q Q' : ℂ[X]) : Submodule ℂ (ℝ → ℂ) where
  carrier := {υ | Continuous υ ∧ aeval (tr α) Q υ = 0 ∧ aeval (tr β) Q' υ = 0}
  add_mem' := fun ⟨h1, h2, h3⟩ ⟨h4, h5, h6⟩ => ⟨h1.add h4, by simp [h2, h5], by simp [h3, h6]⟩
  zero_mem' := ⟨continuous_const, by simp, by simp⟩
  smul_mem' := fun c _ ⟨h1, h2, h3⟩ => ⟨h1.const_smul c, by simp [h2], by simp [h3]⟩

lemma comm_kill {A B : Module.End ℂ (ℝ → ℂ)} (h : Commute A B) {υ : ℝ → ℂ} (h0 : A υ = 0) :
    A (B υ) = 0 := by
  rw [← Module.End.mul_apply, h.eq, Module.End.mul_apply, h0, map_zero]

lemma aeval_comm2 (s t : ℝ) (Q R : ℂ[X]) : Commute (aeval (tr s) Q) (aeval (tr t) R) :=
  aeval_comm (aeval_comm (tr_comm t s) Q).symm R

lemma sol_lin {α β : ℝ} (hirr : Irrational (α / β)) (a : ℂ) (Q' : ℂ[X]) (hQ : Q' ≠ 0) :
    FiniteDimensional ℂ (sol α β (X - C a) Q') ∧ sol α β (X - C a) Q' ≤ expPoly := by
  obtain ⟨Z, hZ⟩ := lin_base hirr a Q' hQ
  have hle : sol α β (X - C a) Q' ≤
      Submodule.span ℂ ((fun z : ℂ => fun x : ℝ => cexp (z * x)) '' Z) := by
    rintro υ ⟨h1, h2, h3⟩
    refine hZ υ h1 (fun x => ?_) (by rw [polyShift_eq]; exact h3)
    have := congrFun h2 x
    simp only [map_sub, aeval_X, aeval_C, LinearMap.sub_apply, Module.algebraMap_end_apply,
      Pi.sub_apply, tr_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    exact sub_eq_zero.mp this
  have : FiniteDimensional ℂ
      (Submodule.span ℂ ((fun z : ℂ => fun x : ℝ => cexp (z * x)) '' Z)) :=
    FiniteDimensional.span_of_finite ℂ (Z.finite_toSet.image _)
  refine ⟨Submodule.finiteDimensional_of_le hle, hle.trans (Submodule.span_mono ?_)⟩
  rintro _ ⟨z, _, rfl⟩
  exact ⟨0, z, by simp⟩

lemma sol_main {α β : ℝ} (hirr : Irrational (α / β)) (N : ℕ) : ∀ Q : ℂ[X], Q ≠ 0 →
    Q.natDegree = N → ∀ Q' : ℂ[X], Q' ≠ 0 →
    FiniteDimensional ℂ (sol α β Q Q') ∧ sol α β Q Q' ≤ expPoly := by
  have hα : α ≠ 0 := by rintro rfl; simp at hirr
  induction N with
  | zero =>
    intro Q hQ hd Q' _
    have : sol α β Q Q' = ⊥ := by
      rw [eq_bot_iff]
      rintro υ ⟨_, h2, _⟩
      rw [eq_C_of_natDegree_eq_zero hd] at h2 hQ
      simp only [aeval_C, Module.algebraMap_end_apply, smul_eq_zero] at h2
      rcases h2 with h | h
      · exact absurd (by rw [h]; simp) hQ
      · exact h
    rw [this]; exact ⟨inferInstance, bot_le⟩
  | succ N ih =>
    intro Q hQ hd Q' hQ'
    obtain ⟨a, ha⟩ := Complex.exists_root (f := Q) (natDegree_pos_iff_degree_pos.mp (by omega))
    obtain ⟨Q₁, rfl⟩ := dvd_iff_isRoot.mpr ha
    have hQ₁ : Q₁ ≠ 0 := right_ne_zero_of_mul hQ
    have hd₁ : Q₁.natDegree = N := by
      rw [natDegree_mul (X_sub_C_ne_zero a) hQ₁, natDegree_X_sub_C] at hd; omega
    obtain ⟨hf, hle⟩ := ih Q₁ hQ₁ hd₁ Q' hQ'
    have hmap : ∀ υ ∈ sol α β ((X - C a) * Q₁) Q', aeval (tr α) (X - C a) υ ∈ sol α β Q₁ Q' := by
      rintro υ ⟨h1, h2, h3⟩
      refine ⟨aeval_cont _ _ h1, ?_, comm_kill (aeval_comm2 _ _ _ _) h3⟩
      rwa [mul_comm, map_mul, Module.End.mul_apply] at h2
    constructor
    · have h1 := (sol_lin hirr a Q' hQ').1
      have hf' : (sol α β Q₁ Q').FG := Module.Finite.iff_fg.mp hf
      have h1' : (sol α β (X - C a) Q').FG := Module.Finite.iff_fg.mp h1
      refine Module.Finite.iff_fg.mpr ?_
      apply Submodule.fg_of_fg_map_of_fg_inf_ker (aeval (tr α) (X - C a))
      · apply hf'.of_le
        rintro _ ⟨υ, hυ, rfl⟩; exact hmap υ hυ
      · apply h1'.of_le
        rintro υ ⟨⟨h1, _, h3⟩, h2⟩; exact ⟨h1, h2, h3⟩
    · intro υ hυ
      obtain ⟨g, hg, hgυ⟩ := expPoly_surj hα a (hle (hmap υ hυ))
      obtain ⟨R, hR, hRg⟩ := expPoly_killed β hg
      have : υ - g ∈ sol α β (X - C a) (R * Q') := by
        refine ⟨hυ.1.sub (expPoly_cont hg), by rw [map_sub, hgυ, sub_self], ?_⟩
        rw [map_sub]
        nth_rewrite 2 [mul_comm R Q']
        simp [map_mul, Module.End.mul_apply, hυ.2.2, hRg]
      have h2 := (sol_lin hirr a _ (mul_ne_zero hR hQ')).2 this
      simpa using add_mem h2 hg

lemma exists_points (n : ℕ) : ∀ E : Submodule ℂ (ℝ → ℂ), FiniteDimensional ℂ E →
    Module.finrank ℂ E ≤ n → ∃ S : Finset ℝ, ∀ f ∈ E, (∀ x ∈ S, f x = 0) → f = 0 := by
  classical
  induction n with
  | zero =>
    intro E hE h
    have : E = ⊥ := Submodule.finrank_eq_zero.mp (Nat.le_zero.mp h)
    exact ⟨∅, fun f hf _ => by simpa [this] using hf⟩
  | succ n ih =>
    intro E hE h
    by_cases h0 : ∀ f ∈ E, f = 0
    · exact ⟨∅, fun f hf _ => h0 f hf⟩
    push Not at h0
    obtain ⟨f₀, hf₀, hne⟩ := h0
    obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hne
    have hlt : E ⊓ LinearMap.ker (LinearMap.proj (R := ℂ) (φ := fun _ : ℝ => ℂ) x₀) < E := by
      refine lt_of_le_of_ne inf_le_left fun h => hx₀ ?_
      rw [← h] at hf₀; exact hf₀.2
    obtain ⟨S, hS⟩ := ih _ (Submodule.finiteDimensional_of_le hlt.le)
      (by have := Submodule.finrank_lt_finrank_of_lt hlt; omega)
    exact ⟨insert x₀ S, fun f hf hz => hS f ⟨hf, hz x₀ (Finset.mem_insert_self _ _)⟩
      fun x hx => hz x (Finset.mem_insert_of_mem hx)⟩

lemma interp (E : Submodule ℂ (ℝ → ℂ)) (hE : FiniteDimensional ℂ E) :
    ∃ (m : ℕ) (e : Fin m → ℝ → ℂ) (pt : Fin m → ℝ), (∀ i, e i ∈ E) ∧
      ∀ f ∈ E, ∀ x, f x = ∑ i, e i x * f (pt i) := by
  classical
  obtain ⟨S, hS⟩ := exists_points _ E hE le_rfl
  let pt : Fin S.card → ℝ := fun i => S.equivFin.symm i
  let r : E →ₗ[ℂ] (Fin S.card → ℂ) := (LinearMap.funLeft ℂ ℂ pt).comp E.subtype
  have hr : LinearMap.ker r = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro f hf
    refine Subtype.ext (hS f f.2 fun x hx => ?_)
    have := congrFun hf (S.equivFin ⟨x, hx⟩)
    simpa [r, pt, LinearMap.funLeft_apply] using this
  obtain ⟨g, hg⟩ := r.exists_leftInverse_of_injective hr
  refine ⟨S.card, fun i => g (Pi.single i 1), pt, fun i => (g _).2, fun f hf x => ?_⟩
  have h1 : g (r ⟨f, hf⟩) = ⟨f, hf⟩ := LinearMap.congr_fun hg ⟨f, hf⟩
  have h2 : r ⟨f, hf⟩ = ∑ i, f (pt i) • (Pi.single i 1 : Fin S.card → ℂ) := by
    ext j; simp [r, LinearMap.funLeft_apply, Finset.sum_apply, Pi.single_apply]
  rw [h2, map_sum] at h1
  have h3 := congrFun (congrArg Subtype.val h1) x
  simp only [map_smul, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] at h3
  rw [← h3]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem lemma53 : ExponentialPolynomialOfTwoRecurrences := by
  intro α β Q Q' hirr hQ hQ'
  have h1 : Q ≠ 0 := by rintro rfl; simp at hQ
  have h2 : Q' ≠ 0 := by rintro rfl; simp at hQ'
  obtain ⟨hf, hle⟩ := sol_main hirr _ Q h1 rfl Q' h2
  refine ⟨sol α β Q Q', hf, hle, ?_, ?_⟩
  · rintro f ⟨h1, h2, h3⟩ t
    exact ⟨by fun_prop, comm_kill (aeval_comm (tr_comm t α) Q).symm h2,
      comm_kill (aeval_comm (tr_comm t β) Q').symm h3⟩
  obtain ⟨m, e, pt, he, hi⟩ := interp _ hf
  refine ⟨m, e, pt, he, fun B _ _ _ υ hc hα hβ x => ?_⟩
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr fun φ => ?_
  have hk : ∀ (R : ℂ[X]) (t : ℝ), polyShift R t υ = 0 → aeval (tr t) R (fun y => φ (υ y)) = 0 := by
    intro R t h
    rw [← polyShift_eq]
    ext y
    have := congrArg φ (congrFun h y)
    simpa [polyShift] using this
  have := hi (fun y => φ (υ y)) ⟨by fun_prop, hk _ _ hα, hk _ _ hβ⟩ x
  simpa using this

end CellEstimates.ExpPolynomialsAndLatticeHeights
end
