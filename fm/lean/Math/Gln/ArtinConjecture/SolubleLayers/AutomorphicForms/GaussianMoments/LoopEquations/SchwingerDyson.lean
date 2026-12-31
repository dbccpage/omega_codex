import Mathlib

noncomputable section
open MeasureTheory Finset NormedSpace

namespace ArtinSoluble.X.Mom
variable {G : Type} [TopologicalSpace G]

section
variable {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] (τ : 𝔸 →L[ℂ] ℂ) (U : C(G, 𝔸ˣ))

structure Grad (f : G → ℂ) (A : G → 𝔸) : Prop where
  cf : Continuous f
  cA : Continuous A
  der : ∀ (γ : ℝ → G) X t, HasDerivAt (fun t => (U (γ t)).1) (X * U (γ t)) t → HasDerivAt (fun t => f (γ t)) (τ (X * A (γ t))) t

variable {τ U} {f g : G → ℂ} {A B : G → 𝔸}

theorem Grad.const (c : ℂ) : Grad τ U (fun _ => c) 0 := ⟨continuous_const, continuous_const, fun _ _ t _ => by simpa using hasDerivAt_const t c⟩

theorem Grad.add (a : Grad τ U f A) (b : Grad τ U g B) : Grad τ U (f + g) (A + B) :=
  ⟨a.1.add b.1, a.2.add b.2, fun γ X t h => ((a.3 γ X t h).add (b.3 γ X t h)).congr_deriv (by simp [mul_add])⟩

theorem Grad.mul (a : Grad τ U f A) (b : Grad τ U g B) : Grad τ U (f * g) fun h => g h • A h + f h • B h :=
  ⟨a.1.mul b.1, (b.1.smul a.2).add (a.1.smul b.2), fun γ X t h => ((a.3 γ X t h).mul (b.3 γ X t h)).congr_deriv (by simp [mul_add, mul_comm])⟩

variable (tr : ∀ a b, τ (a * b) = τ (b * a))

include tr in
theorem Grad.entry (b : 𝔸) (k : ℕ) : Grad τ U (fun h => τ ((U h).1 ^ k * b)) fun h => ∑ l ∈ range k, (U h).1 ^ (k - l) * b * (U h).1 ^ l := by
  refine ⟨by fun_prop, by fun_prop, fun γ X t h => ((τ.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t ((h.fun_pow' k).mul_const b)).congr_deriv ?_⟩
  rw [sum_mul, mul_sum, map_sum, map_sum, ← sum_range_reflect]
  refine sum_congr rfl fun l hl => ?_
  rw [mem_range] at hl
  rw [show k.pred - (k - 1 - l) = l by rw [Nat.pred_eq_sub_one]; omega, show k - l = k - 1 - l + 1 by omega]
  simp only [mul_assoc]
  exact (tr _ _).trans (by simp only [pow_succ', mul_assoc])

include tr in
theorem Grad.trace (j : ℤ) : Grad τ U (fun h => τ (U h ^ j).1) fun h => (j : ℂ) • (U h ^ j).1 := by
  refine ⟨by fun_prop, by fun_prop, fun γ X t h => ?_⟩
  let P (j : ℤ) := ∃ d, HasDerivAt (fun t => (U (γ t) ^ j).1) d t ∧ ∀ m : ℤ, τ (d * (U (γ t) ^ m).1) = j * τ (X * (U (γ t) ^ (j + m)).1)
  suffices P j from this.elim fun d k => ((τ.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t k.1).congr_deriv (by simpa using k.2 0)
  have pw (u : 𝔸ˣ) (a b : ℤ) : (u ^ a).1 * (u ^ b).1 = (u ^ (a + b)).1 := by rw [zpow_add, Units.val_mul]
  have rot (u : 𝔸ˣ) (a b : ℤ) (d) : τ ((u ^ a).1 * d * (u ^ b).1) = τ (d * (u ^ (b + a)).1) := by rw [mul_assoc, tr, mul_assoc, pw]
  induction (by simp : j ∈ AddSubgroup.closure {1}) using AddSubgroup.closure_induction with
  | mem _ e => subst e; exact ⟨X * U (γ t), by simpa using h, by simp [zpow_add, mul_assoc]⟩
  | zero => exact ⟨0, by simpa using hasDerivAt_const t (1 : 𝔸), by simp⟩
  | add i j _ _ a b =>
    obtain ⟨⟨d, a, e⟩, d', a', e'⟩ := And.intro a b
    refine ⟨_, (a.mul a').congr_of_eventuallyEq (.of_forall fun _ => (pw ..).symm), fun m => ?_⟩
    rw [add_mul, map_add, rot, mul_assoc, pw, e, e', show j + (m + i) = i + j + m by ring, ← add_assoc, Int.cast_add, add_mul]
  | neg j _ a =>
    obtain ⟨d, a, e⟩ := a
    refine ⟨-((U (γ t) ^ (-j)).1 * d * (U (γ t) ^ (-j)).1), ?_, fun m => ?_⟩
    · simpa [Function.comp_def] using (hasFDerivAt_ringInverse (𝕜 := ℝ) (U (γ t) ^ j)).comp_hasDerivAt t a
    · rw [neg_mul, map_neg, mul_assoc, pw, rot, e, show j + (-j + m + -j) = -j + m by ring, Int.cast_neg, neg_mul]

variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ]

theorem integ (c : Continuous f) : Integrable f μ := c.integrable_of_hasCompactSupport (.of_compactSpace _)

def mean : C(G, ℂ) →L[ℂ] ℂ := LinearMap.mkContinuous ⟨⟨fun f => ∫ h, f h ∂μ, fun f g => integral_add (integ μ f.2) (integ μ g.2)⟩,
  fun c f => integral_smul c f⟩ 1 fun f => (norm_integral_le_of_norm_le_const (.of_forall f.norm_coe_le_norm)).trans (by simp)

theorem mean_apply (f) : mean μ f = ∫ h, f h ∂μ := rfl

variable [μ.IsMulLeftInvariant]

theorem Grad.integral (a : Grad τ U f A) {X : 𝔸} (lie : ∀ t : ℝ, ∃ g, ∀ h, (U (g * h)).1 = exp (t • X) * U h) : ∫ h, τ (X * A h) ∂μ = 0 := by
  choose γ e using lie
  have c : Continuous fun h => τ (X * A h) := by have := a.2; fun_prop
  have := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (x₀ := (0 : ℝ)) (F := fun t h => f (γ t * h))
    (F' := fun t h => τ (X * A (γ t * h))) Filter.univ_mem (.of_forall fun t => ((integ μ a.1).comp_mul_left _).1) ((integ μ a.1).comp_mul_left _)
    ((integ μ c).comp_mul_left _).1 (.of_forall fun h t _ => ContinuousMap.norm_coe_le_norm ⟨_, c⟩ _) (integrable_const _)
    (.of_forall fun h t _ => a.3 (γ · * h) X t (by
      simp only [e, ← mul_assoc]; exact (hasDerivAt_exp_smul_const' X t).mul_const _))).2
  simp only [integral_mul_left_eq_self, integral_mul_left_eq_self fun h => τ (X * A h)] at this
  exact this.unique (hasDerivAt_const _ _)

open MvPolynomial in
include tr in
theorem loop_eq {ι : Type} [Fintype ι] (b b' : ι → 𝔸) (dual : ∀ a, ∑ i, τ (a * b' i) • b i = a) (π : 𝔸 →ₗ[ℂ] 𝔸)
    (lie : ∀ a, a ∈ Submodule.span ℂ {a | ∀ t : ℝ, ∃ g, ∀ h, (U (g * h)).1 = exp (π ((t : ℂ) • a)) * U h})
    (q : ℤ → C(G, ℂ)) (hq : ∀ j, ∃ c, ∀ h, q j h = τ (U h ^ j).1 + c) (k : ℕ) (L : Derivation ℂ (MvPolynomial ℤ ℂ) (MvPolynomial ℤ ℂ))
    (hL : ∀ j h, aeval q (L (X j)) h = j * τ (π ((U h).1 ^ k) * (U h ^ j).1)) (S : MvPolynomial ℤ ℂ)
    (hS : ∀ h, aeval q S h = ∑ l ∈ range k, ∑ i, τ ((U h).1 ^ l * π (b i) * (U h).1 ^ (k - l) * b' i)) (P) :
    mean μ (aeval q (S * P + L P)) = 0 := by
  obtain ⟨A, a, e⟩ : ∃ A, Grad τ U (aeval q P : C(G, ℂ)) A ∧ ∀ h, aeval q (L P) h = τ (π ((U h).1 ^ k) * A h) := by
    induction P using MvPolynomial.induction_on with
    | C c => rw [aeval_C]; exact ⟨0, .const c, by simp⟩
    | add P Q a b =>
      obtain ⟨⟨A, a, e⟩, B, b, e'⟩ := And.intro a b
      rw [map_add]; exact ⟨_, a.add b, by simp [e, e', mul_add]⟩
    | mul_X P j a =>
      obtain ⟨⟨A, a, e⟩, c, hc⟩ := And.intro a (hq j)
      rw [map_mul, aeval_X, ContinuousMap.coe_mul, _root_.funext hc]
      exact ⟨_, a.mul ((Grad.trace tr j).add (.const c)), fun h => by simp [e, hL, hc, mul_add]; ring⟩
  have z {f A} (a : Grad τ U f A) (x) : Integrable (fun h => τ (π x * A h)) μ ∧ ∫ h, τ (π x * A h) ∂μ = 0 := by
    have i (x) : Integrable (fun h => τ (x * A h)) μ := integ μ (by have := a.2; fun_prop)
    refine ⟨i _, ?_⟩
    induction lie x using Submodule.span_induction with
    | mem x m => exact a.integral μ fun t => by rw [← Complex.coe_smul, ← map_smul]; exact m t
    | zero => simp
    | add x y _ _ a b => simp only [map_add, add_mul, integral_add (i _) (i _), a, b, add_zero]
    | smul c x _ a => simp [integral_const_mul, a]
  replace z (i) := z ((Grad.entry tr (b' i) k).mul a) (b i)
  rw [← Fintype.sum_eq_zero _ fun i => (z i).2, ← integral_finsetSum _ fun i _ => (z i).1, mean_apply]
  congr 1; ext h
  simp only [map_add, map_mul, ContinuousMap.add_apply, ContinuousMap.mul_apply, hS, e, mul_add, mul_smul_comm, map_smul, sum_add_distrib, smul_eq_mul]
  congr 1
  · rw [← mul_sum, mul_comm, sum_comm]
    refine congrArg _ (sum_congr rfl fun i _ => ?_)
    rw [mul_sum, map_sum]
    exact sum_congr rfl fun l _ => by simp only [mul_assoc]; rw [tr]; simp only [mul_assoc]
  · conv_lhs => rw [← dual (_ ^ k)]
    simp [sum_mul]
end

variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] {I : Type} [Fintype I] [DecidableEq I]

open MvPolynomial in
theorem loop_matrix (U : C(G, (Matrix I I ℂ)ˣ)) (π : Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ)
    (lie : ∀ a, star a = -a → ∃ g, ∀ h, (U (g * h)).1 = exp (π a) * U h)
    (q : ℤ → C(G, ℂ)) (hq : ∀ j, ∃ c, ∀ h, q j h = (U h ^ j).1.trace + c) (k : ℕ) (L : Derivation ℂ (MvPolynomial ℤ ℂ) (MvPolynomial ℤ ℂ))
    (hL : ∀ j h, aeval q (L (X j)) h = j * (π ((U h).1 ^ k) * (U h ^ j).1).trace) (S : MvPolynomial ℤ ℂ)
    (hS : ∀ h, aeval q S h = ∑ l ∈ range k, ∑ a, ∑ b, ((U h).1 ^ l * π (.single a b 1) * (U h).1 ^ (k - l)) a b) (P) :
    mean μ (aeval q (S * P + L P)) = 0 := by
  have dual (a : Matrix I I ℂ) : ∑ i : I × I, (a * Matrix.single i.2 i.1 (1 : ℂ)).trace • Matrix.single i.1 i.2 (1 : ℂ) = a := by
    simpa [Matrix.trace_mul_single, Fintype.sum_prod_type] using a.matrix_eq_sum_single.symm
  have span (a) : a ∈ Submodule.span ℂ {a | ∀ t : ℝ, ∃ g, ∀ h, (U (g * h)).1 = exp (π ((t : ℂ) • a)) * U h} := by
    suffices a ∈ Submodule.span ℂ {a : Matrix I I ℂ | star a = -a} from
      Submodule.span_mono (by intro a (e : star a = -a) t; exact lie _ (by simp [e])) this
    rw [show a = (1 / 2 : ℂ) • (a - star a - Complex.I • Complex.I • (a + star a)) by rw [smul_smul, Complex.I_mul_I]; module]
    exact Submodule.smul_mem _ _ (sub_mem (Submodule.subset_span (by simp)) (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
  replace hS (h) : aeval q S h = ∑ l ∈ range k, ∑ i : I × I,
      ((U h).1 ^ l * π (.single i.1 i.2 1) * (U h).1 ^ (k - l) * Matrix.single i.2 i.1 (1 : ℂ)).trace := by
    simpa [Matrix.trace_mul_single, Fintype.sum_prod_type] using hS h
  exact @loop_eq G _ (Matrix I I ℂ) Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra (inferInstanceAs (CompleteSpace (I → I → ℂ)))
    ⟨Matrix.traceLinearMap I ℂ ℂ, continuous_id.matrix_trace⟩ U Matrix.trace_mul_comm _ _ _ _ _ μ _ _ _ _ _ _ dual π span q hq k L hL S hS P

end ArtinSoluble.X.Mom
