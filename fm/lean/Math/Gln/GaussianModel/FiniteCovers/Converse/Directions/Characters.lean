import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.CompleteMetrizable

noncomputable section
namespace FiniteCoverTheory.Converse.Directions
open Finset Submodule Complex Polynomial Filter

def char (p : ℂ × ℂ) (s : ℂ) : ℂ := exp (p.1 * s + p.2 * star s)

theorem char_add (p s t) : char p (s + t) = char p s * char p t := by simp only [char, ← exp_add, star_add]; ring_nf
@[simp] theorem char_zero (p) : char p 0 = 1 := by simp [char]
@[simp] theorem zero_char (s) : char 0 s = 1 := by simp [char]
theorem char_neg (p s) : char p (-s) = (char p s)⁻¹ := eq_inv_of_mul_eq_one_left (by simp [← char_add])
theorem char_nat_mul (p) (i : ℕ) (s) : char p (i * s) = char p s ^ i := by induction i <;> simp [add_mul, char_add, pow_succ, *]
@[fun_prop] theorem continuous_char (p) : Continuous (char p) := by unfold char; fun_prop

theorem char_injective : Function.Injective char := fun p q h => by
  have d (p : ℂ × ℂ) (s) : HasDerivAt (fun t : ℝ => char p (t * s)) (p.1 * s + p.2 * star s) 0 := by
    convert ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const (p.1 * s + p.2 * star s)).cexp using 1
    · ext t; simp [char]; ring_nf
    · simp
  have a := (d p 1).unique (h ▸ d q 1)
  have b := (d p I).unique (h ▸ d q I)
  simp at a b
  have c : p.1 - p.2 = q.1 - q.2 := mul_right_cancel₀ I_ne_zero (by linear_combination b)
  exact Prod.ext (by linear_combination (a + c) / 2) (by linear_combination (a - c) / 2)

theorem dense_steps (X : Finset (ℂ × ℂ)) : Dense {s | Set.InjOn (char · s) X} := by
  refine dense_of_mem_residual ((eventually_all_finset X).2 fun p _ => (eventually_all_finset X).2 fun q _ => ?_)
  by_cases e : p = q
  · simp [e]
  let H : AddSubgroup ℂ := ⟨⟨⟨{s | char p s = char q s}, by simp +contextual [char_add]⟩, by simp⟩, by simp [char_neg]⟩
  have c : IsClosed (H : Set ℂ) := isClosed_eq (continuous_char p) (continuous_char q)
  refine mem_of_superset (residual_of_dense_open c.isOpen_compl ?_) fun s n h => (n h).elim
  refine interior_eq_empty_iff_dense_compl.1 (Set.eq_empty_of_forall_notMem fun s m => e (char_injective (funext ?_)))
  exact Set.eq_univ_iff_forall.1 (IsClopen.eq_univ ⟨c, H.isOpen_of_mem_nhds (mem_interior_iff_mem_nhds.1 m)⟩ ⟨0, H.zero_mem⟩)

variable {X Y : Finset (ℂ × ℂ)} {step e : ℂ} {m J : ℕ}

def combo (X : Finset (ℂ × ℂ)) : (ℂ × ℂ → ℂ) →ₗ[ℝ] ℂ → ℝ where
  toFun c s := (∑ p ∈ X, c p * char p s).re
  map_add' c d := by ext; simp only [Pi.add_apply, add_mul, sum_add_distrib, add_re]
  map_smul' r c := by ext; simp only [Pi.smul_apply, smul_mul_assoc, ← Finset.smul_sum, smul_re, RingHom.id_apply]

theorem combo_apply (c s) : combo X c s = (∑ p ∈ X, c p * char p s).re := rfl

theorem combo_congr {c d} (h : ∀ p ∈ X, c p = d p) : combo X c = combo X d :=
  funext fun _ => congrArg re (sum_congr rfl fun p m => by rw [h p m])

theorem combo_sub (c s t) : combo X c (s - t) = combo X (fun p => c p * char p (-t)) s := by
  simp only [combo_apply, sub_eq_neg_add, char_add, mul_assoc]

instance : FiniteDimensional ℝ (combo X).range := by
  refine Submodule.finiteDimensional_of_le (S₂ := (combo X ∘ₗ (Function.ExtendByZero.linearMap ℂ (Subtype.val : X → _)).restrictScalars ℝ).range) ?_
  rintro _ ⟨c, rfl⟩
  exact ⟨fun p => c p, combo_congr fun p m => Subtype.val_injective.extend_apply (fun p : X => c p) 0 ⟨p, m⟩⟩

theorem range_combo_mono (h : Y ⊆ X) : (combo Y).range ≤ (combo X).range := by
  classical
  rintro _ ⟨c, rfl⟩
  exact ⟨fun p => if p ∈ Y then c p else 0, funext fun s => congrArg re (by simp [inter_eq_right.2 h])⟩

theorem range_combo_le (inj : Set.InjOn (char · step) X) (le : #X ≤ J) {c} (n : ∀ p ∈ X, c p ≠ 0) {E : Submodule ℝ (ℂ → ℝ)}
    (h : ∀ i < J, ∀ a : ℂ, (fun s => combo X (a • c) (s - i * step)) ∈ E) : (combo X).range ≤ E := by
  classical
  rintro _ ⟨d, rfl⟩
  have inj' : Set.InjOn (char · (-step)) X := fun p a q b e => inj a b (by simpa [char_neg] using e)
  set P := Lagrange.interpolate X (char · (-step)) (d / c)
  have deg : P ∈ degreeLT ℂ J := mem_degreeLT.2 ((Lagrange.degree_interpolate_lt _ inj').trans_le (mod_cast le))
  convert E.sum_mem (t := univ) fun (i : Fin J) _ => h i i.2 (degreeLTEquiv ℂ J ⟨P, deg⟩ i) using 1
  simp only [combo_sub]
  refine (combo_congr fun p m => ?_).trans (map_sum (combo X) _ _)
  have := (Lagrange.eval_interpolate_at_node (d / c) inj' m).symm.trans (eval_eq_sum_degreeLTEquiv deg _)
  rw [Pi.div_apply, div_eq_iff (n p m)] at this
  simp only [this, Finset.sum_apply, sum_mul, ← mul_neg, char_nat_mul, Pi.smul_apply, smul_eq_mul]
  exact sum_congr rfl fun i _ => by ring

def Flat (m : ℕ) (e : ℂ) (h : ℂ → ℝ) : Prop := ∃ C, ∀ s, ‖s‖ ≤ 1 → |h s| ≤ C * |(s / e).re| ^ (m + 1)

def Aligned (X : Finset (ℂ × ℂ)) (e : ℂ) : Prop := ∃ (w : ℂ) (l : ℂ × ℂ → ℂ), ∀ p ∈ X, ∀ s, char p s = exp (w * s.re) * exp (l p * (s / e).re)

theorem Aligned.exists_flat (al : Aligned X e) (he : ‖e‖ = 1) (many : m + 1 < #X) :
    ∃ c : ℂ × ℂ → ℂ, (∀ p ∈ X, c p ≠ 0) ∧ ∀ a : ℂ, Flat m e (combo X (a • c)) := by
  classical
  obtain ⟨w, l, h⟩ := al
  have inj : Set.InjOn l X := fun p a q b k => char_injective (funext fun s => by rw [h p a, h q b, k])
  refine ⟨Lagrange.nodalWeight X l, fun p => Lagrange.nodalWeight_ne_zero inj, fun a => ?_⟩
  have z (k) (lt : k ∈ range (m + 1)) : ∑ p ∈ X, Lagrange.nodalWeight X l p * l p ^ k = 0 := by
    rw [mem_range] at lt
    have := Lagrange.coeff_eq_sum inj (P := .X ^ k) (by rw [degree_X_pow]; norm_cast; omega)
    rw [coeff_X_pow, ite_eq_right (by omega)] at this
    simpa [Lagrange.nodalWeight, div_eq_inv_mul] using this.symm
  generalize Lagrange.nodalWeight X l = c at z
  refine ⟨‖a‖ * Real.exp ‖w‖ * ∑ p ∈ X, ‖c p‖ * (‖l p‖ ^ (m + 1) * Real.exp ‖l p‖), fun s hs => (abs_re_le_norm _).trans ?_⟩
  have ht : |(s / e).re| ≤ 1 := (abs_re_le_norm _).trans (by simpa [he])
  replace h := fun p m => h p m s
  generalize (s / e).re = t at h ht
  have k : ∑ p ∈ X, c p * ∑ k ∈ range (m + 1), (l p * t) ^ k / k.factorial = 0 := by
    simp only [mul_sum, mul_pow, mul_div_assoc, ← mul_assoc]
    rw [sum_comm]
    exact sum_eq_zero fun k m => by rw [← sum_mul, z k m, zero_mul]
  have : ∑ p ∈ X, (a • c) p * char p s =
      a * exp (w * s.re) * ∑ p ∈ X, c p * (exp (l p * t) - ∑ k ∈ range (m + 1), (l p * t) ^ k / k.factorial) := by
    simp only [mul_sub, sum_sub_distrib, k, sub_zero]
    rw [mul_sum]
    exact sum_congr rfl fun p m => by simp only [h p m, Pi.smul_apply, smul_eq_mul]; ring
  rw [this, norm_mul, norm_mul, mul_assoc _ _ (|t| ^ _), sum_mul]
  gcongr
  · exact (norm_exp_le_exp_norm _).trans (by gcongr; simpa using mul_le_of_le_one_right (norm_nonneg w) ((abs_re_le_norm s).trans hs))
  · refine norm_sum_le_of_le _ fun p _ => ?_
    grw [norm_mul, norm_exp_sub_sum_le_norm_mul_exp]
    simp only [norm_mul, norm_real, Real.norm_eq_abs, mul_pow]
    grw [mul_le_of_le_one_right (norm_nonneg (l p)) ht]
    exact le_of_eq (by ring)

end FiniteCoverTheory.Converse.Directions
