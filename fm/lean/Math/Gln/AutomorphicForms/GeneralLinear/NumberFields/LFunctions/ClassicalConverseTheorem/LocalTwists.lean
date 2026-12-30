import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewformParameters.UnramifiedCharacters
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ClassicalConverseTheorem.Statement

open Complex MeasureTheory Filter Matrix
open QuaternionForms QuaternionForms.Ram QuaternionForms.Local QuaternionForms.Local.Fields
open QuaternionForms.WeilReal (phase pos)
open Automorphic (IsChar)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.ClassicalNewforms.Conv
open GeneralLinearForms.Local GeneralLinearForms.EpsilonFactors₂ GeneralLinearForms.ClassicalNewforms.X
variable {p : Nat.Primes} {d : ℕ} {F G : LG p → ℂ} {β : Multiset ℂ}

theorem unram (hF : IsChar d F) (h : Means F β) (c : β.card = d) : Semi F β ∧ ∀ z ∈ β, ‖z‖ = 1 := by
  let n : ℂ → ℕ := fun z => ⌊-2 * Real.logb (p : ℕ) ‖z‖⌋₊
  have e : ∀ γ : Multiset ℂ, (γ.map (sp (p : ℕ) 0 1)).sum = (γ.card + (γ.map n).sum : ℕ) := fun γ => by
    induction γ using Multiset.induction_on with
    | empty => simp
    | cons a γ ih =>
      have : sp (p : ℕ) 0 1 a = n a + 1 := by simp [sp, spinChar, n]
      rw [Multiset.map_cons, Multiset.sum_cons, ih, this]; simp; ring
  have l := norm_integral_le_of_norm_le_const (μ := prob (WeilGroup.inertia p)) (Eventually.of_forall fun τ => hF.norm_le (τ, 1))
  rw [Mass.zero hF h 1, e, c, Complex.norm_natCast, probReal_univ, mul_one, Nat.cast_le] at l
  have z : (β.map n).sum = 0 := by omega
  refine ⟨(s_semi p d F β hF).1.2 ⟨h, by rw [e, z, c, add_zero]⟩, fun x m => ?_⟩
  obtain ⟨k, hk⟩ := h.1 x m
  have := Multiset.sum_eq_zero_iff.1 z _ (Multiset.mem_map_of_mem n m)
  have h1 : (1 : ℝ) < (p : ℕ) := by exact_mod_cast p.2.one_lt
  simp only [n] at this
  rw [hk, Real.logb_rpow (by linarith) h1.ne', show -2 * (-(k : ℝ) / 2) = k by ring, Nat.floor_natCast] at this
  simp [hk, this]

theorem good {x : ℂ} (hG : IsChar 1 G) (g : Means G {x}) (h : Means F β) :
    Means (G * F) (β.map (x * ·)) ∧ swanIntegral (WeilGroup.inertia p) (G * F) = swanIntegral (WeilGroup.inertia p) F := by
  obtain ⟨s, n⟩ := unram hG g rfl
  have n := n x (by simp)
  refine ⟨⟨fun z m => ?_, fun y k e => ?_⟩, ?_⟩
  · obtain ⟨z, m', rfl⟩ := Multiset.mem_map.1 m
    simpa [n] using h.1 z m'
  · rw [mean_mul (Semi.coset s y e), s.2 y k e, h.2 y k e, Multiset.map_map, ← Multiset.sum_map_mul_left]
    congr 2; ext z
    simp [sp, n, spinChar_zero, mul_div_assoc, mul_pow, mul_assoc]
  · rw [swan_eq_mul_of_inertia (G := F) 1 fun τ m => by simpa [hG.map_one] using congrArg (· * F (τ, 1)) (Semi.coset s 1 (n := 0) rfl τ m), one_mul]

theorem bad (hF : IsChar d F) (s : Semi F β) (g : Means G 0) :
    Means (G * F) 0 ∧ swanIntegral (WeilGroup.inertia p) (G * F) = d * swanIntegral (WeilGroup.inertia p) G := by
  rw [mul_comm G]
  refine ⟨⟨g.1, fun y k e => ?_⟩, swan_eq_mul_of_inertia _ fun τ m => ?_⟩
  · rw [mean_mul (Semi.coset s y e), g.2 y k e]; simp
  · simpa [hF.map_one] using congrArg (· * G (τ, 1)) (Semi.coset s 1 (n := 0) rfl τ m)

def arch (e : ℕ) : ArchimedeanType → WeilReal → ℂ
  | .hol n, w => if phase w = 0 then 0 else 2 * (phase w ^ n).re
  | .maass t, w => (if phase w = 0 then -1 else 1) ^ e * (exp (-t * pos w * I) + exp (t * pos w * I))

theorem has_arch (κ : ArchimedeanType) {e : ℕ} (h : e = 0 ∨ e = 1) : FiniteCoverTheory.HasShifts (arch e κ) (κ.shifts e 1) := by
  rcases κ with (_ | n) | t
  · convert (FiniteCoverTheory.HasShifts.one 0).add (.sign 0) using 1
    · ext w; simp only [arch, Pi.add_apply]; split_ifs <;> simp; norm_num
    · simp [ArchimedeanType.shifts]
  · convert FiniteCoverTheory.HasShifts.induced 0 n.succ_pos using 1
    · ext w; simp only [arch]; split_ifs with h <;> simp [*]
    · simp [ArchimedeanType.shifts]
  · rcases h with rfl | rfl
    · convert (FiniteCoverTheory.HasShifts.one t).add (.one (-t)) using 1
      · ext w; simp [arch, add_comm]
      · simp [ArchimedeanType.shifts, Multiset.range_succ]; ring
    · convert (FiniteCoverTheory.HasShifts.sign t).add (.sign (-t)) using 1
      · ext w; simp only [arch, Pi.add_apply]; push_cast; ring
      · simp [ArchimedeanType.shifts, Multiset.range_succ]; ring

theorem infinity {κ : ArchimedeanType} {e : ℕ} (h : e = 0 ∨ e = 1 ∧ κ.k = 0) {x : ℂ} (hx : x = 1 ∨ x = -1) {f g : WeilReal → ℂ} (hf : FiniteCoverTheory.HasShifts f (κ.shifts e 1))
    (hg : FiniteCoverTheory.HasShifts g {(1 - x) / 2}) : ∃ e', (e' = 0 ∨ e' = 1 ∧ κ.k = 0) ∧ FiniteCoverTheory.HasShifts (g * f) (κ.shifts e' 1) ∧ (κ.k = 0 → (-1) ^ e' = x * (-1) ^ e) := by
  rcases hx with rfl | rfl
  · obtain rfl : g = 1 := hg.unique (by simpa [Pi.one_def] using FiniteCoverTheory.HasShifts.one 0)
    exact ⟨e, h, by simpa using hf, by simp⟩
  obtain rfl : g = fun w => if phase w = 0 then -1 else 1 := hg.unique (by simpa using FiniteCoverTheory.HasShifts.sign 0)
  obtain rfl := hf.unique (has_arch κ (h.imp_right And.left))
  rcases κ with n | t
  · refine ⟨e, h, ?_, fun k => by simp only [ArchimedeanType.k] at k; omega⟩
    convert hf using 1
    ext w; simp only [arch, Pi.mul_apply]; split_ifs <;> simp
  · refine ⟨1 - e, by rcases h with rfl | ⟨rfl, -⟩ <;> simp [ArchimedeanType.k], ?_, fun _ => by rcases h with rfl | ⟨rfl, -⟩ <;> simp⟩
    convert has_arch (.maass t) (e := 1 - e) (by omega) using 1
    ext w; simp only [arch, Pi.mul_apply]; rcases h with rfl | ⟨rfl, -⟩ <;> split_ifs <;> simp

theorem parity {t : ℝ} {e e' : ℕ} (h : e ≤ 1) (h' : e' ≤ 1) (s : (ArchimedeanType.maass t).shifts e 1 = (ArchimedeanType.maass t).shifts e' 1) : e = e' := by
  have := congrArg (fun m => m.sum.re) s
  simp only [ArchimedeanType.shifts, mul_one, Nat.mod_eq_of_lt (Nat.lt_succ_of_le h), Nat.mod_eq_of_lt (Nat.lt_succ_of_le h')] at this
  simp [Multiset.range_succ] at this
  exact_mod_cast (by linarith : (e : ℝ) = e')

theorem orth {Z : GaussianFoundations.Flow} (ρ : Rep Z 2) (s : ∀ t, ρ (Z.real t) = 1) (i : ModelCorollaries.Statement.IsIrreducible fun z => (ρ z).1) {χ : Z → ℂ} (h : IsChar 1 χ) :
    ∫ g : Z.ker, χ g * (ρ g).1.trace ∂GaussianFoundations.Zeros.haar Z = 0 := by
  have c (i j : Fin 2) : Integrable (fun g : Z.ker => χ g * (ρ g).1 i j) (GaussianFoundations.Zeros.haar Z) := by
    have : Continuous fun g : Z.ker => (ρ g).1 := by fun_prop
    exact Continuous.integrable_of_hasCompactSupport ((h.continuous.comp continuous_subtype_val).mul (this.matrix_elem i j)) (.of_compactSpace _)
  have z (j : Fin 2) : (fun i => ∫ g : Z.ker, χ g * (ρ g).1 i j ∂GaussianFoundations.Zeros.haar Z) = 0 := by
    generalize hv : (fun i => ∫ g : Z.ker, χ g * (ρ g).1 i j ∂GaussianFoundations.Zeros.haar Z) = v
    have k (y : Z.ker) : (ρ y).1 *ᵥ v = χ y⁻¹ • v := by
      ext i
      subst hv
      simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, ← integral_const_mul]
      rw [← integral_finsetSum _ fun k _ => (c k j).const_mul _, ← integral_mul_left_eq_self (fun g : Z.ker => χ y⁻¹ * (χ g * (ρ g).1 i j)) y]
      congr; ext g
      rw [← mul_assoc, ← h.map_mul]
      simp [Matrix.mul_apply]; ring
    refine (i.2 (.span ℂ {v}) fun g x m => ?_).elim Submodule.span_singleton_eq_bot.1 fun e => ?_
    swap
    · have := finrank_span_le_card (R := ℂ) ({v} : Set (Fin 2 → ℂ))
      rw [e] at this; simp at this
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 m
    have := k ⟨g * Z.real (-Z.pos g), Z.mem_ker.2 (by rw [Z.pos_mul, Z.pos_real, add_neg_cancel])⟩
    rw [map_mul, s, mul_one] at this
    rw [mulVec_smul, this]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v))
  simp only [Matrix.trace_fin_two, mul_add]
  rw [integral_add (c 0 0) (c 1 1)]
  exact (congrArg₂ (· + ·) (congrFun (z 0) 0) (congrFun (z 1) 1)).trans (add_zero _)

theorem prod_fact {N : ℕ} (h : N ≠ 0) : ∏ᶠ p : Nat.Primes, ((p : ℕ) : ℝ) ^ (N.factorization p : ℝ) = N := by
  simp only [Real.rpow_natCast]
  refine (finprod_subtype_eq_finprod_cond (f := fun p : ℕ => (p : ℝ) ^ N.factorization p) Nat.Prime).trans ?_
  rw [finprod_cond_eq_prod_of_cond_iff _ (t := N.primeFactors) fun {x} m => ⟨fun _ => Finsupp.mem_support_iff.2 fun z => m (by rw [z, pow_zero]), Nat.prime_of_mem_primeFactors⟩]
  exact_mod_cast Nat.prod_factorization_pow_eq_self h

end GeneralLinearForms.ClassicalNewforms.Conv
