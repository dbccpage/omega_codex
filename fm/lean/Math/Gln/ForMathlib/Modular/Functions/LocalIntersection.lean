import Gln.ForMathlib.Modular.Functions.InvariantDerivative
import Gln.ForMathlib.Modular.Functions.Legendre
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open UpperHalfPlane Finset
open scoped MatrixGroups Manifold Classical

namespace Modular

open arithmeticModularFunctions

variable {O : ValuationSubring ℂ} {N : ℕ} [NeZero N] {P Q R : ℍ}

theorem IsCongruent.jInvariant_mem (hQ : IsCongruent O N (1, Q) (1, P)) (hP : jInvariant P ∈ O) :
    jInvariant Q ∈ O := by
  simpa using add_mem
    (O.mem_of_valuation_le_one _ (hQ _ arithmeticModularFunctions.jInvariant_mem).le) hP

theorem exists_eq_zero_of_not_isCongruent (hP : jInvariant P ∈ O) (hQ : jInvariant Q ∈ O) :
    ∃ G ∈ modularFunctions N O, O.valuation (G P) = 1 ∧
      ∀ γ : SL(2, ℤ), ¬IsCongruent O N (1, γ • Q) (1, P) → G (γ • Q) = 0 := by
  let s : Finset _ := {Y | ∃ f ∈ arithmeticModularFunctions N, 1 ≤ O.valuation (f Y Q - f 1 P)}
  choose! f hf separates using fun Y (hY : Y ∈ s) => (mem_filter.1 hY).2
  let G (Y : MatMod N) (τ : ℍ) : ℂ := f Y Y Q - f Y 1 τ
  have mem (Y) (hY : Y ∈ s) : G Y ∈ modularFunctions N O :=
    sub_mem (const_mem_modularFunctions (apply_mem_of_jInvariant_mem (hf Y hY) Y hQ))
      (mem_modularFunctions (hf Y hY) 1 O)
  have unit (Y) (hY : Y ∈ s) : O.valuation (G Y P) = 1 := (separates Y hY).antisymm'
    ((O.valuation_le_one_iff _).2 (apply_mem_of_mem_modularFunctions (mem Y hY) hP))
  refine ⟨∏ Y ∈ s, G Y, prod_mem mem, by simpa using prod_eq_one unit, fun γ outside => ?_⟩
  obtain ⟨Y, hY⟩ : reduce N γ ∣ 1 := (isUnit_reduce N γ).dvd
  have value {f} (hf : f ∈ arithmeticModularFunctions N) : f 1 (γ • Q) = f Y Q := by
    rw [hY, apply_smul hf]
  have mem_s : Y ∈ s := by
    simpa +contextual [s, IsCongruent, value, -ModularGroup.sl_moeb] using outside
  rw [Finset.prod_apply]
  exact prod_eq_zero mem_s (sub_eq_zero.2 (value (hf Y mem_s)).symm)

variable (even : 2 ∣ N) (hN : O.valuation (6 * N) = 1)
include even hN

theorem IsCongruent.exists_smul_eq (hQ : IsCongruent O N (1, Q) (1, P))
    (hR : IsCongruent O N (1, R) (1, P)) (j_mem : jInvariant Q ∈ O) (nonCM : HasNoComplexMultiplication Q)
    (eq : modularLambda R = modularLambda Q) : ∃ γ : SL(2, ℤ), reduce N γ = 1 ∧ γ • R = Q := by
  obtain ⟨γ, level_two, rfl⟩ := nonCM.exists_smul_eq_of_modularLambda_eq eq
  have near : IsCongruent O N (reduce N γ * reduce N 1, γ • R) (reduce N 1, γ • R) := fun f hf => by
    rw [apply_smul hf]
    simpa [reduce] using O.valuation.map_sub_lt (hR f hf) (hQ f hf)
  have fixed (a) : (reduce 2 γ).mulVec a = a := by rw [level_two, Matrix.one_mulVec]
  obtain one | neg_one : reduce N γ = 1 ∨ reduce N γ = -1 := by
    simpa [reduce] using levelStructure_rigidity hN j_mem near even (by simp [reduce])
      (by decide) (by decide) (by decide) (fixed ![1, 0]) (fixed ![0, 1])
  · exact ⟨γ, one, rfl⟩
  · exact ⟨-γ, (Matrix.map_neg _ Int.cast_neg γ.1).trans (neg_eq_iff_eq_neg.2 neg_one), by simp⟩

open Polynomial in
theorem exists_modularLambda_sub_mul_eq (hQ : jInvariant Q ∈ O) :
    ∃ k ∈ modularFunctions N O,
      (modularLambda - fun _ => modularLambda Q) * k = fun τ => jInvariant τ - jInvariant Q := by
  let u := modularLambda Q * (modularLambda Q - 1)
  have inv_mem : u⁻¹ ^ 2 ∈ O :=
    O.mem_of_valuation_le_one _ (by simp [u, valuation_modularLambda hN hQ])
  let w : modularFunctions N O := ⟨_, const_mem_modularFunctions inv_mem⟩
  let j : modularFunctions N O := ⟨jInvariant, mem_modularFunctions jInvariant_mem 1 O⟩
  let l : modularFunctions N O :=
    ⟨modularLambda, modularLambda_mem_modularFunctions even hN⟩
  let c : modularFunctions N O :=
    ⟨fun _ => modularLambda Q, const_mem_modularFunctions (modularLambda_mem hN hQ)⟩
  let Φ := C w * (256 * (X ^ 2 - X + 1) ^ 3 - C j * (X * (X - 1)) ^ 2)
  have root (τ : ℍ) : 256 * (modularLambda τ ^ 2 - modularLambda τ + 1) ^ 3 =
      jInvariant τ * (modularLambda τ * (modularLambda τ - 1)) ^ 2 :=
    (div_eq_iff (pow_ne_zero 2 (modularLambda_mul_ne_zero τ))).1 (legendreJ_modularLambda τ)
  have difference (τ : ℍ) : (Φ.eval l - Φ.eval c).1 τ = jInvariant τ - jInvariant Q := by
    have cast : (256 : modularFunctions N O).1 τ = 256 := rfl
    simp [Φ, w, j, l, c, u, cast, root]
    field [mul_ne_zero_iff.1 (modularLambda_mul_ne_zero Q)]
  obtain ⟨k, factor⟩ : l - c ∣ Φ.eval l - Φ.eval c := Φ.sub_dvd_eval_sub l c
  exact ⟨k, k.2, funext fun τ => congr(($factor).1 τ).symm.trans (difference τ)⟩

theorem modularLambda_sub_mem (hQ : jInvariant Q ∈ O) :
    (modularLambda - fun _ => modularLambda Q) ∈ modularFunctions N O :=
  sub_mem (modularLambda_mem_modularFunctions even hN)
    (const_mem_modularFunctions (modularLambda_mem hN hQ))

variable {f : ℍ → ℂ} (hP : jInvariant P ∈ O)
include hP

theorem exists_mul_eq_modularLambda_sub_pow_mul (hf : f ∈ modularFunctions N O)
    (nonCM : HasNoComplexMultiplication Q) (congruent : IsCongruent O N (1, Q) (1, P)) {m : ℕ}
    (le_order : m ≤ orderAt f Q) :
    ∃ G : ℍ → ℂ, MDiff G ∧ O.valuation (G P) = 1 ∧ ∃ K ∈ modularFunctions N O,
      G * f = (modularLambda - fun _ => modularLambda Q) ^ m * K ∧
        ∀ R, modularLambda R ≠ modularLambda Q → orderAt f R ≤ orderAt K R := by
  have holo {h : ℍ → ℂ} :=
    mdifferentiable_of_mem_modularFunctions (N := N) (O := O) (h := h)
  have j_mem := congruent.jInvariant_mem hP
  obtain ⟨G, hG, unit, vanishes⟩ := exists_eq_zero_of_not_isCongruent (N := N) hP j_mem
  obtain ⟨k, hk, factor⟩ := exists_modularLambda_sub_mul_eq even hN j_mem
  have ht := holo (modularLambda_sub_mem even hN j_mem)
  set t : ℍ → ℂ := modularLambda - fun _ => modularLambda Q
  have order_le (τ : ℍ) : orderAt (t ^ m) τ ≤ m * orderAt G τ + orderAt f τ := by
    rw [orderAt_pow ht]
    by_cases! eq : modularLambda τ ≠ modularLambda Q
    · simp [(orderAt_eq_zero_iff ht τ).2 (sub_ne_zero.2 eq)]
    obtain ⟨γ, rfl⟩ := jInvariant_eq_iff.1 (jInvariant_eq_of_modularLambda_eq eq.symm)
    have simple : orderAt t (γ • Q) + orderAt k (γ • Q) = 1 := by
      rw [← orderAt_mul ht (holo hk), factor]
      simpa only [← orderAt_comp_smul, jInvariant_smul] using
        orderAt_jInvariant_sub_eq_one nonCM.E₄_mul_E₆_ne_zero
    grw [le_self_add.trans_eq simple, mul_one]
    by_cases inside : IsCongruent O N (1, γ • Q) (1, P)
    ·
      obtain ⟨δ, hδ, smul_eq⟩ := congruent.exists_smul_eq even hN inside j_mem nonCM eq
      rw [← hf.1 δ (Subtype.ext hδ), orderAt_comp_smul, smul_eq]
      exact le_add_left le_order
    ·
      have one_le : 1 ≤ orderAt G (γ • Q) := Order.one_le_iff_ne_zero.2 <|
        (orderAt_eq_zero_iff (holo hG) _).not_left.2 (vanishes γ inside)
      grw [← le_self_add, ← one_le, mul_one]
  obtain ⟨K, hK, mul_eq⟩ : ∃ K : ℍ → ℂ, MDiff K ∧ G ^ m * f = t ^ m * K :=
    exists_eq_mul_of_orderAt_le (holo (mul_mem (pow_mem hG m) hf)) (ht.pow m)
      fun τ => by grw [order_le, orderAt_mul ((holo hG).pow m) (holo hf), orderAt_pow (holo hG)]
  have cleared : K * (fun τ => jInvariant τ - jInvariant Q) ^ m = G ^ m * f * k ^ m := by
    rw [mul_eq, ← factor, mul_pow, mul_left_comm, mul_assoc]
  refine ⟨G ^ m, (holo hG).pow m, by simp [unit], K, ?_, mul_eq, fun R ne => ?_⟩
  · refine mem_modularFunctions_of_mul_pow_mem (m := m) j_mem hK ?_
    rw [cleared]
    exact mul_mem (mul_mem (pow_mem hG m) hf) (pow_mem hk m)
  · have orders := congr(orderAt $mul_eq R)
    rw [orderAt_mul ((holo hG).pow m) (holo hf), orderAt_mul (ht.pow _) hK, orderAt_pow ht,
      (orderAt_eq_zero_iff ht R).2 (sub_ne_zero.2 ne), mul_zero, zero_add] at orders
    exact le_add_self.trans_eq orders

variable (hf : f ∈ modularFunctions N O) {s : Finset ℂ} {m : ℕ}
  (zeros : ∀ y ∈ s, ∃ Q, modularLambda Q = y ∧ HasNoComplexMultiplication Q ∧ IsCongruent O N (1, Q) (1, P) ∧
    m ≤ orderAt f Q)
include hf zeros

theorem valuation_apply_le :
    O.valuation (f P) ≤ (∏ y ∈ s, O.valuation (modularLambda P - y)) ^ m := by
  induction s using cons_induction generalizing f with
  | empty => simpa using apply_mem_of_mem_modularFunctions hf hP
  | cons y s hy ih =>
    obtain ⟨⟨Q, rfl, nonCM, congruent, le_order⟩, others⟩ := (forall_mem_cons ..).1 zeros
    obtain ⟨G, -, unit, K, hK, mul_eq, keeps⟩ :=
      exists_mul_eq_modularLambda_sub_pow_mul even hN hP hf nonCM congruent le_order
    calc _ = O.valuation (modularLambda P - modularLambda Q) ^ m * O.valuation (K P) := by
          simpa [unit] using congr(O.valuation ($mul_eq P))
      _ ≤ _ := by grw [ih hK (by grind), prod_cons, mul_pow]

theorem valuation_taylorCoeff_le (nonCM : HasNoComplexMultiplication P) {μ : ℕ} (hμ : μ ≤ orderAt f P)
    (notMem : modularLambda P ∉ s) :
    O.valuation (taylorCoeff μ f P) ≤ (∏ y ∈ s, O.valuation (modularLambda P - y)) ^ m := by
  have holo {h : ℍ → ℂ} :=
    mdifferentiable_of_mem_modularFunctions (N := N) (O := O) (h := h)
  obtain ⟨G, hG, unit, K, hK, mul_eq, keeps⟩ :=
    exists_mul_eq_modularLambda_sub_pow_mul even hN hP hf nonCM (by simp [IsCongruent]) hμ
  have t_mem := modularLambda_sub_mem even hN hP
  set t : ℍ → ℂ := modularLambda - fun _ => modularLambda P
  have leading : G P * taylorCoeff μ f P = invariantDeriv t P ^ μ * K P := by
    rw [← taylorCoeff_mul hG (holo hf) hμ, mul_eq,
      taylorCoeff_pow_mul (holo t_mem) (holo hK) (sub_self _)]
  have inv_mem : (1 / N : ℂ) ∈ O := O.mem_of_valuation_le_one _ <| by
    simpa [valuation_six hN] using congr($hN⁻¹).le
  have integral : O.valuation (invariantDeriv t P) ≤ 1 := (O.valuation_le_one_iff _).2
    (apply_mem_of_mem_modularFunctions (invariantDeriv_mem_modularFunctions t_mem inv_mem) hP)
  calc _ = O.valuation (invariantDeriv t P) ^ μ * O.valuation (K P) := by
        simpa [unit] using congr(O.valuation $leading)
    _ ≤ O.valuation (K P) := by grw [integral, one_pow, one_mul]
    _ ≤ _ := valuation_apply_le even hN hP hK (by grind)

end Modular
