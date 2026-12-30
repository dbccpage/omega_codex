import Mathlib
import Gln.ForMathlib.Compatibility.Statements
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.FormalGroup.Points
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.FormalGroupAlongSection
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativeGroupLawKernel
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativeGroupLawBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.NeronModels.JacobianFormalGroupKernelOfReduction
section
namespace FermatProofs.S_MvFormalGroup_nilEval_eq_adicEval_of_pow_succ_eq_bot

set_option autoImplicit false

open MvPowerSeries

namespace MvFormalGroup
p2m_export "MvFormalGroup" "adicEval nilEval"
namespace NilEvalBridge
p2m_open "MvFormalGroup"

theorem isAdicComplete_of_pow_eq_bot {C : Type*} [CommRing C] (J : Ideal C) {N : ℕ} (hN : J ^ N = ⊥) :
    IsAdicComplete J C := by
  haveI : IsHausdorff J C := ⟨fun x hx => by
    have := hx N
    rw [hN] at this
    simpa [SModEq.zero] using this⟩
  haveI : IsPrecomplete J C := ⟨fun {f} hf => ⟨f N, fun m => by
    by_cases hm : m ≤ N
    · exact hf hm
    · push Not at hm
      have h1 : f N ≡ f m [SMOD (J ^ N • ⊤ : Submodule C C)] := hf hm.le
      have h2 : (J ^ m • ⊤ : Submodule C C) = ⊥ := by
        rw [show m = N + (m - N) by omega, pow_add, hN, Ideal.bot_mul]; simp
      have h3 : (J ^ N • ⊤ : Submodule C C) = ⊥ := by rw [hN]; simp
      rw [h2]; rw [h3] at h1
      exact h1.symm⟩⟩
  exact ⟨⟩

theorem pow_eq_zero_of_mem {C : Type*} [CommRing C] {J : Ideal C} {n : ℕ} (hJ : J ^ (n + 1) = ⊥) {x : C}
    (hx : x ∈ J) {e : ℕ} (he : n < e) : x ^ e = 0 := by
  have h1 : x ^ (n + 1) ∈ J ^ (n + 1) := Ideal.pow_mem_pow hx _
  rw [hJ, Ideal.mem_bot] at h1
  obtain ⟨k, rfl⟩ : ∃ k, e = n + 1 + k := ⟨e - (n + 1), by omega⟩
  rw [pow_add, h1, zero_mul]

theorem prod_pow_eq_zero_of_not_le {C : Type*} [CommRing C] {σ : Type*} [Finite σ] {J : Ideal C} {n : ℕ}
    (hJ : J ^ (n + 1) = ⊥) {s : σ → C} (hs : ∀ i, s i ∈ J) {d : σ →₀ ℕ}
    (hd : ¬ d ≤ Finsupp.equivFunOnFinite.symm (fun _ => n)) :
    (d.prod fun i e => s i ^ e) = 0 := by
  classical
  simp only [Finsupp.le_def, not_forall, not_le] at hd
  obtain ⟨i, hi⟩ := hd
  have hi' : n < d i := by simpa using hi
  have hmem : i ∈ d.support := by
    rw [Finsupp.mem_support_iff]; omega
  rw [Finsupp.prod, ← Finset.mul_prod_erase _ _ hmem, pow_eq_zero_of_mem hJ (hs i) hi', zero_mul]

end MvFormalGroup.NilEvalBridge

open MvFormalGroup.NilEvalBridge in
theorem solution
    {B : Type} [CommRing B] {σ : Type} [Fintype σ] [DecidableEq σ]
    {B' : Type} [CommRing B'] [Algebra B B'] (J : Ideal B') (n : ℕ) (hJ : J ^ (n + 1) = ⊥)
    (φ : MvPowerSeries σ B) (s : σ → B') (hs : ∀ i, s i ∈ J) :
    MvFormalGroup.nilEval n φ s = MvFormalGroup.adicEval J s φ := by
  classical
  letI : UniformSpace B := ⊥
  letI : WithIdeal B' := ⟨J⟩
  have hIsAdic : IsAdic J := rfl
  haveI : IsAdicComplete J B' := isAdicComplete_of_pow_eq_bot J hJ
  haveI : CompleteSpace B' := ((IsAdic.isAdicComplete_iff hIsAdic).mp ‹IsAdicComplete J B'›).1
  haveI : T2Space B' := ((IsAdic.isAdicComplete_iff hIsAdic).mp ‹IsAdicComplete J B'›).2
  have hcont : Continuous (algebraMap B B') := continuous_of_discreteTopology

  have hev : MvPowerSeries.HasEval s := by
    refine ⟨fun i => ?_, ?_⟩
    · show Filter.Tendsto (fun k => s i ^ k) Filter.atTop (nhds 0)
      rw [(J.hasBasis_nhds_zero_adic).tendsto_right_iff]
      intro m _
      filter_upwards [Filter.eventually_ge_atTop m] with k hk
      exact SetLike.mem_coe.mpr (Ideal.pow_le_pow_right hk (Ideal.pow_mem_pow (hs i) k))
    · rw [Filter.cofinite_eq_bot]
      exact Filter.tendsto_bot

  set box : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ => n) with hbox
  have hsum := MvPowerSeries.hasSum_eval₂ hcont hev φ
  have hzero : ∀ d ∉ Finset.Iic box,
      algebraMap B B' (MvPowerSeries.coeff d φ) * (d.prod fun i e => s i ^ e) = 0 := by
    intro d hd
    rw [Finset.mem_Iic] at hd
    rw [prod_pow_eq_zero_of_not_le hJ hs hd, mul_zero]
  have hsum2 : HasSum (fun d : σ →₀ ℕ => algebraMap B B' (MvPowerSeries.coeff d φ) * (d.prod fun i e => s i ^ e))
      (∑ d ∈ Finset.Iic box, algebraMap B B' (MvPowerSeries.coeff d φ) * (d.prod fun i e => s i ^ e)) :=
    hasSum_sum_of_ne_finset_zero hzero
  have heval : MvFormalGroup.adicEval J s φ =
      ∑ d ∈ Finset.Iic box, algebraMap B B' (MvPowerSeries.coeff d φ) * (d.prod fun i e => s i ^ e) := by
    show MvPowerSeries.eval₂ (algebraMap B B') s φ = _
    exact hsum.unique hsum2
  rw [heval]

  show MvPolynomial.aeval s (MvPowerSeries.trunc' B box φ) = _
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  have hsupp : (MvPowerSeries.trunc' B box φ).support ⊆ Finset.Iic box :=
    MvPowerSeries.support_truncFinset_subset φ
  rw [Finset.sum_subset hsupp]
  · refine Finset.sum_congr rfl fun d hd => ?_
    rw [Finset.mem_Iic] at hd
    rw [MvPowerSeries.coeff_trunc', if_pos hd]
    rfl
  · intro d _ hd
    rw [MvPolynomial.notMem_support_iff] at hd
    rw [hd, map_zero, zero_mul]
end S_MvFormalGroup_nilEval_eq_adicEval_of_pow_succ_eq_bot
end FermatProofs
end
section

set_option autoImplicit false

theorem MvFormalGroup.nilEval_eq_adicEval_of_pow_succ_eq_bot
    {B : Type} [CommRing B] {σ : Type} [Fintype σ] [DecidableEq σ]
    {B' : Type} [CommRing B'] [Algebra B B'] (J : Ideal B') (n : ℕ) (hJ : J ^ (n + 1) = ⊥)
    (φ : MvPowerSeries σ B) (s : σ → B') (hs : ∀ i, s i ∈ J) :
    MvFormalGroup.nilEval n φ s = MvFormalGroup.adicEval J s φ := by p2m_exact_reverting @_root_.FermatProofs.S_MvFormalGroup_nilEval_eq_adicEval_of_pow_succ_eq_bot.solution
end
section
namespace FermatProofs.S_MvFormalGroup_iterate_nilMul_sub_natCast_mul_mem_pow

set_option autoImplicit false

open MvPowerSeries

namespace MvFormalGroup
p2m_export "MvFormalGroup" "nilEval nilMul coeff_single_inl toPowerSeries coeff_single_inr constantCoeff_eq_zero"
namespace KatzFG
p2m_open "MvFormalGroup"

variable {B : Type} [CommRing B] {B' : Type} [CommRing B'] [Algebra B B']

theorem prod_pow_mem_pow {σ : Type} [Fintype σ] (I : Ideal B') (a : σ → B') (ha : ∀ i, a i ∈ I) (d : σ →₀ ℕ) :
    ∏ i, a i ^ d i ∈ I ^ (∑ i, d i) := by
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Ideal.prod_mem_prod fun i _ => Ideal.pow_mem_pow (ha i) _

theorem finsupp_trichotomy {σ : Type} [Fintype σ] [DecidableEq σ] (d : σ →₀ ℕ) :
    d = 0 ∨ (∃ j, d = Finsupp.single j 1) ∨ 2 ≤ ∑ i, d i := by
  classical
  by_cases h0 : d = 0
  · exact Or.inl h0
  right
  obtain ⟨j, hj⟩ : ∃ j, d j ≠ 0 := by
    by_contra h; push_neg at h; exact h0 (Finsupp.ext fun i => by simpa using h i)
  by_cases h1 : d = Finsupp.single j 1
  · exact Or.inl ⟨j, h1⟩
  right

  have hsplit : ∑ i, d i = d j + ∑ i ∈ Finset.univ.erase j, d i :=
    (Finset.add_sum_erase Finset.univ (fun i => d i) (Finset.mem_univ j)).symm
  rcases Nat.lt_or_ge (d j) 2 with hlt | hge
  · have hdj : d j = 1 := by omega
    obtain ⟨j', hj'ne, hj'⟩ : ∃ j', j' ≠ j ∧ d j' ≠ 0 := by
      by_contra h; push_neg at h
      apply h1
      ext i
      by_cases hij : i = j
      · subst hij; simp [hdj]
      · rw [Finsupp.single_apply, if_neg (Ne.symm hij)]
        exact h i hij
    have : d j' ≤ ∑ i ∈ Finset.univ.erase j, d i :=
      Finset.single_le_sum (f := fun i => d i) (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨hj'ne, Finset.mem_univ _⟩)
    omega
  · have : 0 ≤ ∑ i ∈ Finset.univ.erase j, d i := Nat.zero_le _
    omega

theorem aeval_sub_linear_mem {σ : Type} [Fintype σ] [DecidableEq σ] (J : Ideal B') (k : ℕ) (hk : 1 ≤ k)
    (a : σ → B') (ha : ∀ i, a i ∈ J ^ k) (P : MvPolynomial σ B) :
    MvPolynomial.aeval a P -
      (algebraMap B B' (P.coeff 0) + ∑ j, algebraMap B B' (P.coeff (Finsupp.single j 1)) * a j) ∈ J ^ (2 * k) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial d c =>
      rcases finsupp_trichotomy d with rfl | ⟨j, rfl⟩ | hd
      ·
        have h1 : ∀ j : σ, (MvPolynomial.monomial (0 : σ →₀ ℕ) c).coeff (Finsupp.single j 1) = 0 := fun j => by
          rw [CompatibilityTheory.MvPolynomial.coeff_monomial, if_neg (Finsupp.single_ne_zero.mpr one_ne_zero).symm]
        rw [MvPolynomial.aeval_monomial, Finsupp.prod_zero_index, mul_one, CompatibilityTheory.MvPolynomial.coeff_monomial, if_pos rfl,
          Finset.sum_eq_zero (fun j _ => by rw [h1 j, map_zero, zero_mul]), add_zero, sub_self]
        exact Submodule.zero_mem _
      ·
        have h0 : (MvPolynomial.monomial (Finsupp.single j 1) c).coeff 0 = 0 := by
          rw [CompatibilityTheory.MvPolynomial.coeff_monomial, if_neg (Finsupp.single_ne_zero.mpr one_ne_zero)]
        have h1 : ∀ j' : σ, (MvPolynomial.monomial (Finsupp.single j 1) c).coeff (Finsupp.single j' 1) =
            if j' = j then c else 0 := fun j' => by
          rw [CompatibilityTheory.MvPolynomial.coeff_monomial]
          by_cases h : j' = j
          · subst h; simp
          · rw [if_neg, if_neg h]
            intro hh; exact h ((Finsupp.single_left_injective one_ne_zero) hh).symm
        have hsum : ∑ j', algebraMap B B' ((MvPolynomial.monomial (Finsupp.single j 1) c).coeff (Finsupp.single j' 1)) * a j' =
            algebraMap B B' c * a j := by
          rw [Finset.sum_eq_single j]
          · rw [h1, if_pos rfl]
          · intro j' _ hne; rw [h1, if_neg hne, map_zero, zero_mul]
          · intro h; exact absurd (Finset.mem_univ j) h
        have hprod : (Finsupp.single j 1).prod (fun i k => a i ^ k) = a j := by
          rw [Finsupp.prod_single_index] <;> simp
        rw [MvPolynomial.aeval_monomial, hprod, h0, map_zero, zero_add, hsum, sub_self]
        exact Submodule.zero_mem _
      ·
        have h0 : (MvPolynomial.monomial d c).coeff 0 = 0 := by
          rw [CompatibilityTheory.MvPolynomial.coeff_monomial, if_neg]
          rintro rfl; simp at hd
        have h1 : ∀ j : σ, (MvPolynomial.monomial d c).coeff (Finsupp.single j 1) = 0 := fun j => by
          rw [CompatibilityTheory.MvPolynomial.coeff_monomial, if_neg]
          rintro rfl; simp at hd
        simp only [h0, h1, map_zero, zero_mul, Finset.sum_const_zero, add_zero, sub_zero]
        rw [MvPolynomial.aeval_monomial, Finsupp.prod_pow]
        apply Ideal.mul_mem_left
        have hmem := prod_pow_mem_pow (J ^ k) a ha d
        rw [← pow_mul] at hmem
        exact Ideal.pow_le_pow_right (by nlinarith) hmem
  | add p q hp hq =>
      have := J ^ (2 * k) |>.add_mem hp hq
      convert this using 1
      simp only [map_add, CompatibilityTheory.MvPolynomial.coeff_add, Finset.sum_add_distrib, add_mul]
      ring

theorem nilEval_sub_linear_mem {σ : Type} [Fintype σ] [DecidableEq σ] (J : Ideal B') (ν : ℕ) (hJ : J ^ (ν + 1) = ⊥)
    (k : ℕ) (hk : 1 ≤ k) (φ : MvPowerSeries σ B) (hφ : MvPowerSeries.constantCoeff φ = 0)
    (a : σ → B') (ha : ∀ i, a i ∈ J ^ k) :
    nilEval ν φ a - ∑ j, algebraMap B B' (MvPowerSeries.coeff (Finsupp.single j 1) φ) * a j ∈ J ^ (2 * k) := by
  classical
  have main := aeval_sub_linear_mem J k hk a ha
    (MvPowerSeries.trunc' B (Finsupp.equivFunOnFinite.symm fun _ : σ => ν) φ)
  have h0 : (MvPowerSeries.trunc' B (Finsupp.equivFunOnFinite.symm fun _ : σ => ν) φ).coeff 0 = 0 := by
    rw [CompatibilityTheory.MvPowerSeries.coeff_trunc', if_pos (show (0 : σ →₀ ℕ) ≤ _ from fun i => Nat.zero_le _)]; exact hφ
  rw [h0, map_zero, zero_add] at main
  unfold nilEval
  rcases Nat.eq_zero_or_pos ν with hν | hν
  ·
    subst hν
    rw [zero_add, pow_one] at hJ
    have hJk : J ^ k = ⊥ := by rw [hJ, ← Ideal.zero_eq_bot, zero_pow (by omega)]
    have ha0 : ∀ j, a j = 0 := fun j => by simpa [hJk] using ha j
    simp only [ha0, mul_zero, Finset.sum_const_zero, sub_zero] at main ⊢
    exact main
  · have h1 : ∀ j, (MvPowerSeries.trunc' B (Finsupp.equivFunOnFinite.symm fun _ : σ => ν) φ).coeff (Finsupp.single j 1) =
        MvPowerSeries.coeff (Finsupp.single j 1) φ := fun j => by
      rw [CompatibilityTheory.MvPowerSeries.coeff_trunc', if_pos]
      intro i
      rw [Finsupp.single_apply]
      show (if j = i then 1 else 0) ≤ (Finsupp.equivFunOnFinite.symm fun _ : σ => ν) i
      rw [Finsupp.coe_equivFunOnFinite_symm]
      split_ifs <;> omega
    simp only [h1] at main
    exact main

variable {g : ℕ}

theorem nilMul_sub_add_mem (F : MvFormalGroup g B) (J : Ideal B') (ν : ℕ) (hJ : J ^ (ν + 1) = ⊥) (k : ℕ) (hk : 1 ≤ k)
    (s t : Fin g → B') (hs : ∀ i, s i ∈ J ^ k) (ht : ∀ i, t i ∈ J ^ k) (i : Fin g) :
    F.nilMul ν s t i - (s i + t i) ∈ J ^ (2 * k) := by
  classical
  have hst : ∀ x : Fin g ⊕ Fin g, Sum.elim s t x ∈ J ^ k := by rintro (j | j); exacts [hs j, ht j]
  have key := nilEval_sub_linear_mem J ν hJ k hk (F.toPowerSeries i) (F.constantCoeff_eq_zero i) (Sum.elim s t) hst
  have hlin : ∑ x : Fin g ⊕ Fin g, algebraMap B B' (MvPowerSeries.coeff (Finsupp.single x 1) (F.toPowerSeries i)) *
      Sum.elim s t x = s i + t i := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, F.coeff_single_inl, F.coeff_single_inr]
    simp [apply_ite (algebraMap B B'), Finset.sum_ite_eq, ite_mul]
  rw [hlin] at key
  exact key

theorem iterate_mem_and_sub_mem (F : MvFormalGroup g B) (J : Ideal B') (ν : ℕ) (hJ : J ^ (ν + 1) = ⊥) (k : ℕ)
    (hk : 1 ≤ k) (s : Fin g → B') (hs : ∀ i, s i ∈ J ^ k) (m : ℕ) :
    (∀ i, ((fun t : Fin g → B' => F.nilMul ν t s)^[m] 0) i ∈ J ^ k) ∧
    (∀ i, ((fun t : Fin g → B' => F.nilMul ν t s)^[m] 0) i - (m : B') * s i ∈ J ^ (k + 1)) := by
  have hpow : J ^ (2 * k) ≤ J ^ (k + 1) := Ideal.pow_le_pow_right (by omega)
  have hpow' : J ^ (k + 1) ≤ J ^ k := Ideal.pow_le_pow_right (by omega)
  induction m with
  | zero =>
      refine ⟨fun i => ?_, fun i => ?_⟩
      · simp
      · simp
  | succ m ih =>
      obtain ⟨ih1, ih2⟩ := ih
      have hstep : ∀ i, ((fun t : Fin g → B' => F.nilMul ν t s)^[m + 1] 0) i =
          F.nilMul ν ((fun t : Fin g → B' => F.nilMul ν t s)^[m] 0) s i := fun i => by
        rw [Function.iterate_succ_apply']
      refine ⟨fun i => ?_, fun i => ?_⟩
      · rw [hstep]
        have h := nilMul_sub_add_mem F J ν hJ k hk _ s ih1 hs i
        have : F.nilMul ν ((fun t : Fin g → B' => F.nilMul ν t s)^[m] 0) s i =
            (F.nilMul ν ((fun t : Fin g → B' => F.nilMul ν t s)^[m] 0) s i -
              (((fun t : Fin g → B' => F.nilMul ν t s)^[m] 0) i + s i)) +
            (((fun t : Fin g → B' => F.nilMul ν t s)^[m] 0) i + s i) := by ring
        rw [this]
        exact (J ^ k).add_mem (hpow' (hpow h)) ((J ^ k).add_mem (ih1 i) (hs i))
      · rw [hstep]
        have h := nilMul_sub_add_mem F J ν hJ k hk _ s ih1 hs i
        have : F.nilMul ν ((fun t : Fin g → B' => F.nilMul ν t s)^[m] 0) s i - ((m + 1 : ℕ) : B') * s i =
            (F.nilMul ν ((fun t : Fin g → B' => F.nilMul ν t s)^[m] 0) s i -
              (((fun t : Fin g → B' => F.nilMul ν t s)^[m] 0) i + s i)) +
            ((((fun t : Fin g → B' => F.nilMul ν t s)^[m] 0) i) - (m : B') * s i) := by push_cast; ring
        rw [this]
        exact (J ^ (k + 1)).add_mem (hpow h) (ih2 i)

end MvFormalGroup.KatzFG

open MvFormalGroup.KatzFG in
theorem solution
    {B : Type} [CommRing B] {g : ℕ} (F : MvFormalGroup g B)
    {B' : Type} [CommRing B'] [Algebra B B'] (J : Ideal B') (ν : ℕ) (hJ : J ^ (ν + 1) = ⊥)
    (k : ℕ) (hk : 1 ≤ k) (s : Fin g → B') (hs : ∀ i, s i ∈ J ^ k) (m : ℕ) (i : Fin g) :
    ((fun t : Fin g → B' => F.nilMul ν t s)^[m] 0) i - (m : B') * s i ∈ J ^ (k + 1) := by
  exact (iterate_mem_and_sub_mem F J ν hJ k hk s hs m).2 i
end S_MvFormalGroup_iterate_nilMul_sub_natCast_mul_mem_pow
end FermatProofs
end
section

set_option autoImplicit false

open MvFormalGroup

theorem MvFormalGroup.iterate_nilMul_sub_natCast_mul_mem_pow
    {B : Type} [CommRing B] {g : ℕ} (F : MvFormalGroup g B)
    {B' : Type} [CommRing B'] [Algebra B B'] (J : Ideal B') (ν : ℕ) (hJ : J ^ (ν + 1) = ⊥)
    (k : ℕ) (hk : 1 ≤ k) (s : Fin g → B') (hs : ∀ i, s i ∈ J ^ k) (m : ℕ) (i : Fin g) :
    ((fun t : Fin g → B' => F.nilMul ν t s)^[m] 0) i - (m : B') * s i ∈ J ^ (k + 1) := by p2m_exact_reverting @_root_.FermatProofs.S_MvFormalGroup_iterate_nilMul_sub_natCast_mul_mem_pow.solution
end
section
namespace FermatProofs.S_MvFormalGroup_nilEval_subst_of_mem

set_option autoImplicit false

open MvPowerSeries

namespace N2Aux

theorem prod_pow_eq_zero {σ : Type} {B' : Type} [CommRing B'] (J : Ideal B') (n : ℕ) (hJ : J ^ (n + 1) = ⊥)
    (s : σ → B') (hs : ∀ i, s i ∈ J) (d : σ →₀ ℕ) (hd : n + 1 ≤ d.degree) :
    (d.prod fun i e => s i ^ e) = 0 := by
  classical
  have hmem : (d.prod fun i e => s i ^ e) ∈ J ^ d.degree := by
    rw [Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum]
    exact Ideal.prod_mem_prod fun i _ => Ideal.pow_mem_pow (hs i) _
  have h2 := Ideal.pow_le_pow_right hd hmem
  rwa [hJ, Submodule.mem_bot] at h2

theorem hasEval {σ : Type} [Fintype σ] {B' : Type} [CommRing B'] [TopologicalSpace B'] (J : Ideal B') (n : ℕ) (hJ : J ^ (n + 1) = ⊥)
    (s : σ → B') (hs : ∀ i, s i ∈ J) : MvPowerSeries.HasEval s := by
  refine ⟨fun i => IsNilpotent.isTopologicallyNilpotent ⟨n + 1, ?_⟩, ?_⟩
  · have := Ideal.pow_mem_pow (hs i) (n + 1)
    rwa [hJ, Submodule.mem_bot] at this
  · rw [Filter.cofinite_eq_bot]; exact Filter.tendsto_bot

theorem nilEval_eq_eval₂ {σ : Type} [Fintype σ] [DecidableEq σ] {B B' : Type} [CommRing B] [CommRing B'] [Algebra B B']
    [UniformSpace B] [DiscreteUniformity B] [UniformSpace B'] [DiscreteUniformity B']
    (J : Ideal B') (n : ℕ) (hJ : J ^ (n + 1) = ⊥) (s : σ → B') (hs : ∀ i, s i ∈ J) (χ : MvPowerSeries σ B) :
    MvFormalGroup.nilEval n χ s = MvPowerSeries.eval₂ (algebraMap B B') s χ := by
  classical
  have ha := hasEval J n hJ s hs
  set N : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => n with hN
  have hNi : ∀ i, N i = n := fun i => by rw [hN]; simp

  have hout : ∀ d : σ →₀ ℕ, ¬ d ≤ N → (d.prod fun i e => s i ^ e) = 0 := by
    intro d hd
    apply prod_pow_eq_zero J n hJ s hs d
    obtain ⟨i, hi⟩ : ∃ i, n + 1 ≤ d i := by
      by_contra h
      push Not at h
      exact hd fun i => by rw [hNi]; exact Nat.lt_succ_iff.mp (h i)
    calc n + 1 ≤ d i := hi
      _ ≤ d.degree := by
        rw [Finsupp.degree_eq_sum]
        exact Finset.single_le_sum (fun j _ => Nat.zero_le (d j)) (Finset.mem_univ i)

  rw [MvPowerSeries.eval₂_eq_tsum continuous_of_discreteTopology ha χ,
    tsum_eq_sum (s := Finset.Iic N) (fun d hd => by
      rw [Finset.mem_Iic] at hd
      rw [hout d hd, mul_zero])]

  unfold MvFormalGroup.nilEval
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  rw [← hN]
  have hsupp : (MvPowerSeries.trunc' B N χ).support ⊆ Finset.Iic N := by
    intro d hd
    rw [Finset.mem_Iic]
    by_contra h
    rw [MvPolynomial.mem_support_iff, MvPowerSeries.coeff_trunc', if_neg h] at hd
    exact hd rfl
  rw [Finset.sum_subset hsupp (fun d _ hd => by
    rw [MvPolynomial.notMem_support_iff.mp hd, map_zero, zero_mul])]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Finset.mem_Iic] at hd
  rw [MvPowerSeries.coeff_trunc', if_pos hd]
  rfl

end N2Aux

theorem solution
    {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
    {B B' : Type} [CommRing B] [CommRing B'] [Algebra B B']
    (J : Ideal B') (n : ℕ) (hJ : J ^ (n + 1) = ⊥) (s : τ → B') (hs : ∀ i, s i ∈ J)
    (φ : σ → MvPowerSeries τ B) (hφ : ∀ j, MvPowerSeries.constantCoeff (φ j) = 0) (ψ : MvPowerSeries σ B) :
    (∀ j, MvFormalGroup.nilEval n (φ j) s ∈ J) ∧
    MvFormalGroup.nilEval n (MvPowerSeries.subst φ ψ) s =
      MvFormalGroup.nilEval n ψ (fun j => MvFormalGroup.nilEval n (φ j) s) := by
  classical
  letI : UniformSpace B' := ⊥
  letI : UniformSpace B := ⊥
  have hsub : MvPowerSeries.HasSubst φ := MvPowerSeries.hasSubst_of_constantCoeff_zero hφ
  have ha := N2Aux.hasEval J n hJ s hs

  have hin : ∀ j, MvFormalGroup.nilEval n (φ j) s ∈ J := by
    intro j
    unfold MvFormalGroup.nilEval
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
    refine Ideal.sum_mem _ fun d hd => ?_
    by_cases hd0 : d = 0
    · subst hd0
      exfalso
      rw [MvPolynomial.mem_support_iff, MvPowerSeries.coeff_trunc'] at hd
      simp only [zero_le, if_true] at hd
      exact hd (by simpa [MvPowerSeries.coeff_zero_eq_constantCoeff_apply] using hφ j)
    · obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
        by_contra h; push Not at h; exact hd0 (Finsupp.ext h)
      apply Ideal.mul_mem_left
      have hi' : i ∈ d.support := Finsupp.mem_support_iff.mpr hi
      rw [← Finset.mul_prod_erase _ _ hi']
      exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem J (hs i) (d i) (Nat.pos_of_ne_zero hi))
  refine ⟨hin, ?_⟩
  rw [N2Aux.nilEval_eq_eval₂ J n hJ s hs, N2Aux.nilEval_eq_eval₂ J n hJ _ hin,
    MvPowerSeries.eval₂_subst hsub ha ψ]
  congr 1
  funext j
  exact (N2Aux.nilEval_eq_eval₂ J n hJ s hs (φ j)).symm
end S_MvFormalGroup_nilEval_subst_of_mem
end FermatProofs
end
section

set_option autoImplicit false

open MvPowerSeries

theorem MvFormalGroup.nilEval_subst_of_mem
    {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
    {B B' : Type} [CommRing B] [CommRing B'] [Algebra B B']
    (J : Ideal B') (n : ℕ) (hJ : J ^ (n + 1) = ⊥) (s : τ → B') (hs : ∀ i, s i ∈ J)
    (φ : σ → MvPowerSeries τ B) (hφ : ∀ j, MvPowerSeries.constantCoeff (φ j) = 0) (ψ : MvPowerSeries σ B) :
    (∀ j, MvFormalGroup.nilEval n (φ j) s ∈ J) ∧
    MvFormalGroup.nilEval n (MvPowerSeries.subst φ ψ) s =
      MvFormalGroup.nilEval n ψ (fun j => MvFormalGroup.nilEval n (φ j) s) := by p2m_exact_reverting @_root_.FermatProofs.S_MvFormalGroup_nilEval_subst_of_mem.solution
end
section
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_nsmul_pow_eq_one_of_isInfinitesimal

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian

namespace KatzInfinitesimalNsmulVanishing

variable {R : Type} [CommRing R] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of R)}

theorem nsmul_add (G : RelativeGroupLaw R f) {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of R))
    (m k : ℕ) (x : SchemeHomOver t f) :
    G.nsmul t (m + k) x = G.mul t (G.nsmul t m x) (G.nsmul t k x) := by
  induction k with
  | zero => rw [Nat.add_zero, G.nsmul_zero, G.mul_one]
  | succ k ih => rw [Nat.add_succ, G.nsmul_succ, G.nsmul_succ, ih, G.mul_assoc]

theorem nsmul_mul (G : RelativeGroupLaw R f) {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of R))
    (m k : ℕ) (x : SchemeHomOver t f) :
    G.nsmul t (m * k) x = G.nsmul t k (G.nsmul t m x) := by
  induction k with
  | zero => rw [Nat.mul_zero, G.nsmul_zero, G.nsmul_zero]
  | succ k ih => rw [Nat.mul_succ, nsmul_add, ih, G.nsmul_succ]

theorem eq_one_of_mul_self (G : RelativeGroupLaw R f) {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of R))
    (a : SchemeHomOver t f) (h : G.mul t a a = a) : a = G.one t := by
  calc a = G.mul t (G.one t) a := (G.one_mul t a).symm
    _ = G.mul t (G.mul t (G.inv t a) a) a := by rw [G.inv_mul_cancel]
    _ = G.mul t (G.inv t a) (G.mul t a a) := by rw [G.mul_assoc]
    _ = G.mul t (G.inv t a) a := by rw [h]
    _ = G.one t := G.inv_mul_cancel t a

end KatzInfinitesimalNsmulVanishing

theorem solution
    {B : Type} [CommRing B] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of B)} (L : RelativeGroupLaw B f)
    {g : ℕ} (F : MvFormalGroup g B) (θ : RelativeGroupLaw.FormalCoordinates f g) (hθ : L.IsFormalCoordinates F θ)
    {B' : Type} [CommRing B'] [Algebra B B'] (N : ℕ) (hN : (N : B') = 0)
    (J : Ideal B') (μ : ℕ) (hJ : J ^ (μ + 1) = ⊥)
    (P : SchemeHomOver (Scheme.specOver (𝒪 := B) B') f) (hP : L.IsInfinitesimal J P) :
    L.nsmul (Scheme.specOver (𝒪 := B) B') (N ^ μ) P = L.one (Scheme.specOver (𝒪 := B) B') := by
  classical
  obtain ⟨hnat, hkey⟩ := hθ
  obtain ⟨hinto, hinj, honto, hhom⟩ := hkey B' J μ hJ

  have hclos : ∀ u v : Fin g → B', (∀ i, u i ∈ J) → (∀ i, v i ∈ J) → ∀ i, F.nilMul μ u v i ∈ J := by
    intro u v hu hv i
    have hsum : ∀ x : Fin g ⊕ Fin g, Sum.elim u v x ∈ J := by
      rintro (x | x)
      · exact hu x
      · exact hv x
    exact (MvFormalGroup.nilEval_subst_of_mem J μ hJ (Sum.elim u v) hsum F.toPowerSeries F.constantCoeff_eq_zero
      (0 : MvPowerSeries (Fin g) B)).1 i
  have hzero : ∀ i, (0 : Fin g → B') i ∈ J := fun _ => J.zero_mem
  have hθ0 : θ B' (0 : Fin g → B') = L.one (Scheme.specOver (𝒪 := B) B') := by
    have h00 : F.nilMul μ (0 : Fin g → B') 0 = 0 := by
      funext i

      have hb : ((⊥ : Ideal B') ^ (μ + 1)) = ⊥ := by
        rw [← Ideal.zero_eq_bot, zero_pow (Nat.succ_ne_zero μ)]
      have := (MvFormalGroup.nilEval_subst_of_mem (⊥ : Ideal B') μ hb (Sum.elim (0 : Fin g → B') 0)
        (by rintro (x | x) <;> simp) F.toPowerSeries F.constantCoeff_eq_zero (0 : MvPowerSeries (Fin g) B)).1 i
      show MvFormalGroup.nilEval μ (F.toPowerSeries i) (Sum.elim (0 : Fin g → B') 0) = 0
      have e0 : (Sum.elim (0 : Fin g → B') (0 : Fin g → B')) = 0 := by
        funext x; rcases x with x | x <;> rfl
      rw [e0]; simpa using this
    have h := hhom (0 : Fin g → B') 0 hzero hzero
    rw [h00] at h
    exact KatzInfinitesimalNsmulVanishing.eq_one_of_mul_self L (Scheme.specOver (𝒪 := B) B') _ h.symm

  have hiterJ : ∀ s : Fin g → B', (∀ i, s i ∈ J) → ∀ m i, ((fun u : Fin g → B' => F.nilMul μ u s)^[m] (0 : Fin g → B')) i ∈ J := by
    intro s hs m
    induction m with
    | zero => intro i; simp
    | succ m ih =>
        intro i
        rw [Function.iterate_succ_apply']
        exact hclos _ _ ih hs i
  have hA : ∀ s : Fin g → B', (∀ i, s i ∈ J) → ∀ m,
      L.nsmul (Scheme.specOver (𝒪 := B) B') m (θ B' s) = θ B' ((fun u : Fin g → B' => F.nilMul μ u s)^[m] (0 : Fin g → B')) := by
    intro s hs m
    induction m with
    | zero => rw [L.nsmul_zero, Function.iterate_zero_apply, hθ0]
    | succ m ih =>
        rw [L.nsmul_succ, ih, Function.iterate_succ_apply', hhom _ _ (hiterJ s hs m) hs]

  obtain ⟨s, hsJ, hsP⟩ := honto P hP
  have hC : ∀ j, ∃ sj : Fin g → B', (∀ i, sj i ∈ J ^ (j + 1)) ∧ θ B' sj = L.nsmul (Scheme.specOver (𝒪 := B) B') (N ^ j) P := by
    intro j
    induction j with
    | zero => exact ⟨s, fun i => by simpa using hsJ i, by rw [pow_zero, L.nsmul_one_apply, hsP]⟩
    | succ j ih =>
        obtain ⟨sj, hsj, hθsj⟩ := ih
        have hsjJ : ∀ i, sj i ∈ J := fun i => Ideal.pow_le_self (Nat.succ_ne_zero j) (hsj i)
        refine ⟨(fun u : Fin g → B' => F.nilMul μ u sj)^[N] (0 : Fin g → B'), fun i => ?_, ?_⟩
        · have hfg := MvFormalGroup.iterate_nilMul_sub_natCast_mul_mem_pow F J μ hJ (j + 1) (Nat.succ_le_succ (Nat.zero_le j))
            sj hsj N i
          rw [hN, zero_mul, sub_zero] at hfg
          exact hfg
        · rw [← hA sj hsjJ N, hθsj, ← KatzInfinitesimalNsmulVanishing.nsmul_mul, pow_succ]
  obtain ⟨sμ, hsμ, hθsμ⟩ := hC μ
  have hs0 : sμ = 0 := by
    funext i
    have := hsμ i
    rw [hJ, Submodule.mem_bot] at this
    exact this
  rw [← hθsμ, hs0, hθ0]
end S_GoodReductionJacobian_RelativeGroupLaw_nsmul_pow_eq_one_of_isInfinitesimal
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian

theorem GoodReductionJacobian.RelativeGroupLaw.nsmul_pow_eq_one_of_isInfinitesimal
    {B : Type} [CommRing B] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of B)} (L : RelativeGroupLaw B f)
    {g : ℕ} (F : MvFormalGroup g B) (θ : RelativeGroupLaw.FormalCoordinates f g) (hθ : L.IsFormalCoordinates F θ)
    {B' : Type} [CommRing B'] [Algebra B B'] (N : ℕ) (hN : (N : B') = 0)
    (J : Ideal B') (μ : ℕ) (hJ : J ^ (μ + 1) = ⊥)
    (P : SchemeHomOver (Scheme.specOver (𝒪 := B) B') f) (hP : L.IsInfinitesimal J P) :
    L.nsmul (Scheme.specOver (𝒪 := B) B') (N ^ μ) P = L.one (Scheme.specOver (𝒪 := B) B') := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_nsmul_pow_eq_one_of_isInfinitesimal.solution
end
section
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_nsmul_pow_eq_one_of_isInfinitesimal_of_smooth

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

noncomputable section

namespace FormalGroupAlongUnit

variable {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R')

abbrev specToBase (C : Type) [CommRing C] [Algebra R' C] : Spec (CommRingCat.of C) ⟶ Spec (CommRingCat.of R) :=
  Spec.map (CommRingCat.ofHom ((algebraMap R' C).comp φ))

theorem specOver_comp (C : Type) [CommRing C] [Algebra R' C] :
    Scheme.specOver (𝒪 := R') C ≫ Spec.map (CommRingCat.ofHom φ) = specToBase φ C := by
  show Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]

section Congr

variable {S : Type} [CommRing S] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of S)} (L : RelativeGroupLaw S f)

theorem one_val_congr {T : Scheme.{0}} {t t' : T ⟶ Spec (CommRingCat.of S)} (h : t = t') :
    (L.one t).1 = (L.one t').1 := by
  subst h; rfl

theorem mul_val_congr {T : Scheme.{0}} {t t' : T ⟶ Spec (CommRingCat.of S)} (h : t = t')
    (P Q : SchemeHomOver t f) (P' Q' : SchemeHomOver t' f) (hP : P.1 = P'.1) (hQ : Q.1 = Q'.1) :
    (L.mul t P Q).1 = (L.mul t' P' Q').1 := by
  subst h
  obtain rfl : P = P' := Subtype.ext hP
  obtain rfl : Q = Q' := Subtype.ext hQ
  rfl

theorem eq_one_of_mul_self {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of S)) (x : SchemeHomOver t f)
    (hx : L.mul t x x = x) : x = L.one t := by
  calc x = L.mul t (L.one t) x := (L.one_mul t x).symm
    _ = L.mul t (L.mul t (L.inv t x) x) x := by rw [L.inv_mul_cancel]
    _ = L.mul t (L.inv t x) (L.mul t x x) := by rw [L.mul_assoc]
    _ = L.mul t (L.inv t x) x := by rw [hx]
    _ = L.one t := L.inv_mul_cancel t x

theorem isInfinitesimal_iff_val {C : Type} [CommRing C] [Algebra S C] (J : Ideal C)
    (P : SchemeHomOver (Scheme.specOver (𝒪 := S) C) f) :
    L.IsInfinitesimal J P ↔
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) ≫ P.1 =
        (L.one (Scheme.specOver (𝒪 := S) (C ⧸ J))).1 :=
  ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

theorem specMap_mk_comp_specOver {C : Type} [CommRing C] [Algebra S C] (J : Ideal C) :
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) ≫ Scheme.specOver (𝒪 := S) C =
      Scheme.specOver (𝒪 := S) (C ⧸ J) :=
  Scheme.specMap_algHom_comp_specOver (Ideal.Quotient.mkₐ S J)

end Congr

section Nil

variable {C : Type} [CommRing C]

theorem exists_pow_succ_eq_bot {J : Ideal C} (hJ : IsNilpotent J) : ∃ n : ℕ, J ^ (n + 1) = ⊥ := by
  obtain ⟨n, hn⟩ := hJ
  exact ⟨n, by rw [pow_succ, hn, zero_mul]; rfl⟩

theorem isNilpotent_of_mem {J : Ideal C} (hJ : IsNilpotent J) {x : C} (hx : x ∈ J) : IsNilpotent x := by
  obtain ⟨n, hn⟩ := hJ
  refine ⟨n, ?_⟩
  have : x ^ n ∈ J ^ n := Ideal.pow_mem_pow hx n
  rw [hn] at this
  exact (Submodule.mem_bot C).1 this

theorem isNilpotent_span_range {n : ℕ} (s : Fin n → C) (hs : ∀ i, IsNilpotent (s i)) :
    IsNilpotent (Ideal.span (Set.range s)) := by
  classical
  have hle : Ideal.span (Set.range s) ≤ (⊥ : Ideal C).radical := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    obtain ⟨k, hk⟩ := hs i
    exact ⟨k, by rw [hk]; exact Submodule.zero_mem _⟩
  obtain ⟨k, hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hle
    (Submodule.fg_span (Set.finite_range s))
  exact ⟨k, le_bot_iff.1 hk⟩

theorem isAdicComplete_of_isNilpotent (J : Ideal C) (hJ : IsNilpotent J) : IsAdicComplete J C := by
  obtain ⟨n, hn⟩ := hJ
  haveI : IsHausdorff J C := ⟨fun x hx => by
    have := hx n
    rw [hn] at this
    simpa [SModEq.zero] using this⟩
  haveI : IsPrecomplete J C := ⟨fun {f} hf => ⟨f n, fun m => by
    by_cases hm : m ≤ n
    · exact hf hm
    · push Not at hm
      have h1 : f n ≡ f m [SMOD (J ^ n • ⊤ : Submodule C C)] := hf hm.le
      have h2 : (J ^ m • ⊤ : Submodule C C) = ⊥ := by
        rw [show m = n + (m - n) by omega, pow_add, hn, zero_mul]; simp
      have h3 : (J ^ n • ⊤ : Submodule C C) = ⊥ := by rw [hn]; simp
      rw [h2]; rw [h3] at h1
      exact h1.symm⟩⟩
  exact ⟨⟩

theorem aeval_mem_of_coeff_zero {S : Type} [CommRing S] [Algebra S C] {σ : Type} (J : Ideal C)
    (p : MvPolynomial σ S) (hp : p.coeff 0 = 0) (a : σ → C) (ha : ∀ i, a i ∈ J) : MvPolynomial.aeval a p ∈ J := by
  classical
  rw [p.as_sum, map_sum]
  refine Ideal.sum_mem _ fun d _ => ?_
  rw [MvPolynomial.aeval_monomial]
  by_cases hd0 : d = 0
  · subst hd0
    (unfold MvPolynomial.coeff at *; (rw [hp, map_zero, zero_mul]))
    exact J.zero_mem
  · obtain ⟨s, hs⟩ : ∃ s, d s ≠ 0 := by
      by_contra h
      push Not at h
      exact hd0 (Finsupp.ext fun s => by simpa using h s)
    refine Ideal.mul_mem_left _ _ ?_
    rw [Finsupp.prod, ← Finset.mul_prod_erase _ _ (Finsupp.mem_support_iff.mpr hs)]
    refine Ideal.mul_mem_right _ _ ?_
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hs
    rw [hk, pow_succ]
    exact Ideal.mul_mem_left _ _ (ha s)

theorem nilEval_mem {S : Type} [CommRing S] [Algebra S C] {σ : Type} [Fintype σ] [DecidableEq σ] (J : Ideal C)
    (n : ℕ) (φ : MvPowerSeries σ S) (hφ : MvPowerSeries.constantCoeff φ = 0) (a : σ → C) (ha : ∀ i, a i ∈ J) :
    MvFormalGroup.nilEval n φ a ∈ J := by
  unfold MvFormalGroup.nilEval
  refine aeval_mem_of_coeff_zero J _ ?_ a ha
  rw [CompatibilityTheory.MvPowerSeries.coeff_trunc', if_pos (Finsupp.le_def.2 fun _ => Nat.zero_le _),
    MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hφ]

end Nil

section Transport

variable {A A' : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of R)} {f' : A' ⟶ Spec (CommRingCat.of R')}
  (g : A' ⟶ A) (hg : IsPullback g f' f (Spec.map (CommRingCat.ofHom φ)))

include hg in
theorem ext_of_comp_eq {T : Scheme.{0}} {t : T ⟶ Spec (CommRingCat.of R')} (P Q : SchemeHomOver t f')
    (h : P.1 ≫ g = Q.1 ≫ g) : P = Q :=
  Subtype.ext (hg.hom_ext h (by rw [P.2, Q.2]))

def down {C : Type} [CommRing C] [Algebra R' C] (P : SchemeHomOver (Scheme.specOver (𝒪 := R') C) f') :
    SchemeHomOver (specToBase φ C) f :=
  ⟨P.1 ≫ g, by rw [Category.assoc, hg.w, ← Category.assoc, P.2, specOver_comp]⟩

@[scoped simp] theorem down_val {C : Type} [CommRing C] [Algebra R' C]
    (P : SchemeHomOver (Scheme.specOver (𝒪 := R') C) f') : (down φ g hg P).1 = P.1 ≫ g := rfl

def up {C : Type} [CommRing C] [Algebra R' C] (P : SchemeHomOver (specToBase φ C) f) :
    SchemeHomOver (Scheme.specOver (𝒪 := R') C) f' :=
  ⟨hg.lift P.1 (Scheme.specOver (𝒪 := R') C) (by rw [P.2, specOver_comp]), hg.lift_snd _ _ _⟩

@[scoped simp] theorem up_val_comp {C : Type} [CommRing C] [Algebra R' C] (P : SchemeHomOver (specToBase φ C) f) :
    (up φ g hg P).1 ≫ g = P.1 :=
  hg.lift_fst _ _ _

theorem up_down {C : Type} [CommRing C] [Algebra R' C] (P : SchemeHomOver (Scheme.specOver (𝒪 := R') C) f') :
    up φ g hg (down φ g hg P) = P :=
  ext_of_comp_eq φ g hg _ _ (by rw [up_val_comp, down_val])

variable (L : RelativeGroupLaw R f) (L' : RelativeGroupLaw R' f')

def IsMulCompatible : Prop :=
  ∀ {T : Scheme.{0}} (t' : T ⟶ Spec (CommRingCat.of R')) (P Q : SchemeHomOver t' f'),
    (L'.mul t' P Q).1 ≫ g =
      (L.mul (t' ≫ Spec.map (CommRingCat.ofHom φ))
        ⟨P.1 ≫ g, by rw [Category.assoc, hg.w, ← Category.assoc, P.2]⟩
        ⟨Q.1 ≫ g, by rw [Category.assoc, hg.w, ← Category.assoc, Q.2]⟩).1

variable {L L'}

theorem one_val_comp (hmul : IsMulCompatible φ g hg L L') {T : Scheme.{0}} (t' : T ⟶ Spec (CommRingCat.of R')) :
    (L'.one t').1 ≫ g = (L.one (t' ≫ Spec.map (CommRingCat.ofHom φ))).1 := by
  have h := hmul t' (L'.one t') (L'.one t')
  rw [L'.mul_one] at h
  have hx := eq_one_of_mul_self L _
    (⟨(L'.one t').1 ≫ g, by rw [Category.assoc, hg.w, ← Category.assoc, (L'.one t').2]⟩ :
      SchemeHomOver (t' ≫ Spec.map (CommRingCat.ofHom φ)) f)
    (Subtype.ext h.symm)
  exact congrArg Subtype.val hx

theorem quotBase_eq (C : Type) [CommRing C] [Algebra R' C] (J : Ideal C) :
    Spec.map (CommRingCat.ofHom ((Ideal.Quotient.mk J).comp ((algebraMap R' C).comp φ))) =
      Scheme.specOver (𝒪 := R') (C ⧸ J) ≫ Spec.map (CommRingCat.ofHom φ) := by
  rw [specOver_comp]

end Transport

section Bridge

variable {A A' : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of R)} {f' : A' ⟶ Spec (CommRingCat.of R')}
  {L : RelativeGroupLaw R f} {L' : RelativeGroupLaw R' f'}
  {g : A' ⟶ A} {hg : IsPullback g f' f (Spec.map (CommRingCat.ofHom φ))}
  {n : ℕ} {F : MvFormalGroup n R'}
  (θ : ∀ (C : Type) [CommRing C] [Algebra R' C] (J : Ideal C) [IsAdicComplete J C],
    F.Points C J → SchemeHomOver (specToBase φ C) f)

def IsKernelOfReductionData (L : RelativeGroupLaw R f) (F : MvFormalGroup n R')
    (θ : ∀ (C : Type) [CommRing C] [Algebra R' C] (J : Ideal C) [IsAdicComplete J C],
      F.Points C J → SchemeHomOver (specToBase φ C) f) : Prop :=
  ∀ (C : Type) [CommRing C] [Algebra R' C] (J : Ideal C) [IsAdicComplete J C], IsNilpotent J →
    Function.Injective (θ C J) ∧
    (∀ x : F.Points C J,
      (∀ j, x.val j ∈ J) ↔
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) ≫ (θ C J x).1 =
          (L.one (Spec.map (CommRingCat.ofHom
            ((Ideal.Quotient.mk J).comp ((algebraMap R' C).comp φ))))).1) ∧
    (∀ P : SchemeHomOver (specToBase φ C) f,
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) ≫ P.1 =
          (L.one (Spec.map (CommRingCat.ofHom
            ((Ideal.Quotient.mk J).comp ((algebraMap R' C).comp φ))))).1 →
        P ∈ Set.range (θ C J)) ∧
    (∀ x y : F.Points C J, θ C J (x + y) = L.mul (specToBase φ C) (θ C J x) (θ C J y)) ∧
    (∀ (C' : Type) [CommRing C'] [Algebra R' C'] (J' : Ideal C') [IsAdicComplete J' C'], IsNilpotent J' →
      ∀ (φ : C →ₐ[R'] C') (x : F.Points C J) (x' : F.Points C' J'),
        (∀ j, x'.val j = φ (x.val j)) → (θ C' J' x').1 = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ (θ C J x).1)

variable {θ}

theorem apply_val_eq_of_val_eq (H : IsKernelOfReductionData φ L F θ) (C : Type) [CommRing C] [Algebra R' C]
    (J₁ J₂ : Ideal C) [IsAdicComplete J₁ C] [IsAdicComplete J₂ C] (h₁ : IsNilpotent J₁) (h₂ : IsNilpotent J₂)
    (x₁ : F.Points C J₁) (x₂ : F.Points C J₂) (hx : x₁.val = x₂.val) : (θ C J₁ x₁).1 = (θ C J₂ x₂).1 := by
  obtain ⟨-, -, -, -, hnat⟩ := H C J₂ h₂
  have h := hnat C J₁ h₁ (AlgHom.id R' C) x₂ x₁ (fun j => by rw [hx]; rfl)
  rw [h]
  show Spec.map (CommRingCat.ofHom (RingHom.id C)) ≫ _ = _
  rw [CommRingCat.ofHom_id]
  show Spec.map (𝟙 (CommRingCat.of C)) ≫ _ = _
  rw [Spec.map_id, Category.id_comp]

def tuplePoint {C : Type} [CommRing C] (s : Fin n → C) : F.Points C (Ideal.span (Set.range s)) :=
  ⟨s, fun i => Ideal.le_radical (Ideal.subset_span ⟨i, rfl⟩)⟩

open Classical in

def eta (g : A' ⟶ A) (hg : IsPullback g f' f (Spec.map (CommRingCat.ofHom φ)))
    (L' : RelativeGroupLaw R' f')
    (θ : ∀ (C : Type) [CommRing C] [Algebra R' C] (J : Ideal C) [IsAdicComplete J C],
      F.Points C J → SchemeHomOver (specToBase φ C) f) :
    RelativeGroupLaw.FormalCoordinates f' n :=
  fun C _ _ s =>
    if h : ∀ i, IsNilpotent (s i) then
      up φ g hg (@θ C _ _ (Ideal.span (Set.range s))
        (isAdicComplete_of_isNilpotent _ (isNilpotent_span_range s h)) (tuplePoint s))
    else L'.one _

theorem eta_of_isNilpotent {C : Type} [CommRing C] [Algebra R' C] (s : Fin n → C) (h : ∀ i, IsNilpotent (s i)) :
    eta φ g hg L' θ C s =
      up φ g hg (@θ C _ _ (Ideal.span (Set.range s))
        (isAdicComplete_of_isNilpotent _ (isNilpotent_span_range s h)) (tuplePoint s)) := by
  unfold eta
  rw [dif_pos h]

theorem eta_val_comp (H : IsKernelOfReductionData φ L F θ) {C : Type} [CommRing C] [Algebra R' C]
    (J : Ideal C) [IsAdicComplete J C] (hJ : IsNilpotent J) (s : Fin n → C) (hs : ∀ i, s i ∈ J) :
    (eta φ g hg L' θ C s).1 ≫ g = (θ C J ⟨s, fun i => Ideal.le_radical (hs i)⟩).1 := by
  have h : ∀ i, IsNilpotent (s i) := fun i => isNilpotent_of_mem hJ (hs i)
  rw [eta_of_isNilpotent φ s h, up_val_comp]
  exact @apply_val_eq_of_val_eq R R' _ _ φ A f L n F θ H C _ _ _ J
    (isAdicComplete_of_isNilpotent _ (isNilpotent_span_range s h)) _ (isNilpotent_span_range s h) hJ _ _ rfl

theorem isFormalCoordinates_eta (H : IsKernelOfReductionData φ L F θ) (hmul : IsMulCompatible φ g hg L L') :
    L'.IsFormalCoordinates F (eta φ g hg L' θ) := by
  refine ⟨?_, ?_⟩
  ·
    intro C _ _ C' _ _ ψ s hs
    have hs' : ∀ i, IsNilpotent ((ψ ∘ s) i) := fun i => (hs i).map ψ
    haveI i1 := isAdicComplete_of_isNilpotent _ (isNilpotent_span_range s hs)
    haveI i2 := isAdicComplete_of_isNilpotent _ (isNilpotent_span_range _ hs')
    apply ext_of_comp_eq φ g hg
    rw [GoodReductionJacobian.schemeHomOverComp_coe, Category.assoc,
      eta_val_comp φ H _ (isNilpotent_span_range s hs) s (fun i => Ideal.subset_span ⟨i, rfl⟩),
      eta_val_comp φ H _ (isNilpotent_span_range _ hs') (ψ ∘ s) (fun i => Ideal.subset_span ⟨i, rfl⟩)]
    obtain ⟨-, -, -, -, hnat⟩ := H C _ (isNilpotent_span_range s hs)
    exact hnat C' _ (isNilpotent_span_range _ hs') ψ _ _ (fun j => rfl)
  · intro C _ _ J k hJ
    have hJn : IsNilpotent J := ⟨k + 1, hJ⟩
    haveI := isAdicComplete_of_isNilpotent J hJn
    obtain ⟨hinj, ha, honto, hadd, -⟩ := H C J hJn
    refine ⟨?_, ?_, ?_, ?_⟩
    ·
      intro s hs
      rw [isInfinitesimal_iff_val]
      apply hg.hom_ext
      · rw [Category.assoc, eta_val_comp φ H J hJn s hs, (ha _).1 hs, one_val_comp φ g hg hmul]
        exact one_val_congr L (quotBase_eq φ C J)
      · rw [Category.assoc, (eta φ g hg L' θ C s).2, (L'.one (Scheme.specOver (𝒪 := R') (C ⧸ J))).2,
          specMap_mk_comp_specOver]
    ·
      intro s t hs ht hst
      have h := congrArg (fun P : SchemeHomOver _ f' => P.1 ≫ g) hst
      simp only [eta_val_comp φ H J hJn s hs, eta_val_comp φ H J hJn t ht] at h
      exact congrArg MvFormalGroup.Points.val (hinj (Subtype.ext h))
    ·
      intro P hP
      have hPval := (isInfinitesimal_iff_val (L := L') J P).1 hP
      have hd : Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) ≫ (down φ g hg P).1 =
          (L.one (Spec.map (CommRingCat.ofHom
            ((Ideal.Quotient.mk J).comp ((algebraMap R' C).comp φ))))).1 := by
        rw [down_val, ← Category.assoc, hPval, one_val_comp φ g hg hmul]
        exact one_val_congr L (quotBase_eq φ C J).symm
      obtain ⟨x, hx⟩ := honto (down φ g hg P) hd
      have hxJ : ∀ j, x.val j ∈ J := (ha x).2 (by rw [hx]; exact hd)
      refine ⟨x.val, hxJ, ?_⟩
      apply ext_of_comp_eq φ g hg
      rw [eta_val_comp φ H J hJn x.val hxJ, ← down_val φ g hg P, ← hx]
    ·
      intro s t hs ht
      have hst : ∀ i, F.nilMul k s t i ∈ J :=
        fun i => nilEval_mem J k _ (F.constantCoeff_eq_zero i) _ (by rintro (j | j); exacts [hs j, ht j])
      apply ext_of_comp_eq φ g hg
      have hm := hmul (Scheme.specOver (𝒪 := R') C) (eta φ g hg L' θ C s) (eta φ g hg L' θ C t)
      rw [eta_val_comp φ H J hJn _ hst, hm]
      have hpt : (⟨F.nilMul k s t, fun i => Ideal.le_radical (hst i)⟩ : F.Points C J) =
          ⟨s, fun i => Ideal.le_radical (hs i)⟩ + ⟨t, fun i => Ideal.le_radical (ht i)⟩ := by
        apply MvFormalGroup.Points.ext
        funext i
        rw [MvFormalGroup.Points.val_add]
        exact MvFormalGroup.nilEval_eq_adicEval_of_pow_succ_eq_bot J k hJ _ _
          (by rintro (j | j); exacts [hs j, ht j])
      rw [hpt, hadd]
      apply mul_val_congr
      · exact (specOver_comp φ C).symm
      · exact (eta_val_comp φ H J hJn s hs).symm
      · exact (eta_val_comp φ H J hJn t ht).symm

theorem isFormalGroupAlong (H : IsKernelOfReductionData φ L F θ) (hmul : IsMulCompatible φ g hg L L') :
    L'.IsFormalGroupAlong F :=
  ⟨eta φ g hg L' θ, isFormalCoordinates_eta φ H hmul⟩

end Bridge

end FormalGroupAlongUnit
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_nsmul_pow_eq_one_of_isInfinitesimal_of_smooth.FormalGroupAlongUnit"

namespace NsmulCompatibility

variable {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R')
variable {A A' : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of R)} {f' : A' ⟶ Spec (CommRingCat.of R')}
  (g : A' ⟶ A) (hg : IsPullback g f' f (Spec.map (CommRingCat.ofHom φ)))
  {L : RelativeGroupLaw R f} {L' : RelativeGroupLaw R' f'}

theorem nsmul_val_comp (hmul : FormalGroupAlongUnit.IsMulCompatible φ g hg L L') {T : Scheme.{0}}
    (t' : T ⟶ Spec (CommRingCat.of R')) (k : ℕ) (P : SchemeHomOver t' f') :
    (L'.nsmul t' k P).1 ≫ g =
      (L.nsmul (t' ≫ Spec.map (CommRingCat.ofHom φ)) k
        ⟨P.1 ≫ g, by rw [Category.assoc, hg.w, ← Category.assoc, P.2]⟩).1 := by
  induction k with
  | zero =>
      rw [L'.nsmul_zero, L.nsmul_zero]
      exact FormalGroupAlongUnit.one_val_comp φ g hg hmul t'
  | succ k ih =>
      rw [L'.nsmul_succ, L.nsmul_succ, hmul t' _ _]
      exact FormalGroupAlongUnit.mul_val_congr L rfl _ _ _ _ ih rfl

omit φ g hg in
theorem nsmul_val_congr {S : Type} [CommRing S] {X : Scheme.{0}} {h : X ⟶ Spec (CommRingCat.of S)}
    (G : RelativeGroupLaw S h) {T : Scheme.{0}} {t t' : T ⟶ Spec (CommRingCat.of S)} (e : t = t') (k : ℕ)
    (P : SchemeHomOver t h) (P' : SchemeHomOver t' h) (hP : P.1 = P'.1) :
    (G.nsmul t k P).1 = (G.nsmul t' k P').1 := by
  subst e
  obtain rfl : P = P' := Subtype.ext hP
  rfl

end NsmulCompatibility
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_nsmul_pow_eq_one_of_isInfinitesimal_of_smooth.FormalGroupAlongUnit"

section Piece

variable {B : Type} [CommRing B] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of B)} (L : RelativeGroupLaw B f)

theorem piece (hc : L.IsCommutative)
    (Bᵢ : Type) [CommRing Bᵢ] [Algebra B Bᵢ]
    {n : ℕ} (F : MvFormalGroup n Bᵢ)
    (θ : ∀ (C : Type) [CommRing C] [Algebra Bᵢ C] (J : Ideal C) [IsAdicComplete J C],
      F.Points C J → SchemeHomOver (FormalGroupAlongUnit.specToBase (algebraMap B Bᵢ) C) f)
    (H : FormalGroupAlongUnit.IsKernelOfReductionData (algebraMap B Bᵢ) L F θ)
    {B' : Type} [CommRing B'] [Algebra B B'] (N : ℕ) (hN : (N : B') = 0)
    (J : Ideal B') (μ : ℕ) (hJ : J ^ (μ + 1) = ⊥)
    (P : SchemeHomOver (Scheme.specOver (𝒪 := B) B') f) (hP : L.IsInfinitesimal J P)
    (B'ᵢ : Type) [CommRing B'ᵢ] [Algebra Bᵢ B'ᵢ] (loc : B' →+* B'ᵢ)
    (hloc : (algebraMap Bᵢ B'ᵢ).comp (algebraMap B Bᵢ) = loc.comp (algebraMap B B')) :
    Spec.map (CommRingCat.ofHom loc) ≫ (L.nsmul (Scheme.specOver (𝒪 := B) B') (N ^ μ) P).1 =
      Spec.map (CommRingCat.ofHom loc) ≫ (L.one (Scheme.specOver (𝒪 := B) B')).1 := by
  classical

  let ι : Spec (CommRingCat.of Bᵢ) ⟶ Spec (CommRingCat.of B) := Spec.map (CommRingCat.ofHom (algebraMap B Bᵢ))
  let g : pullback f ι ⟶ A := pullback.fst f ι
  have hg : IsPullback g (RelativeGroupLaw.baseChangeStr ι f) f (Spec.map (CommRingCat.ofHom (algebraMap B Bᵢ))) :=
    IsPullback.of_hasPullback f ι
  let L' : RelativeGroupLaw Bᵢ (RelativeGroupLaw.baseChangeStr ι f) := L.baseChange ι
  have hmul : FormalGroupAlongUnit.IsMulCompatible (algebraMap B Bᵢ) g hg L L' := fun t' Q Q' =>
    congrArg Subtype.val (RelativeGroupLaw.baseChangePointToBase_mul ι L t' Q Q')

  have hθ' : L'.IsFormalCoordinates F (FormalGroupAlongUnit.eta (algebraMap B Bᵢ) g hg L' θ) :=
    FormalGroupAlongUnit.isFormalCoordinates_eta (algebraMap B Bᵢ) (hg := hg) (θ := θ) H @hmul

  have hbase : Spec.map (CommRingCat.ofHom loc) ≫ Scheme.specOver (𝒪 := B) B' = FormalGroupAlongUnit.specToBase (algebraMap B Bᵢ) B'ᵢ := by
    show Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← hloc]
  let Pᵢ : SchemeHomOver (FormalGroupAlongUnit.specToBase (algebraMap B Bᵢ) B'ᵢ) f :=
    ⟨Spec.map (CommRingCat.ofHom loc) ≫ P.1, by rw [Category.assoc, P.2, hbase]⟩
  let P' : SchemeHomOver (Scheme.specOver (𝒪 := Bᵢ) B'ᵢ) (RelativeGroupLaw.baseChangeStr ι f) :=
    FormalGroupAlongUnit.up (algebraMap B Bᵢ) g hg Pᵢ
  have hP'g : P'.1 ≫ g = Spec.map (CommRingCat.ofHom loc) ≫ P.1 := FormalGroupAlongUnit.up_val_comp (algebraMap B Bᵢ) g hg Pᵢ

  let Jᵢ : Ideal B'ᵢ := J.map loc
  have hJᵢ : Jᵢ ^ (μ + 1) = ⊥ := by
    show (J.map loc) ^ (μ + 1) = ⊥
    rw [← Ideal.map_pow, hJ, Ideal.map_bot]
  have hNᵢ : (N : B'ᵢ) = 0 := by
    rw [← map_natCast loc N, hN, map_zero]

  have hbase2 : Scheme.specOver (𝒪 := Bᵢ) B'ᵢ ≫ Spec.map (CommRingCat.ofHom (algebraMap B Bᵢ)) =
      Spec.map (CommRingCat.ofHom loc) ≫ Scheme.specOver (𝒪 := B) B' := by
    rw [hbase]; exact FormalGroupAlongUnit.specOver_comp (algebraMap B Bᵢ) B'ᵢ

  let q : B' ⧸ J →+* B'ᵢ ⧸ Jᵢ := Ideal.quotientMap Jᵢ loc Ideal.le_comap_map
  have hq : (Ideal.Quotient.mk Jᵢ).comp loc = q.comp (Ideal.Quotient.mk J) := (Ideal.quotientMap_comp_mk _).symm

  have hP' : L'.IsInfinitesimal Jᵢ P' := by
    rw [FormalGroupAlongUnit.isInfinitesimal_iff_val]
    have hPval : Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) ≫ P.1 =
        (L.one (Scheme.specOver (𝒪 := B) (B' ⧸ J))).1 := (FormalGroupAlongUnit.isInfinitesimal_iff_val L J P).1 hP
    apply hg.hom_ext
    ·
      rw [Category.assoc, hP'g, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hq,
        CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, hPval,
        FormalGroupAlongUnit.one_val_comp (algebraMap B Bᵢ) g hg hmul]
      have h1 := congrArg Subtype.val
        (L.one_natural (Scheme.specOver (𝒪 := B) (B' ⧸ J)) _ (Spec.map (CommRingCat.ofHom q)) rfl)
      rw [GoodReductionJacobian.schemeHomOverComp_coe] at h1
      rw [h1]
      apply FormalGroupAlongUnit.one_val_congr

      show Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
      simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 2
      rw [← Ideal.Quotient.mk_comp_algebraMap, ← Ideal.Quotient.mk_comp_algebraMap, RingHom.comp_assoc, hloc]
      conv_rhs => rw [← RingHom.comp_assoc, hq]
      exact (RingHom.comp_assoc _ _ _).symm
    ·
      rw [Category.assoc, P'.2, (L'.one _).2]
      exact Scheme.specMap_algHom_comp_specOver (Ideal.Quotient.mkₐ Bᵢ Jᵢ)

  have key := GoodReductionJacobian.RelativeGroupLaw.nsmul_pow_eq_one_of_isInfinitesimal
    L' F (FormalGroupAlongUnit.eta (algebraMap B Bᵢ) g hg L' θ) hθ' N hNᵢ Jᵢ μ hJᵢ P' hP'
  have k1 := congrArg (fun Q : SchemeHomOver (Scheme.specOver (𝒪 := Bᵢ) B'ᵢ) _ => Q.1 ≫ g) key
  rw [NsmulCompatibility.nsmul_val_comp (algebraMap B Bᵢ) g hg hmul, FormalGroupAlongUnit.one_val_comp (algebraMap B Bᵢ) g hg hmul] at k1

  have hn := congrArg Subtype.val
    (L.nsmul_natural (Scheme.specOver (𝒪 := B) B') _ (Spec.map (CommRingCat.ofHom loc)) rfl (N ^ μ) P)
  have ho := congrArg Subtype.val
    (L.one_natural (Scheme.specOver (𝒪 := B) B') _ (Spec.map (CommRingCat.ofHom loc)) rfl)
  rw [GoodReductionJacobian.schemeHomOverComp_coe] at hn ho
  rw [NsmulCompatibility.nsmul_val_congr L hbase2 (N ^ μ) _
      (GoodReductionJacobian.schemeHomOverComp (Spec.map (CommRingCat.ofHom loc)) rfl P)
      (by rw [GoodReductionJacobian.schemeHomOverComp_coe]; exact hP'g)] at k1
  rw [hn, ho, k1]
  exact FormalGroupAlongUnit.one_val_congr L hbase2

end Piece
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_nsmul_pow_eq_one_of_isInfinitesimal_of_smooth.FormalGroupAlongUnit"

theorem solution
    {B : Type} [CommRing B] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of B)} (L : RelativeGroupLaw B f)
    (hc : L.IsCommutative) (hf : Smooth f)
    {B' : Type} [CommRing B'] [Algebra B B'] (N : ℕ) (hN : (N : B') = 0)
    (J : Ideal B') (μ : ℕ) (hJ : J ^ (μ + 1) = ⊥)
    (P : SchemeHomOver (Scheme.specOver (𝒪 := B) B') f) (hP : L.IsInfinitesimal J P) :
    L.nsmul (Scheme.specOver (𝒪 := B) B') (N ^ μ) P = L.one (Scheme.specOver (𝒪 := B) B') := by
  classical
  obtain ⟨n, a, hspan, hloc⟩ :=
    GoodReductionJacobian.RelativeGroupLaw.exists_mvFormalGroup_kernelOfReduction_of_smooth L hc hf

  have hspan' : Ideal.span (Set.range (fun i => algebraMap B B' (a i))) = ⊤ := by
    have h := congrArg (Ideal.map (algebraMap B B')) hspan
    rw [Ideal.map_span, Ideal.map_top, ← Set.range_comp] at h
    exact h
  apply Subtype.ext
  refine (Scheme.affineOpenCoverOfSpanRangeEqTop (R := CommRingCat.of B') _ hspan').openCover.hom_ext _ _
    fun i => ?_

  let Bᵢ := Localization.Away (a i)
  let B'ᵢ := Localization.Away (algebraMap B B' (a i))
  obtain ⟨d, F, θ, -, H, -, -⟩ := hloc i Bᵢ
  have hu : IsUnit (((algebraMap B' B'ᵢ).comp (algebraMap B B')) (a i)) :=
    IsLocalization.Away.algebraMap_isUnit (algebraMap B B' (a i))
  let ψ : Bᵢ →+* B'ᵢ := IsLocalization.Away.lift (a i) hu
  letI : Algebra Bᵢ B'ᵢ := ψ.toAlgebra
  have hcomp : (algebraMap Bᵢ B'ᵢ).comp (algebraMap B Bᵢ) = (algebraMap B' B'ᵢ).comp (algebraMap B B') :=
    IsLocalization.Away.lift_comp (a i) hu
  exact piece L hc Bᵢ F θ H N hN J μ hJ P hP B'ᵢ (algebraMap B' B'ᵢ) hcomp
end
end S_GoodReductionJacobian_RelativeGroupLaw_nsmul_pow_eq_one_of_isInfinitesimal_of_smooth
end FermatProofs
end
section
attribute [-instance] MvFormalGroup.Points.instNeg MvFormalGroup.Points.instZero MvFormalGroup.Points.instAdd MvFormalGroup.Points.instAddCommGroup MvFormalGroup.Points.instAddGroup MvFormalGroup.Hom.instNeg MvFormalGroup.End.instAddCommGroup MvFormalGroup.Hom.instAddCommGroup MvFormalGroup.End.instRing MvFormalGroup.End.instMonoid MvFormalGroup.End.instSemiring MvFormalGroup.End.instAddCommMonoid MvFormalGroup.Hom.instZero MvFormalGroup.Hom.instAdd MvFormalGroup.Hom.instAddCommMonoid CerednikDrinfeld.ShimuraCurveModel.instFieldComplex CerednikDrinfeld.ShimuraCurveModel.isCurveOverC CerednikDrinfeld.ShimuraCurveModel.essFiniteTypeF CerednikDrinfeld.ShimuraCurveModel.instFieldF CerednikDrinfeld.ShimuraCurveModel.instAlgebraGeometric CerednikDrinfeld.ShimuraCurveModel.instAlgebraOverComplex CerednikDrinfeld.ShimuraCurveModel.instFieldGeometric CerednikDrinfeld.ShimuraCurveModel.essFiniteTypeC CerednikDrinfeld.ShimuraCurveModel.instFiniteTors CerednikDrinfeld.ShimuraCurveModel.isCurveOverF CerednikDrinfeld.ShimuraCurveModel.essFiniteTypeBar CerednikDrinfeld.ShimuraCurveModel.isCurveOverBar CerednikDrinfeld.ShimuraCurveModel.instAlgebraF IsDedekindDomain.HeightOneSpectrum.instAlgebraRatAdicCompletion IsDedekindDomain.HeightOneSpectrum.instModuleRatAdicCompletion AlgebraicCurve.Place.instIsScalarTowerSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Divisor.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instSMulAlgEquiv AlgebraicCurve.Place.instIsPrincipalIdealRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instIsDiscreteValuationRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Pic0.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instAlgebraSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instMulActionAlgEquiv AlgebraicCurve.Pic0.instSMulAlgEquiv AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupPic0
attribute [-instance] AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupDivisor AlgebraicCurve.Pic0.instModuleZModTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instDistribMulActionTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instSMulTorsion AlgebraicCurve.SemilinearAut.instMulActionSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instSMulCommClassZModTorsion AlgebraicCurve.SemilinearAut.instMulSemiringActionSubtypeProdRingAutMemSubgroup AlgebraicCurve.IsCurveOver.instNontrivialKaehler AlgebraicCurve.IsCurveOver.instFreeKaehler AlgebraicCurve.IsCurveOver.toHasPrincipalDivisors AlgebraicCurve.IsCurveOver.instFiniteResidue CerednikDrinfeld.TwoPlaceTorsionDatum.instAddCommGroup CerednikDrinfeld.TwoPlaceTorsionDatum.instFinite CerednikDrinfeld.JPrimeTorsionDatum.instAddCommGroup CerednikDrinfeld.JPrimeTorsionDatum.instFinite instDecEqAlgebraicClosureRat WeierstrassCurve.Affine.Point.instDistribMulActionAlgEquiv WeierstrassCurve.Affine.Point.instModuleZModTorsionBy WeierstrassCurve.Affine.Point.instSMulTorsionBy WeierstrassCurve.Affine.Point.instDistribMulActionTorsionBy WeierstrassCurve.Affine.Point.instSMulAlgEquiv WeierstrassCurve.Affine.Point.instSMulCommClassAlgEquivZModTorsionBy
attribute [-simp] MvFormalGroup.Points.mk.injEq MvFormalGroup.Points.mk.sizeOf_spec MvFormalGroup.Hom.toPowerSeries_sub MvFormalGroup.linearPartHom_intCast MvFormalGroup.constantCoeff_negSeries MvFormalGroup.toPowerSeries_invHom MvFormalGroup.linearPartHom_neg MvFormalGroup.End.toPowerSeries_sub MvFormalGroup.End.toPowerSeries_neg MvFormalGroup.constantCoeff_invSeries MvFormalGroup.negApprox_zero MvFormalGroup.Hom.toPowerSeries_neg MvFormalGroup.Hom.toPowerSeries_neg' MvFormalGroup.linearPartHom_apply MvFormalGroup.linearPart_zero MvFormalGroup.linearPart_X MvFormalGroup.End.toPowerSeries_mul MvFormalGroup.Hom.toPowerSeries_add MvFormalGroup.End.toPowerSeries_add MvFormalGroup.End.toPowerSeries_one MvFormalGroup.End.toPowerSeries_zero MvFormalGroup.Hom.toPowerSeries_zero MvFormalGroup.linearPartHom_natCast MvFormalGroup.Hom.toPowerSeries_zero' MvFormalGroup.End.toPowerSeries_natCast GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_symm_restrict NeronModelInfra.schemeHomOverComp_id_left NeronModelInfra.schemeHomOverComp_id_right NeronModelInfra.schemeHomOverId_coe NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_apply NeronModelInfra.NeronModelPropertyBundle.restrict_endExtensionEquiv_symm NeronModelInfra.schemeHomOverComp_coe NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst
attribute [-simp] NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe CerednikDrinfeld.ShimuraCurveModel.ModuliWitness.mk.injEq CerednikDrinfeld.QM.mapPt_coe CerednikDrinfeld.QM.FakeEllipticCurve.mk.injEq CerednikDrinfeld.QM.FakeEllipticCurve.mk.sizeOf_spec CerednikDrinfeld.ShimuraCurveModel.ModuliWitness.mk.sizeOf_spec GoodReductionJacobian.RelativePic0Candidate.mk.sizeOf_spec GoodReductionJacobian.Pic0PointsComparison.mk.injEq JacobianVarietyScheme.JacobianSchemeData.mk.injEq GoodReductionJacobian.Pic0PointsComparison.mk.sizeOf_spec JacobianVarietyScheme.JacobianSchemeData.mk.sizeOf_spec GoodReductionJacobian.RelativePic0Candidate.mk.injEq CerednikDrinfeld.ShimuraCurveModel.mk.injEq CerednikDrinfeld.ShimuraCurveModel.coe_torsionHecke_apply CerednikDrinfeld.ShimuraCurveModel.galJ_apply CerednikDrinfeld.ShimuraCurveModel.heckeGenJ_apply CerednikDrinfeld.ShimuraCurveModel.coe_torsionGal_apply CerednikDrinfeld.ShimuraCurveModel.mk.sizeOf_spec CerednikDrinfeld.ShimuraCurveModel.signTwist_heckeGen CerednikDrinfeld.ShimuraCurveModel.coe_restrictTors_apply Submodule.finiteAdeleEvalAt_tmul
attribute [-simp] Submodule.val_finiteIdeleDiagonal_apply QuaternionAlgebra.reducedNorm_coe QuaternionAlgebra.reducedNorm_one₂ QuaternionAlgebra.reducedTrace_mk QuaternionAlgebra.reducedNorm_mk QuaternionAlgebra.reducedNorm_neg QuaternionAlgebra.reducedNorm_zero₅ QuaternionAlgebra.reducedNorm_star ModularCurve.UniformizedHeckeCurve.mk.sizeOf_spec ModularCurve.UniformizedHeckeCurve.mk.injEq ModularCurve.ComplexPlaceCorrespondence.mk.injEq ModularCurve.ComplexPlaceCorrespondence.mk.sizeOf_spec ModularCurve.qExpand_coeff_mul ModularCurve.qExpandₐ_apply ModularCurve.jExpansionLevel_one ModularCurve.qExpand_single ModularCurve.dedekindPsi_one ModularCurve.ModularPolynomialData.mk.sizeOf_spec ModularCurve.evalAtJ_X ModularCurve.ModularPolynomialData.mk.injEq ModularCurve.constantCoeff_jNum ModularCurve.constantCoeff_eisenstein4 ModularCurve.qExpand_C ModularCurve.coeff_jQExpansion_neg_one ModularCurve.constantCoeff_jNumeratorSeriesRat ModularCurve.coeffEmb_coeff ModularCurve.coeffMap_coeff ModularCurve.coeffMap_id ModularCurve.coeffMap_single AlgebraicCurve.Place.mk.injEq AlgebraicCurve.Divisor.degree_single AlgebraicCurve.Divisor.smul_single AlgebraicCurve.Place.smul_toValuationSubring AlgebraicCurve.Place.heightOneSpectrum_asIdeal AlgebraicCurve.Place.coe_algebraMap AlgebraicCurve.Place.ord_one AlgebraicCurve.Place.coe_smulRingEquiv_apply AlgebraicCurve.Pic0.coe_degZeroSMulHom AlgebraicCurve.Place.deg_smul AlgebraicCurve.Pic0.mk_zero
attribute [-simp] AlgebraicCurve.Place.mk.sizeOf_spec AlgebraicCurve.Divisor.degree_smul AlgebraicCurve.Pic0.mk_add AlgebraicCurve.Place.ord_zero AlgebraicCurve.Place.ofHeightOneSpectrum_toValuationSubring ModularForm.val_heckeDiagMatrix ModularForm.heckeU_zero ModularForm.heckeU_zero_left ModularForm.heckeT_zero ModularForm.val_heckeMatrix ModularForm.heckeMatrix_zero ModularForm.heckeT_zero_left ModularForm.heckeDiagMatrix_zero ModularForm.val_upperTriangularGL AlgebraicCurve.SemilinearAut.toRingAut_inv AlgebraicCurve.SemilinearAut.smul_def AlgebraicCurve.SemilinearAut.smul_single AlgebraicCurve.SemilinearAut.smul_toValuationSubring AlgebraicCurve.SemilinearAut.baseAut_inv AlgebraicCurve.SemilinearAut.baseAut_ofAlgAut AlgebraicCurve.SemilinearAut.toRingAut_ofAlgAut AlgebraicCurve.SemilinearAut.torsionRep_apply AlgebraicCurve.SemilinearAut.toRingAut_one AlgebraicCurve.SemilinearAut.deg_smul AlgebraicCurve.SemilinearAut.degree_smul AlgebraicCurve.SemilinearAut.coe_degZeroSMulHom AlgebraicCurve.SemilinearAut.baseAut_mul AlgebraicCurve.SemilinearAut.coe_smulValuationSubringEquiv_apply AlgebraicCurve.SemilinearAut.baseAut_one AlgebraicCurve.SemilinearAut.ofAlgAut_smul AlgebraicCurve.SemilinearAut.coe_torsion_smul AlgebraicCurve.SemilinearAut.toRingAut_mul CerednikDrinfeld.TwoPlaceTorsionDatum.snd_T CerednikDrinfeld.TwoPlaceTorsionDatum.snd_toric CerednikDrinfeld.TwoPlaceTorsionDatum.mk.injEq CerednikDrinfeld.TwoPlaceTorsionDatum.fst_T CerednikDrinfeld.TwoPlaceTorsionDatum.mk.sizeOf_spec CerednikDrinfeld.TwoPlaceTorsionDatum.fst_D CerednikDrinfeld.TwoPlaceTorsionDatum.snd_D CerednikDrinfeld.TwoPlaceTorsionDatum.fst_toric
attribute [-simp] ModularCurve.aeval_heckeGen ModularCurve.coe_mTorsionGaloisRep_apply ModularCurve.eisensteinSystem_of_dvd ModularCurve.eisensteinSystem_of_not_dvd FreyPackage.mk.sizeOf_spec FreyPackage.mk.injEq WeierstrassCurve.Affine.Point.galoisRepModuleEnd_apply

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian

theorem GoodReductionJacobian.RelativeGroupLaw.nsmul_pow_eq_one_of_isInfinitesimal_of_smooth
    {B : Type} [CommRing B] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of B)} (L : RelativeGroupLaw B f)
    (hc : L.IsCommutative) (hf : Smooth f)
    {B' : Type} [CommRing B'] [Algebra B B'] (N : ℕ) (hN : (N : B') = 0)
    (J : Ideal B') (μ : ℕ) (hJ : J ^ (μ + 1) = ⊥)
    (P : SchemeHomOver (Scheme.specOver (𝒪 := B) B') f) (hP : L.IsInfinitesimal J P) :
    L.nsmul (Scheme.specOver (𝒪 := B) B') (N ^ μ) P = L.one (Scheme.specOver (𝒪 := B) B') := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_nsmul_pow_eq_one_of_isInfinitesimal_of_smooth.solution
end
