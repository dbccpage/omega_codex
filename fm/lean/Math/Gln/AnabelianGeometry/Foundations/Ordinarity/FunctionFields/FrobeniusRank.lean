import Mathlib
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.Hypotheses

universe u

namespace PadicSections
namespace Z
open PadicSections.B PadicSections.O

section
variable {k F : Type u} [Field k] [Field F] [Algebra k F] (q : ℕ) [Fact q.Prime] [CharP k q]
  [CharP F q] [PerfectRing k q]

open Polynomial IntermediateField

private lemma poly_dec (x : F) (p : k[X]) : ∃ l : Fin q → IntermediateField.adjoin k {x},
    aeval x p = ∑ j : Fin q, ((l j : F)) ^ q * x ^ (j : ℕ) := by
  have hq : 0 < q := (Fact.out : q.Prime).pos
  induction p using Polynomial.induction_on' with
  | add p1 p2 h1 h2 =>
    obtain ⟨l1, e1⟩ := h1
    obtain ⟨l2, e2⟩ := h2
    refine ⟨l1 + l2, ?_⟩
    rw [map_add, e1, e2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Pi.add_apply, IntermediateField.coe_add, add_pow_char, add_mul]
  | monomial m c =>
    have hmem : algebraMap k F ((frobeniusEquiv k q).symm c) * x ^ (m / q) ∈
        IntermediateField.adjoin k {x} :=
      mul_mem (IntermediateField.algebraMap_mem _ _)
        (pow_mem (IntermediateField.mem_adjoin_simple_self k x) _)
    refine ⟨Pi.single ⟨m % q, Nat.mod_lt _ hq⟩ ⟨_, hmem⟩, ?_⟩
    rw [Finset.sum_eq_single ⟨m % q, Nat.mod_lt _ hq⟩]
    · rw [Pi.single_eq_same, aeval_monomial]
      change _ = (algebraMap k F ((frobeniusEquiv k q).symm c) * x ^ (m / q)) ^ q * x ^ (m % q)
      rw [mul_pow, ← map_pow, frobeniusEquiv_symm_pow_p, ← pow_mul, mul_assoc, ← pow_add,
        Nat.div_add_mod']
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj, IntermediateField.coe_zero, zero_pow hq.ne', zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h

private lemma kappa_dec (x : F) (κ : IntermediateField.adjoin k {x}) :
    ∃ l : Fin q → IntermediateField.adjoin k {x},
      (κ : F) = ∑ j : Fin q, ((l j : F)) ^ q * x ^ (j : ℕ) := by
  have hq0 : q ≠ 0 := (Fact.out : q.Prime).ne_zero
  obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff k (κ : F)).mp κ.2
  by_cases hs : aeval x s = 0
  · refine ⟨0, ?_⟩
    rw [hrs, hs, div_zero]
    simp [zero_pow hq0]
  · obtain ⟨l, hl⟩ := poly_dec q x (r * s ^ (q - 1))
    have hsm : aeval x s ∈ IntermediateField.adjoin k {x} :=
      (IntermediateField.mem_adjoin_simple_iff k _).mpr ⟨s, 1, by simp⟩
    refine ⟨fun j => l j / ⟨_, hsm⟩, ?_⟩
    have hσ : ((⟨_, hsm⟩ : IntermediateField.adjoin k {x}) : F) = aeval x s := rfl
    calc (κ : F) = aeval x r / aeval x s := hrs
      _ = aeval x (r * s ^ (q - 1)) / (aeval x s) ^ q := by
        rw [map_mul, map_pow, div_eq_div_iff hs (pow_ne_zero _ hs), mul_assoc,
          pow_sub_one_mul hq0]
      _ = (∑ j : Fin q, ((l j : F)) ^ q * x ^ (j : ℕ)) / (aeval x s) ^ q := by rw [hl]
      _ = _ := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [IntermediateField.coe_div, hσ, div_pow]
        ring
end

theorem frobeniusRankLeImplication_holds (q : ℕ) : FrobeniusRankLeImplication.{u} q := by
  intro hFA k F _ _ _ _ _ hq hF b
  classical
  have : Fact q.Prime := ⟨hq⟩
  have : CharP F q := charP_of_injective_algebraMap (algebraMap k F).injective q
  have : PerfectRing k q := inferInstance
  have hq0 : q ≠ 0 := hq.ne_zero
  obtain ⟨x, hx, -⟩ := hF.2.1
  have hfd := hFA k F hq hF x hx
  let e := Module.finBasis (IntermediateField.adjoin k {x}) F
  have hn : 0 < Module.finrank (IntermediateField.adjoin k {x}) F := Module.finrank_pos
  have hdec : ∀ f : F, ∃ l : Fin q × Fin (Module.finrank (IntermediateField.adjoin k {x}) F) →
      IntermediateField.adjoin k {x},
      f = ∑ r, ((l r : F)) ^ q * (x ^ (r.1 : ℕ) * e r.2) := by
    intro f
    choose L hL using fun i => kappa_dec q x (e.repr f i)
    refine ⟨fun r => L r.2 r.1, ?_⟩
    conv_lhs => rw [← e.sum_repr f]
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ((e.repr f i : F)) * e i = _
    rw [hL i, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  choose Λ hΛ using fun p : Fin (q + 1) × Fin (Module.finrank (IntermediateField.adjoin k {x}) F) =>
    hdec ((e p.2) ^ q * b p.1)
  have hnli : ¬ LinearIndependent (IntermediateField.adjoin k {x}) Λ := by
    intro hli
    have h1 := hli.fintype_card_le_finrank
    rw [Module.finrank_fintype_fun_eq_card] at h1
    simp only [Fintype.card_prod, Fintype.card_fin] at h1
    have : q * Module.finrank (IntermediateField.adjoin k {x}) F <
        (q + 1) * Module.finrank (IntermediateField.adjoin k {x}) F := by nlinarith
    omega
  obtain ⟨μ, hμ, p0, hp0⟩ := Fintype.not_linearIndependent_iff.mp hnli
  refine ⟨fun i => ∑ l, ((μ (i, l) : F)) * e l, ?_, ?_⟩
  · intro hc
    apply hp0
    have hci := congrFun hc p0.1
    have hli := e.linearIndependent
    rw [Fintype.linearIndependent_iff] at hli
    exact hli (fun l => μ (p0.1, l)) hci p0.2
  · have hrel : ∀ r, ∑ p, μ p * Λ p r = 0 := by
      intro r
      have := congrFun hμ r
      simpa [Finset.sum_apply] using this
    calc ∑ i, (∑ l, ((μ (i, l) : F)) * e l) ^ q * b i
        = ∑ i, ∑ l, ((μ (i, l) : F)) ^ q * ((e l) ^ q * b i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [sum_pow_char, Finset.sum_mul]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [mul_pow]; ring
      _ = ∑ p : Fin (q + 1) × Fin (Module.finrank (IntermediateField.adjoin k {x}) F),
          ((μ p : F)) ^ q * ((e p.2) ^ q * b p.1) := by
          rw [Fintype.sum_prod_type]
      _ = ∑ p : Fin (q + 1) × Fin (Module.finrank (IntermediateField.adjoin k {x}) F),
          ((μ p : F)) ^ q * ∑ r, ((Λ p r : F)) ^ q * (x ^ (r.1 : ℕ) * e r.2) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [← hΛ p]
      _ = ∑ r : Fin q × Fin (Module.finrank (IntermediateField.adjoin k {x}) F),
          ((∑ p, μ p * Λ p r : IntermediateField.adjoin k {x}) : F) ^ q * (x ^ (r.1 : ℕ) * e r.2) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [IntermediateField.coe_sum, sum_pow_char, Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [IntermediateField.coe_mul, mul_pow]; ring
      _ = 0 := by simp [hrel, zero_pow hq0]

end Z
end PadicSections
