import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.Statement

noncomputable section

open Polynomial
open scoped Classical

namespace AbsoluteGrothendieck.ResiduesAndForms.C.Res

open UniqueFactorizationMonoid

variable {k : Type*} [Field k] [CharZero k]

theorem p1_monic_of_mem {B p : k[X]} (hp : p ∈ normalizedFactors B) : p.Monic := by
  have h0 : p ≠ 0 := (irreducible_of_normalized_factor p hp).ne_zero
  have := Polynomial.monic_normalize h0
  rwa [normalize_normalized_factor p hp] at this

theorem p1_prod_eq {B : k[X]} (hB : B.Monic) :
    ∏ q ∈ (normalizedFactors B).toFinset, q ^ (normalizedFactors B).count q = B := by
  rw [← Finset.prod_multiset_count, prod_normalizedFactors_eq hB.ne_zero, hB.normalize_eq_self]

theorem p1_coprime {B p q : k[X]} (hp : p ∈ normalizedFactors B) (hq : q ∈ normalizedFactors B)
    (hpq : p ≠ q) : IsCoprime p q := by
  rw [(irreducible_of_normalized_factor p hp).coprime_iff_not_dvd]
  intro h
  exact hpq (eq_of_monic_of_associated (p1_monic_of_mem hp) (p1_monic_of_mem hq)
    ((irreducible_of_normalized_factor p hp).associated_of_dvd
      (irreducible_of_normalized_factor q hq) h))

def p1_cof (g : RatFunc k) (p : k[X]) : k[X] :=
  ∏ q ∈ (normalizedFactors g.denom).toFinset.erase p, q ^ (normalizedFactors g.denom).count q

theorem p1_poleOrd (p : k[X]) (g : RatFunc k) :
    poleOrd p g = (normalizedFactors g.denom).count p := rfl

theorem p1_cof_monic (g : RatFunc k) (p : k[X]) : (p1_cof g p).Monic :=
  monic_prod_of_monic _ _ fun _ hq =>
    (p1_monic_of_mem (Multiset.mem_toFinset.mp (Finset.mem_of_mem_erase hq))).pow _

theorem p1_fac (g : RatFunc k) {p : k[X]} (hp : p ∈ (normalizedFactors g.denom).toFinset) :
    p ^ poleOrd p g * p1_cof g p = g.denom := by
  rw [p1_poleOrd, p1_cof, Finset.mul_prod_erase _ (fun q => q ^ (normalizedFactors g.denom).count q) hp,
    p1_prod_eq g.monic_denom]

theorem p1_poleCofactor (g : RatFunc k) {p : k[X]}
    (hp : p ∈ (normalizedFactors g.denom).toFinset) : poleCofactor p g = p1_cof g p := by
  have hm : (p ^ poleOrd p g).Monic := (p1_monic_of_mem (Multiset.mem_toFinset.mp hp)).pow _
  rw [poleCofactor, ← p1_fac g hp, mul_divByMonic_cancel_left _ hm]

theorem p1_exists (g : RatFunc k) {p : k[X]} (hp : p ∈ (normalizedFactors g.denom).toFinset) :
    ∃ R : k[X], IsPrincipalNum p g R := by
  have hpm : (p ^ poleOrd p g).Monic := (p1_monic_of_mem (Multiset.mem_toFinset.mp hp)).pow _
  have hcop : IsCoprime (p ^ poleOrd p g) (poleCofactor p g) := by
    rw [p1_poleCofactor g hp, p1_cof]
    refine IsCoprime.prod_right fun q hq => IsCoprime.pow ?_
    exact p1_coprime (Multiset.mem_toFinset.mp hp)
      (Multiset.mem_toFinset.mp (Finset.mem_of_mem_erase hq)) (Finset.ne_of_mem_erase hq).symm
  obtain ⟨u, v, huv⟩ := hcop
  refine ⟨(g.num * v) %ₘ p ^ poleOrd p g, degree_modByMonic_lt _ hpm, ?_⟩
  have h1 := modByMonic_add_div (g.num * v) (p ^ poleOrd p g)
  refine ⟨g.num * u + (g.num * v /ₘ p ^ poleOrd p g) * poleCofactor p g, ?_⟩
  linear_combination (-poleCofactor p g) * h1 + (-g.num) * huv

theorem p1_spec (g : RatFunc k) {p : k[X]} (hp : p ∈ (normalizedFactors g.denom).toFinset) :
    IsPrincipalNum p g (principalNum p g) := by
  have h := p1_exists g hp
  unfold principalNum
  rw [dif_pos h]
  exact h.choose_spec

theorem p1_term_degree_lt (g : RatFunc k) {p : k[X]}
    (hp : p ∈ (normalizedFactors g.denom).toFinset) :
    (principalNum p g * p1_cof g p).degree < g.denom.degree := by
  have hC := p1_cof_monic g p
  rw [← p1_fac g hp, degree_mul, degree_mul]
  exact WithBot.add_lt_add_right (degree_ne_bot.mpr hC.ne_zero) (p1_spec g hp).1

theorem p1_term_coeff (g : RatFunc k) {p : k[X]}
    (hp : p ∈ (normalizedFactors g.denom).toFinset) :
    (principalNum p g * p1_cof g p).coeff (g.denom.natDegree - 1) = res p g := by
  have hpm := Multiset.mem_toFinset.mp hp
  have hmon := p1_monic_of_mem hpm
  have hC := p1_cof_monic g p
  have hP : (p ^ poleOrd p g).Monic := hmon.pow _
  have hdeg1 : 1 ≤ (p ^ poleOrd p g).natDegree := by
    rw [hmon.natDegree_pow, p1_poleOrd]
    have h1 : 0 < (normalizedFactors g.denom).count p := Multiset.count_pos.mpr hpm
    have h2 : p.natDegree ≠ 0 := by
      intro h
      exact (irreducible_of_normalized_factor p hpm).not_isUnit
        (by rw [eq_one_of_monic_natDegree_zero hmon h]; exact isUnit_one)
    have : 1 ≤ p.natDegree := Nat.one_le_iff_ne_zero.mpr h2
    nlinarith
  have hRle : (principalNum p g).natDegree ≤ (p ^ poleOrd p g).natDegree - 1 := by
    by_cases h0 : principalNum p g = 0
    · rw [h0, natDegree_zero]; exact Nat.zero_le _
    · have := natDegree_lt_natDegree h0 (p1_spec g hp).1
      omega
  have hB : g.denom.natDegree - 1 =
      ((p ^ poleOrd p g).natDegree - 1) + (p1_cof g p).natDegree := by
    rw [← p1_fac g hp, hP.natDegree_mul hC]
    omega
  rw [hB, coeff_mul_add_eq_of_natDegree_le hRle le_rfl, hC.coeff_natDegree, mul_one]
  rfl

theorem p1_modByMonic_eq (g : RatFunc k) :
    g.num %ₘ g.denom =
      ∑ p ∈ (normalizedFactors g.denom).toFinset, principalNum p g * p1_cof g p := by
  have hB : g.denom.Monic := g.monic_denom
  have hdeg : (∑ p ∈ (normalizedFactors g.denom).toFinset, principalNum p g * p1_cof g p).degree
      < g.denom.degree := by
    refine lt_of_le_of_lt (degree_sum_le _ _) ?_
    rw [Finset.sup_lt_iff (bot_lt_iff_ne_bot.mpr (degree_ne_bot.mpr hB.ne_zero))]
    exact fun p hp => p1_term_degree_lt g hp
  rw [← (modByMonic_eq_self_iff hB).mpr hdeg]
  apply modByMonic_eq_of_dvd_sub hB
  have hpair : ((normalizedFactors g.denom).toFinset : Set k[X]).Pairwise
      (Function.onFun IsCoprime fun q => q ^ (normalizedFactors g.denom).count q) := by
    intro p hp q hq hpq
    exact (p1_coprime (Multiset.mem_toFinset.mp (Finset.mem_coe.mp hp))
      (Multiset.mem_toFinset.mp (Finset.mem_coe.mp hq)) hpq).pow
  have hdiv : ∀ p ∈ (normalizedFactors g.denom).toFinset,
      p ^ (normalizedFactors g.denom).count p ∣ g.num -
        ∑ q ∈ (normalizedFactors g.denom).toFinset, principalNum q g * p1_cof g q := by
    intro p hp
    rw [← Finset.add_sum_erase _ _ hp]
    have h1 : p ^ (normalizedFactors g.denom).count p ∣
        g.num - principalNum p g * p1_cof g p := by
      have := (p1_spec g hp).2
      rwa [p1_poleCofactor g hp] at this
    have h2 : p ^ (normalizedFactors g.denom).count p ∣
        ∑ q ∈ (normalizedFactors g.denom).toFinset.erase p, principalNum q g * p1_cof g q := by
      refine Finset.dvd_sum fun q hq => Dvd.dvd.mul_left ?_ _
      exact Finset.dvd_prod_of_mem (fun r => r ^ (normalizedFactors g.denom).count r)
        (Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hq).symm, hp⟩)
    have := dvd_sub h1 h2
    convert this using 1
    ring
  have := Finset.prod_dvd_of_coprime hpair hdiv
  rwa [p1_prod_eq hB] at this

theorem sum_res_add_resInfty_thm (g : RatFunc k) :
    ∑ p ∈ (UniqueFactorizationMonoid.normalizedFactors g.denom).toFinset, res p g +
      resInfty g = 0 := by
  unfold resInfty
  rw [p1_modByMonic_eq, finsetSum_coeff,
    Finset.sum_congr rfl fun p hp => p1_term_coeff g hp]
  ring

end AbsoluteGrothendieck.ResiduesAndForms.C.Res
