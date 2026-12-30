import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.SpecializationLocus.SectionMonomials

noncomputable section

open Classical

namespace PadicSections.G.HomogenizedFunction

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.LocusGoodFunctions

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

variable {p h : ℕ} {T : ThetaVarietyData K Ω}

def homogenization₂ {N : ℕ} (ψ : Fin N → T.M → Ω) (j : Fin N) (d : ℕ) (P : MvPolynomial (Fin N) (k0 K k Ω)) :
    T.M → Ω :=
  ∑ e ∈ P.support, ((MvPolynomial.coeff e P : k0 K k Ω) : Ω) •
    ((∏ i ∈ e.support, ψ i ^ e i) * ψ j ^ (d - ∑ i ∈ e.support, e i))

theorem homogenization_mem_sections (hS0a : S0a) (hS0d : S0d) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (hT : T.IsThetaVariety p k h)
    {m : ℕ} (hm : 2 ≤ m) {N : ℕ} {ψ : Fin N → T.M → Ω} (hψ : ∀ j, ψ j ∈ T.Sec (k0 K k Ω) (m ^ 2) 0)
    (j : Fin N) {d : ℕ} (hd : 1 ≤ d) (P : MvPolynomial (Fin N) (k0 K k Ω)) (hP : P.totalDegree ≤ d) :
    homogenization₂ ψ j d P ∈ T.Sec (k0 K k Ω) (d * m ^ 2) 0 := by
  have hL := PadicSections.G.LocusZeroForward.closed_constants₂ hU
  have h0 : T.IsFixedOverSubfield (k0 K k Ω) (0 : T.M) := fun σ _ => smul_zero σ
  have hn : 2 ≤ d * m ^ 2 := by nlinarith
  obtain ⟨hz, hadd, hsm⟩ := hS0d p K k Ω hp hU h T hT _ hL (d * m ^ 2) 0 hn h0
  unfold homogenization₂
  refine Finset.sum_induction _ (· ∈ T.Sec (k0 K k Ω) (d * m ^ 2) 0) (fun a b ha hb => hadd a b ha hb) hz ?_
  intro e he
  refine hsm _ (MvPolynomial.coeff e P).2 _ ?_
  have hdeg : (∑ i ∈ e.support, e i) ≤ d := le_trans (MvPolynomial.le_totalDegree he) hP
  have hg := good_mul hS0a hp hU hT hm (good_prod hS0a hp hU hT hm hψ e e.support)
    (good_pow hS0a hp hU hT hm (hψ j) (d - ∑ i ∈ e.support, e i))
  rw [Nat.add_sub_cancel' hdeg] at hg
  rcases hg with ⟨h1, _⟩ | ⟨_, hg⟩
  · omega
  · exact hg

theorem homogenization_apply {N : ℕ} (ψ : Fin N → T.M → Ω) (j : Fin N) {d : ℕ} (P : MvPolynomial (Fin N) (k0 K k Ω))
    (hP : P.totalDegree ≤ d) (X : T.M) (hX : ψ j X ≠ 0) :
    homogenization₂ ψ j d P X = ψ j X ^ d * MvPolynomial.aeval (fun i => ψ i X / ψ j X) P := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, Finset.mul_sum]
  unfold homogenization₂
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun e he => ?_
  have hdeg : (∑ i ∈ e.support, e i) ≤ d := le_trans (MvPolynomial.le_totalDegree he) hP
  simp only [Pi.smul_apply, Pi.mul_apply, Finset.prod_apply, Pi.pow_apply, smul_eq_mul, div_pow,
    Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
  have hc : (algebraMap (k0 K k Ω) Ω) (MvPolynomial.coeff e P) = ((MvPolynomial.coeff e P : k0 K k Ω) : Ω) := rfl
  rw [hc]
  have hpow : ψ j X ^ d = ψ j X ^ (d - ∑ i ∈ e.support, e i) * ψ j X ^ (∑ i ∈ e.support, e i) := by
    rw [← pow_add, Nat.sub_add_cancel hdeg]
  rw [hpow]
  have hne : ψ j X ^ (∑ i ∈ e.support, e i) ≠ 0 := pow_ne_zero _ hX
  field_simp

end PadicSections.G.HomogenizedFunction
