import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodRing.TwistStatements
noncomputable section
open Classical Matrix Filter
namespace PadicSections.G.HilbertFormsHodgeTate
open PadicSections.G.SectionDatumSenTheory

theorem mul_neg_geom_sum_and_theta_neg_geom_sum {l : ℕ} [Fact l.Prime] {R : Type} [CommRing R] (θ : R →+* ℂ_[l]) (X a w : R) (L : ℕ)
    (hθa : θ a = 1) (ha : a - 1 = X * w) :
    X * (-(w * ∑ i ∈ Finset.range L, a ^ i)) = 1 - a ^ L ∧
      θ (-(w * ∑ i ∈ Finset.range L, a ^ i)) = -(θ w * L) := by
  refine ⟨?_, by simp [hθa]⟩
  have hg := geom_sum_mul a L
  linear_combination (∑ i ∈ Finset.range L, a ^ i) * ha - hg

theorem bmaxPeriodRing_norm_coe_le_one {l : ℕ} [Fact l.Prime] {B : Type} [Field B] {O : ValuationSubring B} {sh : B →*₀ ℂ_[l]}
    {k : FinitePadicSubfield l} {ϖ : k.1} {q : ℕ} {R : Type} [NormedCommRing R] (D : BmaxPeriodRing O sh k ϖ q R) (a : D.A) : ‖(a : R)‖ ≤ 1 := by
  have h := (D.idl a 0).mpr (by rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top)
  simpa using h

theorem norm_natCast_prime_padicComplex_lt_one (l : ℕ) [Fact l.Prime] : ‖(l : ℂ_[l])‖ < 1 := by
  have h := PadicComplex.norm_extends' (p := l) (l : ℚ_[l])
  rw [Padic.norm_p] at h
  have e : ((l : ℚ_[l]) : ℂ_[l]) = (l : ℂ_[l]) := by simp
  rw [e] at h
  rw [h]
  have : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  exact inv_lt_one_of_one_lt₀ this
end PadicSections.G.HilbertFormsHodgeTate
