import Gln.ArtinConjecture.GaloisFields.LFunctions.FunctionalEquation.Codiscrete
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
set_option autoImplicit false
open Filter Topology ComplexConjugate
namespace ArtinGaloisProofs.MeromorphicConjFunctionalEquation

theorem eventually_codiscrete_one_sub {P : ℂ → Prop} (hP : ∀ᶠ z in codiscrete ℂ, P z) :
    ∀ᶠ s in codiscrete ℂ, P (1 - s) := by
  have := eventually_codiscrete_comp_homeomorph₂ (Homeomorph.subLeft (1 : ℂ)) hP
  simpa using this

theorem eventually_codiscrete_conj {P : ℂ → Prop} (hP : ∀ᶠ z in codiscrete ℂ, P z) :
    ∀ᶠ s in codiscrete ℂ, P (conj s) := by
  have := eventually_codiscrete_comp_homeomorph₂ Complex.conjCLE.toHomeomorph hP
  simpa using this

theorem conj_one_sub {P : ℂ → Prop} (hP : ∀ᶠ z in codiscrete ℂ, P z) :
    ∀ᶠ s in codiscrete ℂ, P (conj (1 - s)) :=
  eventually_codiscrete_one_sub (P := fun z => P (conj z)) (eventually_codiscrete_conj hP)

theorem eventually_codiscrete_half_add {P : ℂ → Prop} (hP : ∀ᶠ z in codiscrete ℂ, P z) :
    ∀ᶠ u in codiscrete ℂ, P (1 / 2 + u) := by
  have := eventually_codiscrete_comp_homeomorph₂ (Homeomorph.addLeft ((1 : ℂ) / 2)) hP
  simpa using this

theorem family_functional_equation₂ {ι : Type*} (S : Finset ι) (Lf Lf' ep : ι → ℂ → ℂ) (gI gI' : ℂ → ℂ) (eI : ℂ)
    (Λ Λ' : ℂ → ℂ)
    (hFE : ∀ᶠ s in codiscrete ℂ, Λ s * ((∏ v ∈ S, Lf' v (1 - s)) * gI' (1 - s)) =
      ((∏ v ∈ S, ep v s * Lf v s) * (eI * gI s)) * Λ' (1 - s))
    (hDL : ∀ v s, Lf' v (conj s) = conj (Lf v s)) (hDI : ∀ s, gI' (conj s) = conj (gI s))
    (hΛ' : ∀ᶠ s in codiscrete ℂ, Λ' s = conj (Λ (conj s)))
    (hnz : ∀ᶠ s in codiscrete ℂ, (∏ v ∈ S, Lf v s) * gI s ≠ 0) :
    ∀ᶠ s in codiscrete ℂ, Λ s / ((∏ v ∈ S, Lf v s) * gI s) =
      ((∏ v ∈ S, ep v s) * eI) *
        conj (Λ (conj (1 - s)) / ((∏ v ∈ S, Lf v (conj (1 - s))) * gI (conj (1 - s)))) := by
  filter_upwards [hFE, eventually_codiscrete_one_sub hΛ', hnz, conj_one_sub hnz] with s h1 h2 h3 h4
  have eL : ∀ v, Lf' v (1 - s) = conj (Lf v (conj (1 - s))) := by
    intro v; have := hDL v (conj (1 - s)); rwa [Complex.conj_conj] at this
  have eI' : gI' (1 - s) = conj (gI (conj (1 - s))) := by
    have := hDI (conj (1 - s)); rwa [Complex.conj_conj] at this
  simp only [eL, eI', h2, Finset.prod_mul_distrib] at h1
  have h5 : conj ((∏ v ∈ S, Lf v (conj (1 - s))) * gI (conj (1 - s))) ≠ 0 :=
    (map_ne_zero (starRingEnd ℂ)).2 h4
  rw [map_div₀, div_eq_iff h3]
  rw [map_mul, map_prod] at h5 ⊢
  field_simp
  rw [eq_div_iff h5]
  linear_combination h1

theorem cpow_nat_exp (q : ℕ) (hq : 0 < q) (z : ℂ) :
    (q : ℂ) ^ z = Complex.exp (((Real.log q : ℝ) : ℂ) * z) := by
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [Complex.cpow_def_of_ne_zero hq', Complex.ofReal_log (by positivity)]
  simp

theorem eps_mono {ι : Type*} (S : Finset ι) (b : ι → ℂ) (q : ι → ℕ) (hq : ∀ v, 0 < q v)
    (a : ι → ℤ) (u : ℂ) :
    ∏ v ∈ S, b v * (q v : ℂ) ^ (-(((a v : ℤ) : ℂ) * (1 / 2 + u))) =
      (∏ v ∈ S, b v * (q v : ℂ) ^ (-(((a v : ℤ) : ℂ) / 2))) *
        ((Real.sqrt (∏ v ∈ S, (q v : ℝ) ^ (a v)) : ℝ) : ℂ) ^ (-(2 * u)) := by
  have hP : 0 < ∏ v ∈ S, (q v : ℝ) ^ (a v) :=
    Finset.prod_pos fun v _ => zpow_pos (by exact_mod_cast hq v) _
  have hQ : 0 < Real.sqrt (∏ v ∈ S, (q v : ℝ) ^ (a v)) := Real.sqrt_pos.2 hP
  have hlog : Real.log (Real.sqrt (∏ v ∈ S, (q v : ℝ) ^ (a v))) =
      (1 / 2) * ∑ v ∈ S, (a v : ℝ) * Real.log (q v) := by
    rw [Real.log_sqrt hP.le, Real.log_prod (fun v _ => (zpow_pos (by exact_mod_cast hq v) _).ne')]
    simp [Real.log_zpow]
    ring
  have hQc : (((Real.sqrt (∏ v ∈ S, (q v : ℝ) ^ (a v)) : ℝ) : ℂ)) ^ (-(2 * u)) =
      Complex.exp ((((1 / 2) * ∑ v ∈ S, (a v : ℝ) * Real.log (q v) : ℝ) : ℂ) * (-(2 * u))) := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hQ.ne'), ← Complex.ofReal_log hQ.le, hlog]
  rw [hQc]
  simp only [fun v => cpow_nat_exp (q v) (hq v)]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, mul_assoc, ← Complex.exp_sum,
    ← Complex.exp_sum, ← Complex.exp_add]
  congr 2
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

end ArtinGaloisProofs.MeromorphicConjFunctionalEquation
