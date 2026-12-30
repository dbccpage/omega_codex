import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Curves.PrimeSpecialization.ValuesAtPlace

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

variable {k K₁ : Type} [Field k] [Field K₁] [Algebra k K₁]

theorem polynomial_reduction_unique {σ : Type} {P : HPlace k K₁} {f : MvPolynomial σ K₁}
    {a b : MvPolynomial σ k} (ha : E2RedAt P f a) (hb : E2RedAt P f b) : a = b := by
  ext d
  exact vValAt_unique (ha d) (hb d)

theorem polynomial_reduction_add {σ : Type} {P : HPlace k K₁} {f g : MvPolynomial σ K₁}
    {a b : MvPolynomial σ k} (ha : E2RedAt P f a) (hb : E2RedAt P g b) :
    E2RedAt P (f + g) (a + b) := by
  intro d
  rw [CompatibilityTheory.MvPolynomial.coeff_add, CompatibilityTheory.MvPolynomial.coeff_add]
  exact vValAt_add (ha d) (hb d)

theorem polynomial_reduction_mul {σ : Type} {P : HPlace k K₁} {f g : MvPolynomial σ K₁}
    {a b : MvPolynomial σ k} (ha : E2RedAt P f a) (hb : E2RedAt P g b) :
    E2RedAt P (f * g) (a * b) := by
  classical
  intro d
  rw [CompatibilityTheory.MvPolynomial.coeff_mul, CompatibilityTheory.MvPolynomial.coeff_mul]
  exact vValAt_sum _ _ _ fun x _ => vValAt_mul (ha x.1) (hb x.2)

theorem polynomial_reduction_map_algebraMap {σ : Type} (P : HPlace k K₁) (p : MvPolynomial σ k) :
    E2RedAt P (MvPolynomial.map (algebraMap k K₁) p) p := by
  intro d
  rw [CompatibilityTheory.MvPolynomial.coeff_map]
  exact vValAt_algebraMap P _

theorem polynomial_reduction_rename {σ τ : Type} {P : HPlace k K₁} (e : σ → τ) (he : Function.Injective e)
    {f : MvPolynomial σ K₁} {a : MvPolynomial σ k} (ha : E2RedAt P f a) :
    E2RedAt P (MvPolynomial.rename e f) (MvPolynomial.rename e a) := by
  classical
  intro d
  by_cases hd : ∃ u : σ →₀ ℕ, u.mapDomain e = d
  · obtain ⟨u, rfl⟩ := hd
    rw [CompatibilityTheory.MvPolynomial.coeff_rename_mapDomain e he, CompatibilityTheory.MvPolynomial.coeff_rename_mapDomain e he]
    exact ha u
  · push Not at hd
    rw [CompatibilityTheory.MvPolynomial.coeff_rename_eq_zero e f d (fun u hu => absurd hu (hd u)),
      CompatibilityTheory.MvPolynomial.coeff_rename_eq_zero e a d (fun u hu => absurd hu (hd u))]
    exact vValAt_zero P

theorem coeff_ne_zero_of_reduction_coeff_ne_zero {σ : Type} {P : HPlace k K₁} {f : MvPolynomial σ K₁}
    {a : MvPolynomial σ k} (ha : E2RedAt P f a) {d : σ →₀ ℕ} (hd : a.coeff d ≠ 0) :
    f.coeff d ≠ 0 := by
  intro h0
  have h := ha d
  rw [h0] at h
  exact hd (vValAt_unique h (vValAt_zero P))

theorem reduction_coeff_eq_one {σ : Type} {P : HPlace k K₁} {f : MvPolynomial σ K₁}
    {a : MvPolynomial σ k} (ha : E2RedAt P f a) {d : σ →₀ ℕ} (hd : f.coeff d = 1) :
    a.coeff d = 1 := by
  have h := ha d
  rw [hd] at h
  have h1 : VValAt P (1 : K₁) (1 : k) := by
    have := vValAt_algebraMap P (1 : k)
    rwa [map_one] at this
  exact vValAt_unique h h1

theorem reduction_coeff_ne_zero_of_valuation_eq_one {σ : Type} {P : HPlace k K₁} {f : MvPolynomial σ K₁}
    {a : MvPolynomial σ k} (ha : E2RedAt P f a) {d : σ →₀ ℕ}
    (hd : P.1.valuation (f.coeff d) = 1) : a.coeff d ≠ 0 := by
  intro h0
  have h := ha d
  rw [h0] at h
  unfold VValAt at h
  rw [map_zero, sub_zero, hd] at h
  exact lt_irrefl _ h

theorem polynomial_reduction_zero_of_valuation_lt_one {σ : Type} {P : HPlace k K₁} {f : MvPolynomial σ K₁}
    (hf : ∀ d, P.1.valuation (f.coeff d) < 1) : E2RedAt P f 0 := by
  intro d
  unfold VValAt
  rw [CompatibilityTheory.MvPolynomial.coeff_zero, map_zero, sub_zero]
  exact hf d

theorem exists_polynomial_reduction_of_valuation_le_one {σ : Type} [IsAlgClosed k] (hF : IsFunField k K₁) (P : HPlace k K₁)
    {f : MvPolynomial σ K₁} (hf : ∀ d, P.1.valuation (f.coeff d) ≤ 1) :
    ∃ a : MvPolynomial σ k, E2RedAt P f a := by
  classical
  choose g hg using fun d => exists_vValAt_of_valuation_le_one hF P (hf d)
  refine ⟨∑ d ∈ f.support, MvPolynomial.monomial d (g d), fun d => ?_⟩
  rw [CompatibilityTheory.MvPolynomial.coeff_sum]
  simp only [CompatibilityTheory.MvPolynomial.coeff_monomial, Finset.sum_ite_eq', CompatibilityTheory.MvPolynomial.mem_support_iff]
  split_ifs with h
  · exact hg d
  · rw [not_not] at h
    rw [h]
    exact vValAt_zero P

theorem valuation_coeff_le_one_of_polynomial_reduction {σ : Type} {P : HPlace k K₁} {f : MvPolynomial σ K₁}
    {a : MvPolynomial σ k} (ha : E2RedAt P f a) (d : σ →₀ ℕ) :
    P.1.valuation (f.coeff d) ≤ 1 :=
  valuation_le_one_of_vValAt (ha d)

end G
end PadicSections

end
