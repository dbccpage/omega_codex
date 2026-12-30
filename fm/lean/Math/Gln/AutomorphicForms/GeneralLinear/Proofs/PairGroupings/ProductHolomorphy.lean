import Gln.AutomorphicForms.GeneralLinear.PairGroupings.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.EulerProductPoles.EulerFactorRules

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set
open scoped ComplexConjugate Classical
noncomputable section
namespace GeneralLinearForms.Proofs₂.PairGroupingEulerProduct
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletMeans GeneralLinearForms.LogDerivativeDefs GeneralLinearForms.PairGroupings GeneralLinearForms.Proofs₂.EulerFactorRules

variable {k : Type} [Field k] [NumberField k]

theorem eul_scale (a : Multiset ℂ) (c X : ℂ) : eulerFactorPolynomial (a.map (· * c)) X = eulerFactorPolynomial a (c * X) := by
  unfold eulerFactorPolynomial
  rw [Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro z _
  simp only [Function.comp]
  rw [mul_assoc]

theorem far (hq : ∀ v : Pl k, 0 < q v) (S : Finset (Pl k)) (H : ℝ × Sys k × Sys k → ℂ → ℂ)
    (u : ℝ × Sys k × Sys k → ℝ) (e : ℝ × Sys k × Sys k → ℕ) (s : ℂ) (m : Multiset (ℝ × Sys k × Sys k)) :
    (∀ x ∈ m, Cont S x.2.1 x.2.2 (H x) (u x) (e x) ∧ 2 + x.1 < s.re) →
    HasProd (fun v : {v // v ∉ S} => (eulerFactorPolynomial (tot m v) (qs v.1 s))⁻¹)
      (m.map fun x => H x (s - x.1) / (s - x.1 - 1 - u x * I) ^ e x).prod := by
  induction m using Multiset.induction_on with
  | empty =>
    intro _
    simp [tot, eulerFactorPolynomial, hasProd_one]
  | cons x m ih =>
    intro h
    have h1 := ih fun y hy => h y (Multiset.mem_cons_of_mem hy)
    obtain ⟨hc, hx⟩ := h x (Multiset.mem_cons_self x m)
    have h2 := hc.2.2 (s - x.1) (by simp; linarith)
    rw [Multiset.map_cons, Multiset.prod_cons]
    have hf : (fun v : {v // v ∉ S} => (eulerFactorPolynomial (tot (x ::ₘ m) v) (qs v.1 s))⁻¹) =
        fun v : {v // v ∉ S} => (eulerFactorPolynomial (ten (x.2.1 v) (x.2.2 v)) (qs v.1 (s - x.1)))⁻¹ * (eulerFactorPolynomial (tot m v) (qs v.1 s))⁻¹ := by
      funext v
      have ht : tot (x ::ₘ m) v.1 = (ten (x.2.1 v) (x.2.2 v)).map (· * ((q v.1 ^ x.1 : ℝ) : ℂ)) + tot m v.1 := by
        simp [tot]
      rw [ht, eul_add, eul_scale, rpow_mul_residueCard_cpow_neg v.1 (hq v.1), mul_inv]
    rw [hf]
    exact h2.mul h1

theorem dprod {X : Type} (U : Set ℂ) (f : X → ℂ → ℂ) (m : Multiset X) :
    (∀ x ∈ m, DifferentiableOn ℂ (f x) U) → DifferentiableOn ℂ (fun s => (m.map fun x => f x s).prod) U := by
  induction m using Multiset.induction_on with
  | empty => intro _; simp
  | cons x m ih =>
    intro h
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact (h x (Multiset.mem_cons_self x m)).mul (ih fun y hy => h y (Multiset.mem_cons_of_mem hy))

end GeneralLinearForms.Proofs₂.PairGroupingEulerProduct
