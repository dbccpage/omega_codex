import Gln.AutomorphicForms.GeneralLinear.PairGroupings.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set
open scoped ComplexConjugate Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.PairGroupingShift
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletMeans GeneralLinearForms.LogDerivativeDefs GeneralLinearForms.PairGroupings

theorem prod_bd (l : Multiset ℝ) (h : ∀ x ∈ l, 0 ≤ x ∧ x < 1) : 0 ≤ l.prod ∧ l.prod ≤ 1 ∧ (l ≠ 0 → l.prod < 1) := by
  induction l using Multiset.induction_on with
  | empty => simp
  | cons x l ih =>
    obtain ⟨i0, i1, -⟩ := ih fun y hy => h y (Multiset.mem_cons_of_mem hy)
    obtain ⟨x0, x1⟩ := h x (Multiset.mem_cons_self x l)
    rw [Multiset.prod_cons]
    have : x * l.prod ≤ x * 1 := mul_le_mul_of_nonneg_left i1 x0
    exact ⟨mul_nonneg x0 i0, by linarith, fun _ => by linarith⟩

theorem norm_prod (l : Multiset ℂ) : ‖l.prod‖ = (l.map fun z => ‖z‖).prod :=
  map_multiset_prod (normHom : ℂ →*₀ ℝ) l

theorem big (l : Multiset ℂ) (h0 : l ≠ 0) (h : ‖l.prod‖ = 1) : ∃ z ∈ l, 1 ≤ ‖z‖ := by
  by_contra hc
  push Not at hc
  have := (prod_bd (l.map fun z => ‖z‖) (fun x hx => by
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hx
    exact ⟨norm_nonneg z, hc z hz⟩)).2.2 (by simpa using h0)
  rw [← norm_prod, h] at this
  exact lt_irrefl _ this

theorem prod_scale (l : Multiset ℂ) (c : ℂ) : (l.map (· * c)).prod = l.prod * c ^ l.card := by
  rw [Multiset.prod_map_mul, Multiset.map_id', Multiset.map_const', Multiset.prod_replicate]

theorem prod_multisetTensor (a b : Multiset ℂ) : (ten a b).prod = a.prod ^ b.card * b.prod ^ a.card := by
  induction a using Multiset.induction_on with
  | empty => simp [ten]
  | cons z a ih =>
    have e : ten (z ::ₘ a) b = b.map (· * z) + ten a b := by
      simp only [ten, Multiset.cons_bind, mul_comm z]
    rw [e, Multiset.prod_add, ih, prod_scale, Multiset.prod_cons, Multiset.card_cons]
    ring

theorem card_multisetTensor (a b : Multiset ℂ) : (ten a b).card = a.card * b.card := by
  simp [ten, Multiset.card_bind, Multiset.map_const', Multiset.sum_replicate]

theorem mem_multisetTensor_iff {a b : Multiset ℂ} {z : ℂ} : z ∈ ten a b ↔ ∃ x ∈ a, ∃ y ∈ b, x * y = z := by
  simp [ten]

end GeneralLinearForms.Proofs₂.PairGroupingShift
