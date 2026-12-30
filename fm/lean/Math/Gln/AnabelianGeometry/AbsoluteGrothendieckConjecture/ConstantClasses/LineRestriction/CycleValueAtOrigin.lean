import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.All

namespace AbsoluteGrothendieck.ConstantClassPlane.Line
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Matrix
noncomputable section

def valueAtOrigin {K : Type} [NontriviallyNormedField K] : IteratedPowerSeries K →+* K :=
  (PowerSeries.constantCoeff (R := K)).comp (PowerSeries.constantCoeff (R := PowerSeries K))

theorem coeff_zero_zero_eq_valueAtOrigin {K : Type} [NontriviallyNormedField K] [CharZero K] (f : IteratedPowerSeries K) : co f 0 0 = valueAtOrigin f := by
  simp [co, valueAtOrigin]

variable {p : ℕ} [Fact p.Prime] {h R : ℕ}

theorem valueAtOrigin_bracket (D : PB p h) (a : Fin h → ℤ_[p]) : valueAtOrigin (D.br a) = 1 := by
  rw [← coeff_zero_zero_eq_valueAtOrigin, PB.br, co_ex]; simp

theorem sum_valueAtOrigin_mul_eq_sum_components (D : PB p h) {n : ℕ} {Ξ : Finset (Fin h → ℤ_[p])} (hΞ : D.IsLevelTransversal n Ξ) (δ : Fin R → Fin h → ℤ_[p])
    {w : Fin R → IteratedPowerSeries D.K} {f : Fin R → (Fin h → ℤ_[p]) → IteratedPowerSeries D.K} {F' : Subfield D.K}
    (hf : ∀ r, D.IsLevelDecomposition₂ n F' (w r) Ξ (f r)) (hd : dP D.β D.γ δ w = 0)
    {π : (Fin h → ℤ_[p]) → (Fin h → ℤ_[p])} (hπ : ∀ a, π a ∈ Ξ ∧ D.InLevelSublattice n (a - π a))
    (ψ : (Fin h → ℤ_[p]) →+ D.K) :
    ∑ r, valueAtOrigin (w r) * ψ (δ r) = ∑ r, ∑ ξ ∈ Ξ, valueAtOrigin (f r ξ) * ψ (ξ + δ r - π (ξ + δ r)) := by
  classical
  obtain ⟨S, hS⟩ := T2_ring (K := D.K) (D.r_pos n) (D.ρ_pos n)
  let g : (Fin h → ℤ_[p]) → IteratedPowerSeries D.K := fun a =>
    ∑ r, ((∑ ξ ∈ Ξ, if π (ξ + δ r) = a then D.br (ξ + δ r - π (ξ + δ r)) * f r ξ else 0) - f r a)
  have hw : ∀ r, w r = ∑ ξ ∈ Ξ, D.br ξ * f r ξ := fun r => (hf r).1
  have hg : D.IsLevelDecomposition₂ n ⊤ 0 Ξ g := by
    refine ⟨?_, fun a ha => ⟨(hS _).1 (S.sum_mem fun r _ => S.sub_mem (S.sum_mem fun ξ hξ => ?_)
      ((hS _).2 ((hf r).2 a ha).1)), fun i j => trivial⟩⟩
    · change 0 = ∑ a ∈ Ξ, D.br a * g a
      rw [← hd, dP]
      simp only [g, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      change w r * (D.br (δ r) - 1) = _
      simp only [mul_sub, Finset.sum_sub_distrib, mul_one, Finset.mul_sum]
      rw [← hw r]
      congr 1
      rw [Finset.sum_comm, hw r, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      simp only [mul_ite, mul_zero]
      rw [Finset.sum_ite_eq, if_pos (hπ _).1, ← mul_assoc, ← D.bracket_add₃, add_sub_cancel, D.bracket_add₃]
      ring
    · split_ifs
      · exact S.mul_mem ((hS _).2 (D.br_OP_and_ga_eq_one n (hπ _).2).1.1) ((hS _).2 ((hf r).2 ξ hξ).1)
      · exact S.zero_mem
  have h0 := D.rep_zero (D.Xi_sep hΞ) hg
  have h1 : ∑ a ∈ Ξ, valueAtOrigin (g a) * ψ a = 0 := Finset.sum_eq_zero fun a ha => by rw [h0 a ha, map_zero, zero_mul]
  have h2 : ∑ a ∈ Ξ, valueAtOrigin (g a) * ψ a =
      ∑ r, ∑ ξ ∈ Ξ, valueAtOrigin (f r ξ) * (ψ (π (ξ + δ r)) - ψ ξ) := by
    simp only [g, map_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [map_sub, map_sum, sub_mul, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    simp only [apply_ite valueAtOrigin, map_zero, map_mul, valueAtOrigin_bracket, one_mul, ite_mul, zero_mul]
    rw [Finset.sum_ite_eq, if_pos (hπ _).1]
  rw [h2] at h1
  rw [← add_zero (∑ r, ∑ ξ ∈ Ξ, valueAtOrigin (f r ξ) * ψ (ξ + δ r - π (ξ + δ r))), ← h1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.sum_add_distrib, hw r, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  simp only [map_mul, valueAtOrigin_bracket, map_sub, map_add]
  ring

end
end AbsoluteGrothendieck.ConstantClassPlane.Line
