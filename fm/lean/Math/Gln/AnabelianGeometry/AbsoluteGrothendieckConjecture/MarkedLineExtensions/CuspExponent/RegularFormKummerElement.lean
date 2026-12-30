import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.CuspExponent.ExponentSumAtInfinity

namespace AbsoluteGrothendieck.LocalLinesDensityOne.Un
open AbsoluteGrothendieck.LocalLinesDensityOne AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia AbsoluteGrothendieck.LocalLinesDensityOne.Lc Polynomial
noncomputable section
variable {K : Type} [Field K] [CharZero K] {Ω : Type} [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω]
  [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω]

omit [CharZero K] [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω] in
theorem valuation_kummer_root_le_one {V : ValuationSubring Ω} {a : Ω} (hA : IsPlaceOverPoint K V a) {n : ℕ} (y : Fin n → K) (M : ℕ+)
    (e : Fin n → ℕ) {R : Ω}
    (hR : R ^ (M : ℕ) = ∏ d : Fin n, (algebraMap (RatFunc K) Ω RatFunc.X - algebraMap K Ω (y d)) ^ e d) :
    V.valuation R ≤ 1 := by
  have ha : a ∈ V := lc_alg_mem hA.2.1 hA.1
  have ht : algebraMap (RatFunc K) Ω RatFunc.X ∈ V := by
    have h1 : algebraMap (RatFunc K) Ω RatFunc.X - a ∈ V :=
      (V.valuation_le_one_iff _).1 ((V.mem_nonunits_iff).1 hA.2.2).le
    simpa using add_mem h1 ha
  have hm : R ^ (M : ℕ) ∈ V := by
    rw [hR]
    exact prod_mem fun d _ => pow_mem (sub_mem ht (hA.2.1 _)) _
  rw [← pow_le_one_iff M.ne_zero, ← map_pow]
  exact (V.valuation_le_one_iff _).2 hm

theorem lt_sum_exponents_of_geometric_fixed {n : ℕ} (y : Fin n → K) (M : ℕ+) (e : Fin n → ℕ) {g R : Ω} (hg0 : g ≠ 0) (hReg : Reg K g)
    (hR : R ^ (M : ℕ) = ∏ d : Fin n, (algebraMap (RatFunc K) Ω RatFunc.X - algebraMap K Ω (y d)) ^ e d)
    (hfix : ∀ γ ∈ Geo K Ω, γ (g * R) = g * R) {O : ValuationSubring Ω} (hO : AtI K O) :
    (M : ℕ) < ∑ d : Fin n, e d := by
  obtain ⟨F, hF⟩ := exists_ratFunc_eq_of_geometric_fixed hfix
  have hpole : ∀ (V : ValuationSubring Ω) (a : Ω), IsPlaceOverPoint K V a →
      algebraMap (RatFunc (AA K Ω)) Ω F * (algebraMap (RatFunc K) Ω RatFunc.X - a) ∈ V.nonunits := by
    intro V a hA
    rw [hF, mul_right_comm, ValuationSubring.mem_nonunits_iff, map_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left zero_le' ((V.mem_nonunits_iff).1 (hReg.1 V a hA))
      (valuation_kummer_root_le_one hA y M e hR)
  have hden := algebraMap_ratFunc_eq_ev_num F hpole
  have hR0 : R ≠ 0 := by
    intro h0
    have h1 := hR
    rw [h0, zero_pow M.ne_zero] at h1
    exact (Finset.prod_ne_zero_iff.2 fun d _ => pow_ne_zero _ (X_sub_algebraic_ne_zero (isAlgebraic_algebraMap (y d)))) h1.symm
  have hP : F.num ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hden
    exact mul_ne_zero hg0 hR0 (hF.symm.trans hden)
  have hφ : 1 ≤ O.valuation (g * R) := by
    rw [← hF, hden]
    exact one_le_valuation_ev_at_infinity hO _ _ rfl hP
  exact lt_sum_exponents_of_one_le_valuation hO y M e (hReg.2 O hO) hR hφ

end
end AbsoluteGrothendieck.LocalLinesDensityOne.Un
