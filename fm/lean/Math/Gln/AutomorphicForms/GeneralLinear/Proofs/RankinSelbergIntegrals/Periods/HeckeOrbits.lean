import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.Periods.AsaiHeckeTransport

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.AsaiPeriod
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.RankinSelbergIntegrals

section
variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem orbit_finite (hcos : St_cos) {v : Pl k} {i : ℕ} (hi : i ≤ n) {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ) :
    (MulAction.orbit (KO v n) ((blockScalarDiagonal i ϖ : GL (Fin n) (v.adicCompletion k)) : _ ⧸ KO v n)).Finite := by
  obtain ⟨U, _, hU2⟩ := hcos k v n i ϖ hϖ hi
  rw [← hU2.image_eq]
  apply Set.Finite.image
  apply Set.Finite.subset ((Set.finite_univ (α := Finset (Fin n))).prod
      (Set.finite_iUnion (fun I : Finset (Fin n) => (U I).finite_toSet)))
  rintro ⟨I, u⟩ ⟨_, hu⟩
  exact ⟨Set.mem_univ _, Set.mem_iUnion.2 ⟨I, hu⟩⟩

theorem v_eq_one {x y : WithZero (Multiplicative ℤ)} (hx : x ≤ 1) (hy : y ≤ 1) (h : x * y = 1) : x = 1 := by
  refine le_antisymm hx ?_
  rw [← h]; exact mul_le_of_le_one_right' hy

theorem valuation_det_of_mem_integralGL {v : Pl k} (x : GL (Fin n) (v.adicCompletion k)) (hx : x ∈ KO v n) :
    Valued.v (GeneralLinearGroup.det x).val = WithZero.exp (-(0 : ℤ)) := by
  obtain ⟨z, rfl⟩ := hx
  rw [GeneralLinearGroup.map_det, neg_zero, WithZero.exp_zero]
  set d := GeneralLinearGroup.det z
  have h3 : ((d : v.adicCompletionIntegers k) : v.adicCompletion k) *
      (((d⁻¹ : (v.adicCompletionIntegers k)ˣ) : v.adicCompletionIntegers k) : v.adicCompletion k) = 1 := by
    rw [← MulMemClass.coe_mul, Units.mul_inv, OneMemClass.coe_one]
  have h1 : Valued.v ((d : v.adicCompletionIntegers k) : v.adicCompletion k) ≤ 1 := (d : v.adicCompletionIntegers k).2
  have h2 : Valued.v (((d⁻¹ : (v.adicCompletionIntegers k)ˣ) : v.adicCompletionIntegers k) : v.adicCompletion k) ≤ 1 :=
    ((d⁻¹ : (v.adicCompletionIntegers k)ˣ) : v.adicCompletionIntegers k).2
  have h4 := congrArg Valued.v h3
  rw [map_mul, map_one] at h4
  exact v_eq_one h1 h2 h4

theorem valuation_det_dia_uniformizer {v : Pl k} {i : ℕ} (hi : i ≤ n) {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ) :
    Valued.v (GeneralLinearGroup.det (blockScalarDiagonal i ϖ : GL (Fin n) (v.adicCompletion k))).val = WithZero.exp (-(i : ℤ)) := by
  have hd : (GeneralLinearGroup.det (blockScalarDiagonal i ϖ : GL (Fin n) (v.adicCompletion k))).val = ϖ.val ^ i := by
    show (blockScalarDiagonal i ϖ : GL (Fin n) (v.adicCompletion k)).val.det = _
    simp only [blockScalarDiagonal, det_diagonal]
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    congr 1
    have := Fin.card_filter_val_lt (n := n) (m := i)
    rw [min_eq_right hi] at this
    simpa using this
  rw [hd, map_pow]
  unfold Unif at hϖ
  rw [hϖ, ← WithZero.exp_nsmul]
  congr 1
  simp
end

end GeneralLinearForms.Proofs₂.AsaiPeriod
