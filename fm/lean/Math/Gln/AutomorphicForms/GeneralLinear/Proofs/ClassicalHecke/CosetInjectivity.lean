import Gln.AutomorphicForms.GeneralLinear.ClassicalHecke.HermiteCosets

open NumberField IsDedekindDomain Complex RamanujanSelberg Matrix
open scoped ComplexConjugate Classical MatrixGroups

noncomputable section
namespace GeneralLinearForms.Proofs₂.HermiteCosetInjectivity
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ClassicalForms GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ClassicalHecke

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → HermiteFormTriangularDet → HermiteFormMatrixEntries → HermiteNormalFormUniqueness → St_q3 → HermiteCosetInjective := by
  intro _ _ _ h1 hu hq n p k v C D hp hqv hC hD κ hκ he
  have cK : CharZero (v.adicCompletion ℚ) := charZero_of_injective_algebraMap (algebraMap ℚ (v.adicCompletion ℚ)).injective
  have cO : CharZero (v.adicCompletionIntegers ℚ) :=
    ⟨fun a b h => Nat.cast_injective (R := v.adicCompletion ℚ) (by simpa using congrArg Subtype.val h)⟩
  have hm : p ^ k ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hun : IsUnit ((p ^ k : ℕ) : v.adicCompletion ℚ) := (Nat.cast_ne_zero.2 hm).isUnit
  have vC := (h1 n _ C hC).2 (v.adicCompletion ℚ) hun
  have vD := (h1 n _ D hD).2 (v.adicCompletion ℚ) hun
  obtain ⟨κ0, rfl⟩ := hκ
  have e1 : (cst (v.adicCompletion ℚ) D)ᵀ = (cst (v.adicCompletion ℚ) C)ᵀ * (κ0.val.map (v.adicCompletionIntegers ℚ).subtype) := by
    have := congrArg Units.val he
    rw [← vC, ← vD]
    exact this
  have e2 : κ0.valᵀ * cst (v.adicCompletionIntegers ℚ) C = cst (v.adicCompletionIntegers ℚ) D := by
    have e3 := congrArg Matrix.transpose e1
    rw [transpose_mul, transpose_transpose, transpose_transpose] at e3
    refine Matrix.ext fun a b => ?_
    have e4 := congrFun (congrFun e3 a) b
    apply Subtype.val_injective
    rw [Matrix.mul_apply] at e4 ⊢
    simp only [cst, of_apply, transpose_apply, map_apply] at e4 ⊢
    have := e4.symm
    push_cast
    simpa using this
  refine (hu n (p ^ k) _ C D _ hm ?_ hC hD e2).1
  intro c t hc hd
  obtain ⟨e, _, rfl⟩ := (Nat.dvd_prime_pow hp).1 hc
  exact (hq v p hp hqv).2.2.2.2 e t hd

end GeneralLinearForms.Proofs₂.HermiteCosetInjectivity
