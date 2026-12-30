import Gln.AutomorphicForms.GeneralLinear.Proofs.ClassicalHecke.CosetSurjectivity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Topology MatrixGroups

noncomputable section
namespace GeneralLinearForms.Proofs₂.HermiteCosetBijection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ClassicalForms GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.SymmetricFunctions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ClassicalHecke

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → LocalSphericalIntegrals.LocalHaarMeasureProperties → HermiteFormTriangularDet → HermiteFormMatrixEntries → St_q3 → HermiteCosetInjective → HermiteCosetSurjective → St_bij := by
  intro hB hC hmuv hher0 hher1 hq3 hI hS n p k v hp hq
  have B := hB ℚ
  have C := hC ℚ n
  obtain ⟨⟨ϖ, hϖp, hϖ⟩, -, hint, -, -⟩ := hq3 v p hp hq
  have hP : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hnp : ‖(p : v.adicCompletion ℚ)‖ = (p : ℝ)⁻¹ := by
    rw [← hϖp, ((B.nrm v ϖ.val).2.1 1).1 hϖ, hq, _root_.zpow_neg_one]
  have hnd : ∀ x : GL (Fin n) (v.adicCompletion ℚ), ‖x.val.det‖ = (p : ℝ) ^ (-SpinorDefinitions.od (GeneralLinearGroup.det x).val) := by
    intro x
    have := ((hmuv ℚ v).2.2.2.1 (GeneralLinearGroup.det x)).2.1
    rw [hq] at this
    exact this
  have hod : ∀ (x : GL (Fin n) (v.adicCompletion ℚ)) (j : ℤ), ‖x.val.det‖ = (p : ℝ) ^ (-j) → SpinorDefinitions.od (GeneralLinearGroup.det x).val = j := by
    intro x j h
    rw [hnd x] at h
    have := zpow_right_injective₀ (by linarith) hP.ne' h
    omega
  have hK : ∀ (x κ : GL (Fin n) (v.adicCompletion ℚ)), κ ∈ KO v n → MatrixZetaIntegrals.Inv x → SpinorDefinitions.od (GeneralLinearGroup.det x).val = k →
      MatrixZetaIntegrals.Inv (x * κ) ∧ SpinorDefinitions.od (GeneralLinearGroup.det (x * κ)).val = k := by
    intro x κ hκ h1 h2
    refine ⟨fun a b => (B.nrm v _).1.2 ?_, hod _ _ ?_⟩
    · rw [Units.val_mul, Matrix.mul_apply]
      exact sum_mem fun c _ => mul_mem ((B.nrm v _).1.1 (h1 a c)) ((B.nrm v _).1.1 ((C.ko v κ).1 hκ c b).1)
    · rw [Units.val_mul, Matrix.det_mul, norm_mul, GeneralLinearForms.Proofs₂.LocalZetaInvariantMeasure.norm_det_of_mem_maximalCompact₉ hκ, mul_one, hnd x, h2]
  have hunit : IsUnit ((p ^ k : ℕ) : v.adicCompletion ℚ) := by
    rw [Nat.cast_pow, ← hϖp]; exact (ϖ ^ k).isUnit
  have hval : ∀ Cc ∈ HermiteNormalForms n (p ^ k), (transposeInverse₃ (natMatrixToGL (v.adicCompletion ℚ) Cc)⁻¹).val = (cst (v.adicCompletion ℚ) Cc)ᵀ := by
    intro Cc hCc
    rw [← (hher1 n _ Cc hCc).2 (v.adicCompletion ℚ) hunit]; rfl
  refine ⟨fun Cc hCc => ?_, fun Cc hCc D hD h => ?_, fun x hx => ?_⟩
  · obtain ⟨κ, hκ⟩ := QuotientGroup.mk_out_eq_mul (KO v n) (transposeInverse₃ (natMatrixToGL (v.adicCompletion ℚ) Cc)⁻¹)
    show MatrixZetaIntegrals.Inv (Quotient.out _) ∧ SpinorDefinitions.od (GeneralLinearGroup.det (Quotient.out _)).val = k
    rw [hκ]
    refine hK _ _ κ.2 (fun a b => ?_) (hod _ _ ?_)
    · rw [hval Cc hCc]
      have := (hint (Cc b a : ℤ)).1
      simpa [cst] using this
    · rw [hval Cc hCc, Matrix.det_transpose, ((hher0 n _ Cc hCc).1 _).2, Nat.cast_pow, norm_pow, hnp, inv_pow, _root_.zpow_neg, zpow_natCast]
  · have h' := QuotientGroup.eq.1 h
    exact hI n p k v Cc D hp hq hCc hD _ h' (by group)
  · obtain ⟨Cc, hCc, κ, hκ, e⟩ := hS n p k v x.out hp hq hx.1 hx.2
    refine ⟨Cc, hCc, ?_⟩
    show (QuotientGroup.mk _ : GL (Fin n) (v.adicCompletion ℚ) ⧸ KO v n) = x
    rw [← QuotientGroup.mk_mul_of_mem _ hκ, ← e]
    exact QuotientGroup.out_eq' x

end GeneralLinearForms.Proofs₂.HermiteCosetBijection
