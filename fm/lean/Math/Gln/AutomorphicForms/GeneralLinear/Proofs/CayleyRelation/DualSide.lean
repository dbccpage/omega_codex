import Gln.AutomorphicForms.GeneralLinear.CayleyRelation.FourierTransformRelation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.CayleyDualSide
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels GeneralLinearForms.DeterminantOperators GeneralLinearForms.CayleyRelation

theorem vec_fp {R : Type} {n : ℕ} (x : Matrix (Fin n) (Fin n) R) (a c : Fin n) : MatrixZetaIntegrals.vec x (finProdFinEquiv (a, c)) = x a c := by
  have h := finProdFinEquiv.symm_apply_apply (a, c)
  have h1 : (finProdFinEquiv (a, c)).divNat = a := congrArg Prod.fst h
  have h2 : (finProdFinEquiv (a, c)).modNat = c := congrArg Prod.snd h
  rw [MatrixZetaIntegrals.vec, h1, h2]

theorem detOfVector_vec {R : Type} [CommRing R] {n : ℕ} (x : Matrix (Fin n) (Fin n) R) : coordinateDet (MatrixZetaIntegrals.vec x) = x.det := by
  unfold coordinateDet
  congr 1
  ext a c
  exact vec_fp x a c

theorem main : CayleyRelation.St_tDe → CayleyRelation.St_nrm → CayleyRelation.FinitePartSetClopenCompact → CayleyRelation.FourierCayleyDualSide := by
  intro htDe hnrm hd k _ _ _ n
  refine ⟨((2 * Real.pi * I) ^ n) ^ (2 * Fintype.card (k →+* ℂ)), pow_ne_zero _ (pow_ne_zero _ (by simp [Real.pi_ne_zero])), fun M μ φ b w hb hc => ?_⟩
  have hDV : LocalZetaFunction.CongruenceSetAwayFrom n ∅ M = LocalZetaFunction.AdelicPrincipalCongruenceSet n M := by ext y; simp [LocalZetaFunction.CongruenceSetAwayFrom, LocalZetaFunction.AdelicPrincipalCongruenceSet]
  rw [LocalZetaFunction.B0, LocalZetaFunction.B0, ← integral_const_mul, hDV]
  refine setIntegral_congr_fun (hd k n M ∅).1.isOpen.measurableSet fun y hy => ?_
  have h1 := (htDe k n b hb hc).2.2.2 (MatrixZetaIntegrals.vec (glInfiniteComponent y).valᵀ)
  rw [detOfVector_vec, Matrix.det_transpose, hnrm k n M y hy] at h1
  show _ * tE (ProductSquaredCayleyOperator b) (MatrixZetaIntegrals.vec (glInfiniteComponent y).valᵀ) * _ * _ = _ * (_ * tE b (MatrixZetaIntegrals.vec (glInfiniteComponent y).valᵀ) * _ * exp ((w + 2) * lnd y))
  rw [h1, add_mul, Complex.exp_add]
  ring

end GeneralLinearForms.Proofs₂.CayleyDualSide
