import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.Gluing.RowBounds

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

namespace GeneralLinearForms.Proofs₂.GluingOpenCell
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros

variable {m : ℕ}

theorem bad_fin {F : Type} [Field F] [Algebra ℝ F] (B : Matrix (Fin m) (Fin m) F) :
    {t : ℝ | (B + Matrix.scalar _ (algebraMap ℝ F t)).det = 0}.Finite := by
  have hp : (-B).charpoly ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  refine Set.Finite.subset (((-B).charpoly.rootSet_finite F).preimage ((algebraMap ℝ F).injective.injOn)) fun t ht => ?_
  rw [Set.mem_preimage, Polynomial.mem_rootSet]
  refine ⟨hp, ?_⟩
  rw [Polynomial.coe_aeval_eq_eval, Matrix.eval_charpoly, sub_neg_eq_add, add_comm]
  exact ht

theorem comp_fin {R F : Type} [CommRing R] [Field F] [Algebra ℝ R] [Algebra ℝ F] (π : R →+* F) (hπ : ∀ t, π (algebraMap ℝ R t) = algebraMap ℝ F t)
    (A : Matrix (Fin m) (Fin m) R) : {t : ℝ | π (A + Matrix.scalar _ (algebraMap ℝ R t)).det = 0}.Finite := by
  have := bad_fin (π.mapMatrix A)
  convert this using 3 with t
  rw [RingHom.map_det, map_add]
  have e : π.mapMatrix (Matrix.scalar (Fin m) (algebraMap ℝ R t)) = Matrix.scalar (Fin m) (algebraMap ℝ F t) := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.scalar_apply, Matrix.diagonal_apply]
    split_ifs
    · exact hπ t
    · exact map_zero π
  rw [e]

theorem unit_fin (k : Type) [Field k] [NumberField k] (A : Matrix (Fin m) (Fin m) (EE k)) :
    {t : ℝ | ¬ IsUnit (A + Matrix.scalar _ (algebraMap ℝ (EE k) t)).det}.Finite := by
  have h1 := fun w : {w : InfinitePlace k // w.IsReal} =>
    comp_fin ((Pi.evalRingHom (fun _ => ℝ) w).comp (RingHom.fst _ _) : EE k →+* ℝ) (fun _ => rfl) A
  have h2 := fun w : {w : InfinitePlace k // w.IsComplex} =>
    comp_fin ((Pi.evalRingHom (fun _ => ℂ) w).comp (RingHom.snd _ _) : EE k →+* ℂ) (fun _ => rfl) A
  refine Set.Finite.subset ((Set.finite_iUnion h1).union (Set.finite_iUnion h2)) fun t ht => ?_
  by_contra hc
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists] at hc
  refine ht (Prod.isUnit_iff.2 ⟨Pi.isUnit_iff.2 fun w => isUnit_iff_ne_zero.2 (hc.1 w), Pi.isUnit_iff.2 fun w => isUnit_iff_ne_zero.2 (hc.2 w)⟩)

theorem alg {R : Type} [CommRing R] (g : GL (Fin (m + 1)) R) (hA : IsUnit (g.val.submatrix Fin.castSucc Fin.castSucc).det) :
    ∃ (ρ : Fin m → R) (p : GL (Fin (m + 1)) R), HasLastRowZeroOffDiagonal p ∧ row ρ * p = g := by
  obtain ⟨A, hAd⟩ : ∃ A, A = g.val.submatrix Fin.castSucc Fin.castSucc := ⟨_, rfl⟩
  rw [← hAd] at hA
  obtain ⟨r, hr⟩ : ∃ r : Fin m → R, r = fun b => g.val (Fin.last m) b.castSucc := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = r ᵥ* A⁻¹ := ⟨_, rfl⟩
  have e : ρ ᵥ* A = r := by rw [hρ, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hA, Matrix.vecMul_one]
  refine ⟨ρ, row (-ρ) * g, fun b hb => ?_, by rw [← GeneralLinearForms.Proofs₂.UnitEntryDecomposition.row_inv, mul_inv_cancel_left]⟩
  obtain ⟨b', rfl⟩ : ∃ b' : Fin m, b = b'.castSucc := ⟨⟨b, hb⟩, rfl⟩
  rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_castSucc]
  have e' := congrFun e b'
  rw [hr] at e'
  simp only [Matrix.vecMul, dotProduct, hAd, Matrix.submatrix_apply] at e'
  rw [← e']
  simp only [GeneralLinearForms.Proofs₂.GluingDensity.row_apply]
  simp [Fin.ext_iff, Fin.val_last, (Fin.is_lt _).ne']

end GeneralLinearForms.Proofs₂.GluingOpenCell
