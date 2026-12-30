import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.DualZetaIntegral.IntegrandReduction

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.GodementJacquetDualZetaIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem units_map_pinf_io (hc : St_cmp) (l : Pl k) (t : (l.adicCompletion k)ˣ) : Units.map (pinf (k := k)).toMonoidHom (io l t) = 1 := by
  apply Units.ext
  show pinf (io l t).val = 1
  rw [io, GeneralLinearForms.Proofs₂.LogNormDetLemmas.infiniteComponent_det₂, ((hc k 1).jF l _).1]
  simp

theorem exA (hc : St_cmp) (T : Finset (Pl k)) (al : ∀ l : Pl k, (l.adicCompletion k)ˣ) (hal : ∀ u ∉ T, al u = 1) : ∃ aT : (Ad k)ˣ, pinf aT.val = 1 ∧ ∀ u, pv u aT.val = (al u).val := by
  refine ⟨∏ l ∈ T, (io l ((al l)⁻¹))⁻¹, ?_, fun u => ?_⟩
  · have : Units.map (pinf (k := k)).toMonoidHom (∏ l ∈ T, (io l ((al l)⁻¹))⁻¹) = 1 := by
      rw [map_prod]
      exact Finset.prod_eq_one fun l _ => by rw [map_inv, units_map_pinf_io hc, inv_one]
    exact congrArg Units.val this
  · rw [component_prod hc T (fun l => (al l)⁻¹) u]
    split_ifs with h
    · simp
    · simp [hal u h]

theorem scalar_mul_val_apply₂ {R : Type} [CommRing R] (z : Rˣ) (y : GL (Fin n) R) (a b : Fin n) : (blockScalarDiagonal n z * y).val a b = z.val * y.val a b := by
  rw [Units.val_mul]
  show (Matrix.diagonal (fun a : Fin n => if a.val < n then z.val else 1) * y.val) a b = _
  rw [Matrix.diagonal_mul, if_pos a.2]

theorem det_scalarMatrix₄ {R : Type} [CommRing R] (z : Rˣ) : GeneralLinearGroup.det (blockScalarDiagonal n z : GL (Fin n) R) = z ^ n := by
  apply Units.ext
  rw [GeneralLinearGroup.val_det_apply]
  show (Matrix.diagonal (fun a : Fin n => if a.val < n then z.val else 1)).det = _
  rw [Matrix.det_diagonal]
  simp

theorem ideleLogNorm_pow (hl : IdeleLogNormProperties k) (z : (Ad k)ˣ) (m : ℕ) : ln (z ^ m) = m * ln z := by
  induction m with
  | zero =>
    have := hl.mul 1 1
    rw [mul_one] at this
    simp; linarith
  | succ m ih => rw [pow_succ, hl.mul, ih]; push_cast; ring

theorem logNormDet_scalar_mul (hl : IdeleLogNormProperties k) (z : (Ad k)ˣ) (y : G k n) : lnd (blockScalarDiagonal n z * y) = n * ln z + lnd y := by
  rw [logNormDet_mul₆ hl]; congr 1
  unfold lnd; rw [det_scalarMatrix₄, ideleLogNorm_pow hl]

theorem inv_iff' (u : Pl k) (y : G k n) : (∀ i, ‖pv u (MatrixZetaIntegrals.vec y.valᵀ i)‖ ≤ 1) ↔ MatrixZetaIntegrals.Inv (gv u y) := by
  constructor
  · intro h a b
    have := h (finProdFinEquiv (b, a))
    rwa [vec_apply_finProdFinEquiv] at this
  · intro h i
    exact h _ _

theorem vec_tr {R : Type} (X : Matrix (Fin n) (Fin n) R) (i : Fin (n * n)) : MatrixZetaIntegrals.vec Xᵀ i = X i.modNat i.divNat := rfl

theorem productFunction_scalar_substitution (P T : Finset (Pl k)) (hTP : T ⊆ P) (Ψ : ∀ u : Pl k, Mx n (u.adicCompletion k) → ℂ) (b' : (Fin (n * n) → EE k) → ℂ) (al : ∀ l : Pl k, (l.adicCompletion k)ˣ) (hal : ∀ u ∉ T, al u = 1)
    (d aT : (Ad k)ˣ) (h1 : pinf aT.val = 1) (h2 : ∀ u, pv u aT.val = (al u).val) (y : G k n) :
    AdelicProductTestFunction P Ψ b' (fun i => (d⁻¹).val * MatrixZetaIntegrals.vec (blockScalarDiagonal n (d * aT) * y).valᵀ i) = if ∀ u ∉ P, MatrixZetaIntegrals.Inv (gv u y) then H0 P Ψ al b' y else 0 := by
  have e : (fun i => (d⁻¹).val * MatrixZetaIntegrals.vec (blockScalarDiagonal n (d * aT) * y).valᵀ i) = fun i => aT.val * MatrixZetaIntegrals.vec y.valᵀ i := by
    funext i
    rw [vec_tr, vec_tr, scalar_mul_val_apply₂, Units.val_mul, ← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul]
  rw [e]
  unfold AdelicProductTestFunction H0
  refine if_congr (forall₂_congr fun u hu => ?_) ?_ rfl
  · rw [← inv_iff']
    refine forall_congr' fun i => ?_
    rw [map_mul, h2, hal u (fun h => hu (hTP h))]; simp
  · congr 1
    · congr 1
      funext i
      rw [Function.comp_apply, map_mul, h1, one_mul, vec_tr, vec_tr]; rfl
    · refine Finset.prod_congr rfl fun u _ => ?_
      congr 1
      funext a b
      show pv u (aT.val * MatrixZetaIntegrals.vec y.valᵀ (finProdFinEquiv (a, b))) = _
      rw [vec_apply_finProdFinEquiv, map_mul, h2]; rfl

end GeneralLinearForms.Proofs₂.GodementJacquetDualZetaIntegral
