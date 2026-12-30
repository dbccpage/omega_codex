import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.FormalCoordinates.DecompositionDefs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.FormalCoordinates.CoordinateLogarithms

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.FormalCoordinates₂
open MvPowerSeries AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup
  AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime] {d e : ℕ} {act : OpenInertiaAction p (d + 1 + e)}
  {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}

section Co
variable {σ K : Type} [Field K]

theorem coeff_W (k : σ) (G : MvPowerSeries σ K) (I : σ →₀ ℕ) :
    coeff I (X k * pderiv (R := K) k G) = (I k : K) * coeff I G := by
  classical
  rw [X, coeff_monomial_mul]
  split_ifs with h
  · have h1 : 1 ≤ I k := by simpa using h k
    rw [coeff_pderiv, tsub_add_cancel_of_le h, one_mul, Finsupp.tsub_apply, Finsupp.single_eq_same,
      Nat.cast_sub h1, Nat.cast_one, sub_add_cancel, mul_comm]
  · have h1 : I k = 0 := by
      by_contra h2
      exact h (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 h2))
    rw [h1, Nat.cast_zero, zero_mul]

theorem mvPowerSeries_pderiv_rescale (q : K) (k : σ) (G : MvPowerSeries σ K) :
    pderiv (R := K) k (rescale (fun _ => q) G) = C q * rescale (fun _ => q) (pderiv (R := K) k G) := by
  ext I
  rw [coeff_pderiv, coeff_C_mul, coeff_rescale, coeff_rescale, coeff_pderiv,
    Finsupp.prod_add_index' (fun _ => pow_zero q) (fun _ _ _ => pow_add q _ _),
    Finsupp.prod_single_index (h := fun _ => HPow.hPow q) (pow_zero q)]
  ring

theorem W_rescale (q : σ → K) (k : σ) (G : MvPowerSeries σ K) :
    X k * pderiv (R := K) k (rescale q G) = rescale q (X k * pderiv (R := K) k G) := by
  ext I
  rw [coeff_W, coeff_rescale, coeff_rescale, coeff_W]
  ring

theorem mvPowerSeries_pderiv_map₂ {K' : Type} [Field K'] (io : K →+* K') (k : σ) (G : MvPowerSeries σ K) :
    pderiv (R := K') k (map io G) = map io (pderiv (R := K) k G) := by
  ext I
  rw [coeff_pderiv, coeff_map, coeff_map, coeff_pderiv, map_mul, map_add, map_natCast, map_one]
end Co

theorem W_Eul (k : Fin (d + 1 + e)) (G : padicComplexPowerSeries p (d + 1 + e)) :
    X k * pderiv (R := ℂ_[p]) k (partialEulerOperator₂ G) = partialEulerOperator₂ (X k * pderiv (R := ℂ_[p]) k G) := by
  ext I
  simp only [partialEulerOperator₂, coeff_W, map_sum (coeff I), Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem pderiv_B {B : padicComplexPowerSeries p (d + 1 + e)}
    (hB : ∀ I : Fin (d + 1 + e) →₀ ℕ, (∃ j : Fin (d + 1), I (Fin.castAdd e j) ≠ 0) → coeff I B = 0)
    (j : Fin (d + 1)) : pderiv (R := ℂ_[p]) (Fin.castAdd e j) B = 0 := by
  ext I
  rw [coeff_pderiv, hB _ ⟨j, by simp⟩, zero_mul, map_zero]

section Ev
variable {CC : Type} [Field CC] [CharZero CC] {h : ℕ} (io : ℂ_[p] →+* CC) (t : Fin h → CC)

omit [CharZero CC] in
theorem constantCoeff_C_mul_X₂ (y : CC) : constantCoeff (PowerSeries.C y * PowerSeries.X : PowerSeries CC) = 0 := by
  rw [map_mul]; exact mul_eq_zero_of_right _ PowerSeries.constantCoeff_X

omit [CharZero CC] in
theorem ev_hs : HasSubst (fun k : Fin h => (PowerSeries.C (t k) * PowerSeries.X : PowerSeries CC)) :=
  hasSubst_of_constantCoeff_zero fun _ => constantCoeff_C_mul_X₂ _

def lineEvalRingHom : padicComplexPowerSeries p h →+* PowerSeries CC := (substAlgHom (R := CC) (ev_hs t)).toRingHom.comp (map io)

omit [CharZero CC] in
theorem lineEval_eq_lineEvalRingHom (G : padicComplexPowerSeries p h) : lineEval io t G = lineEvalRingHom io t G :=
  (congrFun (coe_substAlgHom (ev_hs t)) (map io G)).symm

omit [CharZero CC] in
theorem lineEvalRingHom_X (k : Fin h) : lineEvalRingHom io t (X k) = PowerSeries.C (t k) * PowerSeries.X := by
  rw [← lineEval_eq_lineEvalRingHom, lineEval, map_X, subst_X (ev_hs t)]

omit [CharZero CC] in
theorem lineEvalRingHom_C (a : ℂ_[p]) : lineEvalRingHom io t (C a) = PowerSeries.C (io a) := by
  rw [← lineEval_eq_lineEvalRingHom, lineEval, map_C, subst_C]
  rfl

theorem ev_cc (G : padicComplexPowerSeries p h) : PowerSeries.constantCoeff (lineEvalRingHom io t G) = io (constantCoeff G) := by
  rw [← lineEval_eq_lineEvalRingHom, lineEval]
  exact (constantCoeff_subst_eq_constantCoeff (fun _ => constantCoeff_C_mul_X₂ _) _).trans (constantCoeff_map io G)

theorem derivative_lineEvalRingHom (G : padicComplexPowerSeries p h) : PowerSeries.derivative (R := CC) (lineEvalRingHom io t G) =
    ∑ k, PowerSeries.C (t k) * lineEvalRingHom io t (pderiv (R := ℂ_[p]) k G) := by
  rw [← lineEval_eq_lineEvalRingHom, lineEval]
  refine (pderiv_subst_chain_rule₃ (fun k => constantCoeff_C_mul_X₂ (t k)) () (map io G)).trans (Finset.sum_congr rfl fun k _ => ?_)
  have h1 : pderiv (R := CC) () (PowerSeries.C (t k) * PowerSeries.X : PowerSeries CC) = PowerSeries.C (t k) := by
    change PowerSeries.derivative (R := CC) _ = _
    rw [Derivation.leibniz, PowerSeries.derivative_X, PowerSeries.derivative_C, smul_zero, add_zero, smul_eq_mul,
      mul_one]
  rw [h1, mvPowerSeries_pderiv_map₂, ← lineEval_eq_lineEvalRingHom, lineEval, mul_comm]

omit [CharZero CC] in
theorem ev_rescale (q : ℂ_[p]) (G : padicComplexPowerSeries p h) :
    lineEvalRingHom io t (rescale (fun _ => q) G) = PowerSeries.rescale (io q) (lineEvalRingHom io t G) := by
  have h1 : map io (rescale (fun _ => q) G) = rescale (fun _ => io q) (map io G) := by
    ext I
    simp only [coeff_map, coeff_rescale, map_mul, Finsupp.prod, map_prod, map_pow]
  rw [← lineEval_eq_lineEvalRingHom, ← lineEval_eq_lineEvalRingHom, lineEval, lineEval, h1, PowerSeries.rescale_eq, rescale_eq_subst, rescale_eq_subst,
    subst_comp_subst_apply (HasSubst.smul_X _) (ev_hs t), subst_comp_subst_apply (ev_hs t) (HasSubst.smul_X _)]
  congr 1
  funext k
  rw [← rescale_eq_subst, ← PowerSeries.rescale_eq, map_mul, PowerSeries.rescale_X]
  change subst _ (io q • (X k : MvPowerSeries (Fin h) CC)) = _
  rw [subst_smul (ev_hs t), subst_X (ev_hs t), PowerSeries.smul_eq_C_mul]
  have h2 : PowerSeries.rescale (io q) (PowerSeries.C (t k)) = PowerSeries.C (t k) := by
    ext n
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C]
    split_ifs with hn <;> simp [hn]
  rw [h2]
  ring

omit [CharZero CC] in
theorem lineEvalRingHom_oneVarSubst (a : MvPowerSeries (Fin 1) ℂ_[p]) {L : padicComplexPowerSeries p h} (hL : constantCoeff L = 0) {y : CC}
    (hy : lineEvalRingHom io t L = PowerSeries.C y * PowerSeries.X) :
    lineEvalRingHom io t (oneVarSubst a L) = lineEvalRingHom io (fun _ : Fin 1 => y) a := by
  have hs : HasSubst (fun _ : Fin 1 => L) := hasSubst_of_constantCoeff_zero fun _ => hL
  rw [← lineEval_eq_lineEvalRingHom, ← lineEval_eq_lineEvalRingHom, lineEval, lineEval, oneVarSubst, map_subst hs, subst_comp_subst_apply (hs.map io) (ev_hs t)]
  congr 1
  funext _
  rw [← hy, ← lineEval_eq_lineEvalRingHom, lineEval]
end Ev

end
end AbsoluteGrothendieck.PointsSpecialisationsForms.FormalCoordinates₂
