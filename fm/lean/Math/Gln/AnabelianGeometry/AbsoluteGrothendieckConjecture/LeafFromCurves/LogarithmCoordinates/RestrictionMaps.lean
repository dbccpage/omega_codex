import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.LogarithmCoordinates.Derivation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeFormalGroup.Restriction.Basic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeFormalGroup.Restriction.Derivation

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultivariableSenOperator.Leaf AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RestrictionMapIdentities MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable {S : W4Base p Cp G} (D : FormalLogarithmData S)

def primePowScaledLog (n : ℕ) : Fin S.g → S.PS := fun j => C ((p : Cp) ^ n) * D.l j

theorem constantCoeff_primePowScaledLog (n : ℕ) (j : Fin S.g) : constantCoeff (primePowScaledLog D n j) = 0 := constantCoeff_C_mul_log D _ j

theorem hasSubst_primePowScaledLog (n : ℕ) : HasSubst (primePowScaledLog D n) := hasSubst_C_mul_log D _

def levelRestrictionHom₂ (n : ℕ) : S.Ainf →+* S.PS :=
  (substAlgHom (hasSubst_primePowScaledLog D n)).toRingHom.comp (ainfExpMap S)

theorem levelRestriction_eq_subst_primePowScaledLog (n : ℕ) (x : S.Ainf) : D.k n x = subst (primePowScaledLog D n) (ainfExpMap S x) := rfl

theorem levelRestriction_eq_levelRestrictionHom (n : ℕ) (x : S.Ainf) : D.k n x = levelRestrictionHom₂ D n x := by
  rw [levelRestrictionHom₂, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom]
  rfl

theorem levelRestriction_monomial (n : ℕ) (a : padicRationalSpace p S.h) (f : S.PS) :
    D.k n (S.mono a f) = subst (primePowScaledLog D n) f * subst (primePowScaledLog D n) (S.expLin (S.lin a)) := by
  rw [levelRestriction_eq_subst_primePowScaledLog, restriction_Psi_mono, subst_mul (hasSubst_primePowScaledLog D n)]

theorem levelRestriction_C (n : ℕ) (c : Cp) : D.k n (S.mono 0 (C c)) = C c := by
  rw [levelRestriction_monomial, aedeca_lin_zero, aedeca_expLin_zero,
    subst_C, ← coe_substAlgHom (hasSubst_primePowScaledLog D n), map_one, mul_one]

theorem levelRestriction_scaled_X_eq_log (n : ℕ) (j : Fin S.g) :
    D.k n (S.mono 0 (C (((p : Cp) ^ n)⁻¹) * X j)) = D.l j := by
  rw [levelRestriction_monomial, aedeca_lin_zero, aedeca_expLin_zero,
    ← coe_substAlgHom (hasSubst_primePowScaledLog D n), map_one, mul_one, map_mul,
    coe_substAlgHom, subst_C, subst_X (hasSubst_primePowScaledLog D n), primePowScaledLog, ← mul_assoc, ← map_mul]
  have hp : ((p : Cp) ^ n) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  rw [inv_mul_cancel₀ hp, map_one, one_mul]

theorem constantCoeff_levelRestriction₂ (n : ℕ) (x : S.Ainf) : constantCoeff (D.k n x) = ainfConstantTermEval S x := by
  have h : (constantCoeff.comp (levelRestrictionHom₂ D n) : S.Ainf →+* Cp) = ainfConstantTermEval S := by
    apply Ideal.Quotient.ringHom_ext
    apply AddMonoidAlgebra.ringHom_ext
    · intro b
      show constantCoeff (levelRestrictionHom₂ D n (S.mono 0 b)) = ainfConstantTermEval S (S.mono 0 b)
      rw [← levelRestriction_eq_levelRestrictionHom, levelRestriction_monomial, map_mul,
        constantCoeff_subst_of_constantCoeff_eq_zero (hasSubst_primePowScaledLog D n) (constantCoeff_primePowScaledLog D n),
        constantCoeff_subst_of_constantCoeff_eq_zero (hasSubst_primePowScaledLog D n) (constantCoeff_primePowScaledLog D n), constantEval_mono,
        aedeca_lin_zero, aedeca_expLin_zero, map_one, mul_one]
    · intro a
      show constantCoeff (levelRestrictionHom₂ D n (S.mono a 1)) = ainfConstantTermEval S (S.mono a 1)
      rw [← levelRestriction_eq_levelRestrictionHom, levelRestriction_monomial, map_mul,
        constantCoeff_subst_of_constantCoeff_eq_zero (hasSubst_primePowScaledLog D n) (constantCoeff_primePowScaledLog D n),
        constantCoeff_subst_of_constantCoeff_eq_zero (hasSubst_primePowScaledLog D n) (constantCoeff_primePowScaledLog D n), constantEval_mono,
        map_one, one_mul, cc_expLin]
  rw [levelRestriction_eq_levelRestrictionHom, ← h]
  rfl

theorem subst_pSeries_sig_eq_sig_succ (n : ℕ) (j : Fin S.g) : subst D.pp (primePowScaledLog D n j) = primePowScaledLog D (n + 1) j := by
  rw [primePowScaledLog, primePowScaledLog, subst_mul (hasSubst_mulByPrime D), subst_C, subst_pSeries_curveLog, ← mul_assoc, ← map_mul, pow_succ]

theorem levelRestriction_succ (n : ℕ) (x : S.Ainf) : D.k (n + 1) x = subst D.pp (D.k n x) := by
  rw [levelRestriction_eq_subst_primePowScaledLog, levelRestriction_eq_subst_primePowScaledLog, subst_comp_subst_apply (hasSubst_primePowScaledLog D n) (hasSubst_mulByPrime D),
    funext (subst_pSeries_sig_eq_sig_succ D n)]

theorem curveDerivation_C_mul (c : Cp) (f : S.PS) : D.ds (C c * f) = C c * D.ds f := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have : D.ds (C c) = 0 := D.ds.map_algebraMap c
  rw [this, mul_zero, add_zero]

end

end AbsoluteGrothendieck.TiltCurvesLeaf
