import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeFormalGroup.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeFormalGroup.Restriction.ChainRule
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.RestrictionMaps.Frobenius

namespace AbsoluteGrothendieck.MultivariableSenOperator.Leaf

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.LeafG AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.KummerRestrictionMaps AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RestrictionMapIdentities MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable (S : W4Base p Cp G) (hgh : S.g = S.h)

theorem constantCoeff_subst_of_constantCoeff_eq_zero {σ τ : Type*} [Finite σ] {a : σ → MvPowerSeries τ Cp} (ha : HasSubst a)
    (ha0 : ∀ s, constantCoeff (a s) = 0) (f : MvPowerSeries σ Cp) :
    constantCoeff (subst a f) = constantCoeff f := by
  have hf : f = C (constantCoeff f) + (f - C (constantCoeff f)) := by ring
  have h0 : constantCoeff (f - C (constantCoeff f)) = 0 := by simp
  rw [hf, subst_add ha, subst_C, map_add, constantCoeff_subst_eq_zero ha ha0 h0, map_add,
    constantCoeff_C, h0]
  simp

theorem hasSubst_Xi (i : Fin S.g) : HasSubst (fun _ : Fin 1 => (X i : S.PS)) :=
  hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X i

theorem constantCoeff_logOnePlusVar (i : Fin S.g) : constantCoeff (logOnePlusVar S i) = 0 :=
  constantCoeff_subst_eq_zero (hasSubst_Xi S i) (fun _ => constantCoeff_X i) mulFormalLog_const

theorem constantCoeff_multLeafLogCoord (j : Fin S.g) : constantCoeff (multLeafLogCoord S hgh j) = 0 := by
  simp [multLeafLogCoord, map_sum, constantCoeff_logOnePlusVar]

def scaledLogFamily (n : ℕ) : Fin S.g → S.PS := fun j => C ((p : Cp) ^ n) * multLeafLogCoord S hgh j

theorem scaledLogFamily_const (n : ℕ) (j : Fin S.g) : constantCoeff (scaledLogFamily S hgh n j) = 0 := by
  simp [scaledLogFamily, constantCoeff_multLeafLogCoord]

theorem hasSubst_scaledLogFamily (n : ℕ) : HasSubst (scaledLogFamily S hgh n) :=
  hasSubst_of_constantCoeff_zero (scaledLogFamily_const S hgh n)

def restrictionRingHom (n : ℕ) : S.Ainf →+* S.PS :=
  (substAlgHom (hasSubst_scaledLogFamily S hgh n)).toRingHom.comp (ainfExpMap S)

theorem ainfExpMapScaled_eq_restrictionRingHom (n : ℕ) (x : S.Ainf) : ainfExpMapScaled S hgh n x = restrictionRingHom S hgh n x := by
  rw [restrictionRingHom, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom]
  rfl

theorem ainfExpMapScaled_eq_subst_scaledLogFamily (n : ℕ) (x : S.Ainf) :
    ainfExpMapScaled S hgh n x = subst (scaledLogFamily S hgh n) (ainfExpMap S x) := rfl

theorem restriction_Psi_mono (a : padicRationalSpace p S.h) (f : S.PS) :
    ainfExpMap S (S.mono a f) = f * S.expLin (S.lin a) := by
  exact groupAlgebraExpMap_single S a f

theorem ainfExpMapScaled_add (n : ℕ) (x y : S.Ainf) :
    ainfExpMapScaled S hgh n (x + y) = ainfExpMapScaled S hgh n x + ainfExpMapScaled S hgh n y := by
  simp only [ainfExpMapScaled_eq_restrictionRingHom, map_add]

theorem ainfExpMapScaled_mul (n : ℕ) (x y : S.Ainf) :
    ainfExpMapScaled S hgh n (x * y) = ainfExpMapScaled S hgh n x * ainfExpMapScaled S hgh n y := by
  simp only [ainfExpMapScaled_eq_restrictionRingHom, map_mul]

theorem ainfExpMapScaled_mono (n : ℕ) (a : padicRationalSpace p S.h) (f : S.PS) :
    ainfExpMapScaled S hgh n (S.mono a f) =
      subst (scaledLogFamily S hgh n) f * subst (scaledLogFamily S hgh n) (S.expLin (S.lin a)) := by
  rw [ainfExpMapScaled_eq_subst_scaledLogFamily, restriction_Psi_mono, subst_mul (hasSubst_scaledLogFamily S hgh n)]

theorem restriction_const (n : ℕ) (c : Cp) : ainfExpMapScaled S hgh n (S.mono 0 (C c)) = C c := by
  rw [ainfExpMapScaled_mono, AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.aedeca_lin_zero, AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.aedeca_expLin_zero,
    subst_C, ← coe_substAlgHom (hasSubst_scaledLogFamily S hgh n), map_one, mul_one]

theorem restriction_scaled_var (n : ℕ) (j : Fin S.g) :
    ainfExpMapScaled S hgh n (S.mono 0 (C (((p : Cp) ^ n)⁻¹) * X j)) = multLeafLogCoord S hgh j := by
  rw [ainfExpMapScaled_mono, AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.aedeca_lin_zero, AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.aedeca_expLin_zero,
    ← coe_substAlgHom (hasSubst_scaledLogFamily S hgh n), map_one, mul_one, map_mul,
    coe_substAlgHom, subst_C, subst_X (hasSubst_scaledLogFamily S hgh n), scaledLogFamily,
    ← mul_assoc, ← map_mul]
  have hp : ((p : Cp) ^ n) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  rw [inv_mul_cancel₀ hp, map_one, one_mul]

theorem constantCoeff_ainfExpMapScaled (n : ℕ) (x : S.Ainf) : constantCoeff (ainfExpMapScaled S hgh n x) = ainfConstantTermEval S x := by
  have h : (constantCoeff.comp (restrictionRingHom S hgh n) : S.Ainf →+* Cp) = ainfConstantTermEval S := by
    apply Ideal.Quotient.ringHom_ext
    apply AddMonoidAlgebra.ringHom_ext
    · intro b
      show constantCoeff (restrictionRingHom S hgh n (S.mono 0 b)) = ainfConstantTermEval S (S.mono 0 b)
      rw [← ainfExpMapScaled_eq_restrictionRingHom, ainfExpMapScaled_mono, map_mul,
        constantCoeff_subst_of_constantCoeff_eq_zero (hasSubst_scaledLogFamily S hgh n) (scaledLogFamily_const S hgh n),
        constantCoeff_subst_of_constantCoeff_eq_zero (hasSubst_scaledLogFamily S hgh n) (scaledLogFamily_const S hgh n), constantEval_mono,
        AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.aedeca_lin_zero, AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.aedeca_expLin_zero, map_one, mul_one]
    · intro a
      show constantCoeff (restrictionRingHom S hgh n (S.mono a 1)) = ainfConstantTermEval S (S.mono a 1)
      rw [← ainfExpMapScaled_eq_restrictionRingHom, ainfExpMapScaled_mono, map_mul,
        constantCoeff_subst_of_constantCoeff_eq_zero (hasSubst_scaledLogFamily S hgh n) (scaledLogFamily_const S hgh n),
        constantCoeff_subst_of_constantCoeff_eq_zero (hasSubst_scaledLogFamily S hgh n) (scaledLogFamily_const S hgh n), constantEval_mono,
        map_one, one_mul, AbsoluteGrothendieck.LeafBundles.LeafBundleExample.cc_expLin]
  rw [ainfExpMapScaled_eq_restrictionRingHom, ← h]
  rfl

theorem hasSubst_multiplicativePSeries : HasSubst (multiplicativePSeries S) :=
  hasSubst_of_constantCoeff_zero (multiplicativePSeries_const S)

theorem subst_multiplicativePSeries_logOnePlusVar (i : Fin S.g) :
    subst (multiplicativePSeries S) (logOnePlusVar S i) = C (p : Cp) * logOnePlusVar S i := by
  have hL : (mulFormalLog (Cp := Cp)) = logOneAddSeries := rfl
  have h1 := subst_one_add_X_pow_sub_one_logOneAddSeries (Cp := Cp) p (Fact.out : p.Prime).ne_zero
  have h2 := congrArg (subst (fun _ : Fin 1 => (X i : S.PS))) h1
  rw [subst_comp_subst_apply (hasSubst_one_add_X_pow_sub_one₂ p) (hasSubst_Xi S i)] at h2
  rw [logOnePlusVar, subst_comp_subst_apply (hasSubst_Xi S i) (hasSubst_multiplicativePSeries S), hL]
  have h3 : (fun _ : Fin 1 => subst (multiplicativePSeries S) (X i : S.PS)) =
      fun _ : Fin 1 => subst (fun _ : Fin 1 => (X i : S.PS))
        ((1 + X (0 : Fin 1)) ^ p - 1 : MvPowerSeries (Fin 1) Cp) := by
    funext s
    rw [subst_X (hasSubst_multiplicativePSeries S), ← coe_substAlgHom (hasSubst_Xi S i), map_sub,
      map_pow, map_add, map_one, substAlgHom_X]
    rfl
  rw [h3, h2, ← coe_substAlgHom (hasSubst_Xi S i), map_mul, coe_substAlgHom, subst_C]

theorem subst_multiplicativePSeries_multLeafLogCoord (j : Fin S.g) :
    subst (multiplicativePSeries S) (multLeafLogCoord S hgh j) = C (p : Cp) * multLeafLogCoord S hgh j := by
  rw [multLeafLogCoord, ← coe_substAlgHom (hasSubst_multiplicativePSeries S), map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, coe_substAlgHom, subst_C, subst_multiplicativePSeries_logOnePlusVar]
  ring

theorem ainfExpMapScaled_succ (n : ℕ) (x : S.Ainf) :
    ainfExpMapScaled S hgh (n + 1) x = subst (multiplicativePSeries S) (ainfExpMapScaled S hgh n x) := by
  rw [ainfExpMapScaled_eq_subst_scaledLogFamily, ainfExpMapScaled_eq_subst_scaledLogFamily,
    subst_comp_subst_apply (hasSubst_scaledLogFamily S hgh n) (hasSubst_multiplicativePSeries S)]
  congr 1
  funext j
  rw [scaledLogFamily, scaledLogFamily, ← coe_substAlgHom (hasSubst_multiplicativePSeries S), map_mul, coe_substAlgHom,
    subst_C, subst_multiplicativePSeries_multLeafLogCoord, pow_succ, map_mul]
  ring

end

end AbsoluteGrothendieck.MultivariableSenOperator.Leaf
