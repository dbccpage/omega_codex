import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.RestrictionNormBounds.InverseLogIntegrality

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultivariableSenOperator.Leaf AbsoluteGrothendieck.UltrametricPolydiscs MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] {S : W4Base p Cp G} {D : FormalLogarithmData S}

theorem subst_primePowLog_inverseLogScaledFamily_eq_self {n : ℕ} {Z Z' W' ω : Fin S.g → S.PS}
    (hZc : ∀ i, constantCoeff (Z i) = 0) (hZ'c : ∀ i, constantCoeff (Z' i) = 0)
    (hW : ∀ i, constantCoeff (W' i) = 0) (hZW : ∀ j, subst Z' (W' j) = X j)
    (hωc : ∀ i, constantCoeff (ω i) = 0)
    (hωZ : ∀ i, subst Z (ω i) = scale ((p : Cp) ^ S.g) (Z' i)) (f : S.PS) :
    subst (primePowLogFamily D n) (subst Z (subst ω (subst (inverseLogScaledFamily D (n + S.g) W') f))) = f := by
  set m := n + S.g with hm
  have hv : HasSubst (primePowLogFamily D n) := hasSubst_primePowLogFamily D n
  have hsm : HasSubst (primePowLogFamily D m) := hasSubst_primePowLogFamily D m
  have hZ : HasSubst Z := hasSubst_of_constantCoeff_zero hZc
  have hZ' : HasSubst Z' := hasSubst_of_constantCoeff_zero hZ'c
  have hω : HasSubst ω := hasSubst_of_constantCoeff_zero hωc
  have hz : HasSubst (inverseLogScaledFamily D m W') := hasSubst_of_constantCoeff_zero (constantCoeff_inverseLogScaledFamily hW)
  have hq : HasSubst (invPrimePowScaledFamily m W') := hasSubst_of_constantCoeff_zero (constantCoeff_invPrimePowScaledFamily hW)
  have hZvc : ∀ i, constantCoeff (subst (primePowLogFamily D n) (Z i)) = 0 := fun i => by
    rw [const_subst (constantCoeff_primePowLogFamily D n), hZc i]
  have hZv : HasSubst (fun i => subst (primePowLogFamily D n) (Z i)) := hasSubst_of_constantCoeff_zero hZvc
  have hyc : ∀ i, constantCoeff (subst (primePowLogFamily D m) (Z' i)) = 0 := fun i => by
    rw [const_subst (constantCoeff_primePowLogFamily D m), hZ'c i]
  have hy : HasSubst (fun i => subst (primePowLogFamily D m) (Z' i)) := hasSubst_of_constantCoeff_zero hyc
  have hp : ((p : Cp) ^ m) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have esig : (fun j => C ((p : Cp) ^ S.g) * primePowLogFamily D n j) = primePowLogFamily D m := by
    funext j
    rw [primePowLogFamily, primePowLogFamily, ← mul_assoc, ← map_mul, ← pow_add, add_comm S.g n]
  have eB : (fun i => subst (fun i => subst (primePowLogFamily D n) (Z i)) (ω i)) =
      fun i => subst (primePowLogFamily D m) (Z' i) := by
    funext i
    rw [← subst_comp_subst_apply hZ hv, hωZ i, subst_scale hv, esig]
  have eW : ∀ j, subst (fun i => subst (primePowLogFamily D m) (Z' i)) (W' j) = primePowLogFamily D m j := fun j => by
    rw [← subst_comp_subst_apply hZ' hsm, hZW j, subst_X hsm]
  have eq : (fun j => subst (fun i => subst (primePowLogFamily D m) (Z' i)) (invPrimePowScaledFamily m W' j)) = D.l := by
    funext j
    rw [invPrimePowScaledFamily, subst_C_mul_series hy, eW j, primePowLogFamily, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hp, map_one,
      one_mul]
  have eC : (fun i => subst (fun i => subst (primePowLogFamily D m) (Z' i)) (inverseLogScaledFamily D m W' i)) = X := by
    funext i
    show subst (fun i => subst (primePowLogFamily D m) (Z' i)) (subst (invPrimePowScaledFamily m W') (D.li i)) = X i
    rw [subst_comp_subst_apply hq hy, eq, D.subst_inverse_right i]
  rw [subst_comp_subst_apply hZ hv, subst_comp_subst_apply hω hZv, eB,
    subst_comp_subst_apply hz hy, eC, subst_self]
  rfl

end

end AbsoluteGrothendieck.TiltCurvesLeaf
