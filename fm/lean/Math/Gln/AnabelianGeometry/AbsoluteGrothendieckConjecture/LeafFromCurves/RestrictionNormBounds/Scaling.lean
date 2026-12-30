import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.RestrictionNormBounds.IntegralSeries
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.RankOneTaylorMaps.AdditiveTaylorMap

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.UltrametricPolydiscs MvPowerSeries

noncomputable section

variable {K : Type} [NontriviallyNormedField K] {g : ℕ}

theorem constantCoeff_C_mul_X (c : K) (i : Fin g) :
    constantCoeff (C c * X i : MvPowerSeries (Fin g) K) = 0 := by simp

theorem hasSubst_C_mul_X (c : K) : HasSubst (fun i : Fin g => (C c * X i : MvPowerSeries (Fin g) K)) :=
  hasSubst_of_constantCoeff_zero (constantCoeff_C_mul_X c)

theorem subst_C_mul_series {τ : Type} [Fintype τ] {v : Fin g → MvPowerSeries τ K} (hv : HasSubst v)
    (c : K) (f : MvPowerSeries (Fin g) K) : subst v (C c * f) = C c * subst v f := by
  rw [← coe_substAlgHom hv, map_mul]
  congr 1
  rw [coe_substAlgHom, subst_C]

theorem subst_C_mul_X {τ : Type} [Fintype τ] {v : Fin g → MvPowerSeries τ K} (hv : HasSubst v)
    (c : K) (i : Fin g) : subst v (C c * X i : MvPowerSeries (Fin g) K) = C c * v i := by
  rw [subst_C_mul_series hv, subst_X hv]

theorem subst_scale {τ : Type} [Fintype τ] {v : Fin g → MvPowerSeries τ K} (hv : HasSubst v)
    (c : K) (f : MvPowerSeries (Fin g) K) :
    subst v (scale c f) = subst (fun i => C c * v i) f := by
  rw [scale, subst_comp_subst_apply (hasSubst_C_mul_X c) hv]
  congr 1
  funext i
  exact subst_C_mul_X hv c i

theorem powerSeries_scale_one (f : MvPowerSeries (Fin g) K) : scale (1 : K) f = f := by
  have e : (fun i : Fin g => (C (1 : K) * X i : MvPowerSeries (Fin g) K)) = X := by
    funext i; simp
  rw [scale, e, subst_self]
  rfl

theorem powerSeries_scale_scale (a b : K) (f : MvPowerSeries (Fin g) K) :
    scale a (scale b f) = scale (b * a) f := by
  rw [scale, subst_scale (hasSubst_C_mul_X a), scale]
  congr 1
  funext i
  rw [map_mul, mul_assoc]

theorem const_subst {τ : Type} [Fintype τ] {v : Fin g → MvPowerSeries τ K}
    (hv : ∀ i, constantCoeff (v i) = 0) (f : MvPowerSeries (Fin g) K) :
    constantCoeff (subst v f) = constantCoeff f :=
  AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RankOneTaylorMaps.constantCoeff_subst_eq_constantCoeff₃ hv f

theorem const_scale (c : K) (f : MvPowerSeries (Fin g) K) :
    constantCoeff (scale c f) = constantCoeff f :=
  const_subst (constantCoeff_C_mul_X c) f

end

end AbsoluteGrothendieck.TiltCurvesLeaf
