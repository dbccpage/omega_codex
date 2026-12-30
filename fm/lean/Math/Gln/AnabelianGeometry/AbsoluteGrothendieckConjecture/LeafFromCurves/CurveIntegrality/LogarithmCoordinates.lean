import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.CurveIntegrality.PadicMultiples
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.CurveIntegrality.Truncation

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open AbsoluteGrothendieck.UltrametricPolydiscs AbsoluteGrothendieck.SenFunctionGaussPoints.U AbsoluteGrothendieck.SenFunctionGaussPoints.U.S1 AbsoluteGrothendieck.SenFunctionGaussPoints.U.Ty AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.GaloisActionOnSeries

noncomputable section

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CharZero K]
variable (p : ℕ) [Fact p.Prime] {h g : ℕ}

def cl_l (β : Fin g → ℕ → Fin g → K) (j : Fin g) : MvPowerSeries (Fin g) K :=
  cl_L fun k => lg p fun n => β k n j

def combinationCoordinate {τ : Type} (b : Fin g → Fin h → K) (w : Fin g → MvPowerSeries τ K) (l : Fin h) :
    MvPowerSeries τ K :=
  ∑ j : Fin g, b j l • w j

theorem cl_const_l (β : Fin g → ℕ → Fin g → K) (j : Fin g) :
    MvPowerSeries.constantCoeff (cl_l p β j) = 0 :=
  cl_const_L fun _ => constantCoeff_logSeries₂ p _

theorem cl_const_subst_l {τ : Type} {z : Fin g → MvPowerSeries τ K}
    (hz : ∀ k, MvPowerSeries.constantCoeff (z k) = 0) (β : Fin g → ℕ → Fin g → K) (j : Fin g) :
    MvPowerSeries.constantCoeff (MvPowerSeries.subst z (cl_l p β j)) = 0 :=
  MvPowerSeries.constantCoeff_subst_eq_zero (MvPowerSeries.hasSubst_of_constantCoeff_zero hz) hz
    (cl_const_l p β j)

theorem constantCoeff_combinationCoordinate {τ : Type} (b : Fin g → Fin h → K) {w : Fin g → MvPowerSeries τ K}
    (hw : ∀ j, MvPowerSeries.constantCoeff (w j) = 0) (l : Fin h) :
    MvPowerSeries.constantCoeff (combinationCoordinate b w l) = 0 := by
  rw [combinationCoordinate, map_sum]
  exact Finset.sum_eq_zero fun j _ => cl_const_smul _ (hw j)

theorem cl_coeff_D_lt (β : Fin g → ℕ → Fin g → K) {z z' : Fin g → PowerSeries K}
    (hz : ∀ k, PowerSeries.constantCoeff (z k) = 0) (hz' : ∀ k, PowerSeries.constantCoeff (z' k) = 0)
    {n : ℕ} (hd : ∀ k, PowerSeries.X ^ n ∣ z k - z' k) (j : Fin g) {m : ℕ} (hm : m < n) :
    PowerSeries.coeff m (MvPowerSeries.subst z (cl_l p β j)) =
      PowerSeries.coeff m (MvPowerSeries.subst z' (cl_l p β j)) := by
  rw [cl_l, cl_subst_L hz, cl_subst_L hz', map_sum, map_sum]
  exact Finset.sum_congr rfl fun k _ => cl_coeff_subst_eq (hz k) (hz' k) (hd k) _ hm

theorem cl_coeff_D_eq (β : Fin g → ℕ → Fin g → K) {z z' : Fin g → PowerSeries K}
    (hz : ∀ k, PowerSeries.constantCoeff (z k) = 0) (hz' : ∀ k, PowerSeries.constantCoeff (z' k) = 0)
    {n : ℕ} (hd : ∀ k, PowerSeries.X ^ n ∣ z k - z' k) (j : Fin g) :
    PowerSeries.coeff n (MvPowerSeries.subst z (cl_l p β j)) -
        PowerSeries.coeff n (MvPowerSeries.subst z' (cl_l p β j)) =
      ∑ k : Fin g, β k 0 j * (PowerSeries.coeff n (z k) - PowerSeries.coeff n (z' k)) := by
  rw [cl_l, cl_subst_L hz, cl_subst_L hz', map_sum, map_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [cl_coeff_subst_sub (hz k) (hz' k) (hd k), coeff_one_logSeries]

end

end AbsoluteGrothendieck.TiltCurvesLeaf
