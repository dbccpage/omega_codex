import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ProductSections.ExternalProduct

noncomputable section

open Classical

namespace PadicSections.G.ZarhinThetaJacobians

open PadicSections.B PadicSections.G.ThetaVarieties

theorem mul_div_eq_prod_ratios {Ω : Type} [Field Ω] {a b u v w z : Ω} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    a * b / z = a / u * (b / v) * (u * v / w) * (w / z) := by
  by_cases hz : z = 0
  · simp [hz]
  · field_simp

theorem pointField_neg_le {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] {h : ℕ} (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h)
    (Y : T.M) : T.fl (-Y) ≤ T.fl Y := by
  have e := hT.o5d 0 Y
  rw [zero_sub, hT.o5c 0 T.Λ.zero_mem, bot_sup_eq] at e
  exact e

theorem prod_Rg_comp_add {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] {h : ℕ} (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h)
    (L : IntermediateField K Ω) {d g : T.M → Ω} (hR : T.IsRationalPeriodicFunction L d g) :
    (T.prod T).IsRationalPeriodicFunction L (fun X : T.M × T.M => d (X.1 + X.2)) (fun X : T.M × T.M => g (X.1 + X.2)) := by
  have H := rg_comp_of_commute_reduction T L hR (SumHom₂ T.M) (fun X => by
      rw [sumHom₂_apply]
      have e := hT.o5d X.1 (-X.2)
      rw [sub_neg_eq_add] at e
      exact e.trans (sup_le_sup_left (pointField_neg_le T hT X.2) _))
    (fun y h1 h2 => by rw [sumHom₂_apply]; exact T.Λ.add_mem h1 h2)
    (fun σ X => by simp only [sumHom₂_apply, smul_add])
    (fun s X => by simp only [sumHom₂_apply, map_add])
  refine ThetaVarietyData.isRationalPeriodicFunction_congr (T.prod T) H (fun X hX => ?_) (fun X => ?_)
  · show d (SumHom₂ T.M X) ≠ 0
    rw [show SumHom₂ T.M X = X.1 + X.2 from sumHom₂_apply T.M X]; exact hX
  · show g (SumHom₂ T.M X) = g (X.1 + X.2)
    rw [show SumHom₂ T.M X = X.1 + X.2 from sumHom₂_apply T.M X]

theorem rg_comp_sub {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] {h : ℕ} (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h)
    (L : IntermediateField K Ω) {d g : T.M → Ω} (hR : T.IsRationalPeriodicFunction L d g) :
    (T.prod T).IsRationalPeriodicFunction L (fun X : T.M × T.M => d (X.1 - X.2)) (fun X : T.M × T.M => g (X.1 - X.2)) := by
  have H := rg_comp_of_commute_reduction T L hR (DifferenceHom T.M) (fun X => by
      rw [differenceHom_apply₂]; exact hT.o5d X.1 X.2)
    (fun y h1 h2 => by rw [differenceHom_apply₂]; exact T.Λ.sub_mem h1 h2)
    (fun σ X => by simp only [differenceHom_apply₂, smul_sub])
    (fun s X => by simp only [differenceHom_apply₂, map_sub])
  refine ThetaVarietyData.isRationalPeriodicFunction_congr (T.prod T) H (fun X hX => ?_) (fun X => ?_)
  · show d (DifferenceHom T.M X) ≠ 0
    rw [show DifferenceHom T.M X = X.1 - X.2 from differenceHom_apply₂ T.M X]; exact hX
  · show g (DifferenceHom T.M X) = g (X.1 - X.2)
    rw [show DifferenceHom T.M X = X.1 - X.2 from differenceHom_apply₂ T.M X]

end PadicSections.G.ZarhinThetaJacobians
