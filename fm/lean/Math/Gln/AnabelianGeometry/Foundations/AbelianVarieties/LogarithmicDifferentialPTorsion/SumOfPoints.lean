import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.LogarithmicDifferentialPTorsion.NonspecialDivisor
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaValues.ThetaAsValueDegree
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaValues.FactorProducts
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaValues.ClosedFieldGenericPoint
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaValues.CommonClosedField

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace PointSumDivisorSplitting

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem mem_G (C : Cv K Ω) (G : AddSubgroup C.Dv) (F : IntermediateField K Ω)
    (hG : ∀ V, C.IsRationalPointOver F V → C.pnt V ∈ G) (D : C.Dv) (hD : ∀ V ∈ D.support, C.IsRationalPointOver F V) : D ∈ G := by
  rw [← Finsupp.sum_single D, Finsupp.sum]
  refine sum_mem fun V hV => ?_
  rw [show Finsupp.single V (D V) = (D V) • C.pnt V by simp [Cv.pnt, Finsupp.smul_single]]
  exact G.zsmul_mem (hG V (hD V hV)) _

theorem mul_mem_riemannRochSpace_sub (C : Cv K Ω) {Z Dg : C.Dv} {g h : C.F} (hh : h ∈ B.LSp Z) (hg : B.IsDivOf Ω C.F g Dg) :
    g * h ∈ B.LSp (Z - Dg) := by
  rw [mem_riemannRochSpace_iff₄] at hh ⊢
  intro V t ht
  have hvt := B.Voc_unif_ne_zero V ht
  rw [map_mul, hg V t ht]
  have e : -((Z - Dg) V) = Dg V + -(Z V) := by simp [Finsupp.sub_apply]; ring
  rw [e, zpow_add₀ hvt]
  gcongr
  exact hh V t ht

theorem fixedOver_add (T : ThetaVarietyData K Ω) (L : IntermediateField K Ω) {x y : T.M} (hx : T.IsFixedOverSubfield L x) (hy : T.IsFixedOverSubfield L y) :
    T.IsFixedOverSubfield L (x + y) := fun σ hσ => by rw [smul_add, hx σ hσ, hy σ hσ]

theorem fixedOver_neg (T : ThetaVarietyData K Ω) (L : IntermediateField K Ω) {x : T.M} (hx : T.IsFixedOverSubfield L x) : T.IsFixedOverSubfield L (-x) :=
  fun σ hσ => by rw [smul_neg, hx σ hσ]

theorem fixedOver_nsmul (T : ThetaVarietyData K Ω) (L : IntermediateField K Ω) {x : T.M} (hx : T.IsFixedOverSubfield L x) (m : ℕ) :
    T.IsFixedOverSubfield L (m • x) := fun σ hσ => by rw [smul_comm, hx σ hσ]

theorem fixedOver_sum (T : ThetaVarietyData K Ω) (L : IntermediateField K Ω) {m : ℕ} (x : Fin m → T.M) (hx : ∀ q, T.IsFixedOverSubfield L (x q)) :
    T.IsFixedOverSubfield L (∑ q, x q) := fun σ hσ => by
  rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun q _ => hx q σ hσ

theorem sumOfPoints_eq_point_add_sum_erase (C : Cv K Ω) (P : Fin C.g → C.CurvePlace₂) (j : Fin C.g) :
    C.PlaceSumDivisor₂ P = C.pnt (P j) + ∑ i' ∈ Finset.univ.erase j, C.pnt (P i') := by
  unfold Cv.PlaceSumDivisor₂
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  rfl

end PointSumDivisorSplitting

end PadicSections.G.Mv
