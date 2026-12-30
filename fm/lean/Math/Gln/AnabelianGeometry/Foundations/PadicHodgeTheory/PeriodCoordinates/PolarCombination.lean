import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodCoordinates.Statement
import Gln.AnabelianGeometry.Foundations.RigidGeometry.SeriesSplitting.Uniqueness
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LaurentSeries.CoefficientSubring
import Gln.AnabelianGeometry.Foundations.EllipticCurves.LegendreLift.Expansions
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
section Psi
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R}
  (S : Sv P r) (ζ : S.K ≃+* S.K) {m : ℕ} (p : Fin m → PolarIndex r) (c : Fin m → k.1)

def PolarCombination (x : S.K) : ℂ_[l] := ∑ i, (c i : ℂ_[l]) * po (S.C.co (S.C.h (ζ x - x))) (p i)

theorem polarCombination_add (x y : S.K) : PolarCombination S ζ p c (x + y) = PolarCombination S ζ p c x + PolarCombination S ζ p c y := by
  unfold PolarCombination
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : ζ (x + y) - (x + y) = (ζ x - x) + (ζ y - y) := by rw [map_add]; abel
  rw [e, map_add, map_add, ← mul_add]
  rfl

theorem polarCombination_zero : PolarCombination S ζ p c 0 = 0 := by
  unfold PolarCombination
  simp [po]

def PolarCombinationHom : S.K →+ ℂ_[l] := AddMonoidHom.mk' (PolarCombination S ζ p c) (polarCombination_add S ζ p c)

theorem polarCombinationHom_apply (x : S.K) : PolarCombinationHom S ζ p c x = PolarCombination S ζ p c x := rfl

theorem norm_sub_le_max_of_ultrametric {E : Type} [SeminormedAddCommGroup E] [IsUltrametricDist E] (x y : E) :
    ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg, ← norm_neg y]; exact IsUltrametricDist.norm_add_le_max _ _

theorem norm_projection_le (y : S.K) : ‖S.C.h y‖ ≤ ‖y‖ := by
  have := S.C.toCe.um.1
  have hs := (S.C.toCe.sp y)
  have e : S.C.h y = y - S.C.a y - S.C.b y := by linear_combination hs.1
  rw [e]
  refine (norm_sub_le_max_of_ultrametric _ _).trans (max_le ((norm_sub_le_max_of_ultrametric _ _).trans
    (max_le le_rfl hs.2.1)) hs.2.2.1)

theorem norm_polarCombination_le (hζ : ∀ x, ‖ζ x‖ ≤ ‖x‖) (x : S.K) :
    ‖PolarCombination S ζ p c x‖ ≤ (∑ i, ‖(c i : ℂ_[l])‖) * ‖x‖ := by
  have := S.C.toCe.um.1
  unfold PolarCombination
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  have h1 : ‖po (S.C.co (S.C.h (ζ x - x))) (p i)‖ ≤ ‖S.C.h (ζ x - x)‖ :=
    ((S.C.nr _ _ (norm_nonneg _)).1 le_rfl) _ _
  refine h1.trans ((norm_projection_le S _).trans ?_)
  exact (norm_sub_le_max_of_ultrametric _ _).trans (max_le (hζ x) le_rfl)

theorem psi_const_mul (hζc : ∀ s, ζ (S.C.c s) = S.C.c s) (d : ℂ_[l]) (x : S.K) :
    PolarCombination S ζ p c (S.C.c d * x) = d * PolarCombination S ζ p c x := by
  unfold PolarCombination
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : ζ (S.C.c d * x) - S.C.c d * x = S.C.c d * (ζ x - x) := by rw [map_mul, hζc]; ring
  rw [e, splitting_h_const_mul S.C d]
  unfold po
  rw [coeff_const_mul_expansion]
  ring

theorem polarCombination_eq_projection (hζA : ∀ x ∈ S.C.A, ζ x ∈ S.C.A) (hζB : ∀ x ∈ S.C.B, ζ x ∈ S.C.B) (x : S.K) :
    PolarCombination S ζ p c x = PolarCombination S ζ p c (S.C.h x) := by
  have hA0 : ∀ y ∈ S.C.A, S.C.h y = 0 := fun y hy => by
    have hs := S.C.toCe.sp y
    have ha : S.C.a y = y := hs.2.2.2.1.1 hy
    have hb : S.C.b y = 0 := by rw [← ha]; exact (S.C.toCe.sp y).2.2.2.2.2.2.2.1
    have := hs.1
    rw [ha, hb] at this
    simpa using this
  have hB0 : ∀ y ∈ S.C.B, S.C.h y = 0 := fun y hy => ((S.C.toCe.sp y).2.2.2.2.1.1 hy).1
  have hs := S.C.toCe.sp x
  have haA : S.C.a x ∈ S.C.A := ((S.C.toCe.sp (S.C.a x)).2.2.2.1).2 hs.2.2.2.2.2.1
  have hbB : S.C.b x ∈ S.C.B := (splitting_b_mem_B_and_co_zero S.C x).1
  have hz : ∀ y, y ∈ S.C.A ∨ y ∈ S.C.B → PolarCombination S ζ p c y = 0 := fun y hy => by
    unfold PolarCombination
    refine Finset.sum_eq_zero fun i _ => ?_
    rcases hy with hy | hy
    · rw [map_sub, hA0 _ (hζA y hy), hA0 y hy, sub_zero]; simp [po]
    · rw [map_sub, hB0 _ (hζB y hy), hB0 y hy, sub_zero]; simp [po]
  conv_lhs => rw [← hs.1]
  rw [polarCombination_add, polarCombination_add, hz _ (Or.inl haA), hz _ (Or.inr hbB), zero_add, zero_add]
end Psi
end PadicSections.G.LocalCurveModels
