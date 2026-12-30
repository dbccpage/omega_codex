import Gln.GaussianModel.AbcAndZeta.Model.Gaussian.Model.ConditionalProjection

import Gln.ForMathlib.CatZeroCone.FiniteSum

open Function Filter Topology Discrete CatZeroCone EuclideanCone
open scoped NNReal RealInnerProductSpace

namespace ModP

class EntropyCone (X : Type*) [CatZeroCone X]
    [MulAction LocalPerm X] extends IsIsometricSMul LocalPerm X, SMulCommClass LocalPerm ℝ≥0 X where
  point (X) : PartitionProfile → X
  smul_point (g : LocalPerm) x : g • point x = point (g • x)
  point_add ξ η : point (.ofCoeffs (ξ + η)) = point (.ofCoeffs ξ) ∔ point (.ofCoeffs η)
  norm_point_sq : ‖point (.block 1 {(2, 0)})‖ ^ 2 = Real.log 2
  centered (X) : Set X
  isClosed_centered : IsClosed centered
  isSubcone_centered : IsSubcone centered
  smul_mem_centered (g : LocalPerm) : ∀ x ∈ centered, g • x ∈ centered
  point_mem_centered x : point x ∈ centered
  centered_subset_closure :
    centered ⊆ closure {t | ∀ᶠ I in atTop, Splits (point (.block 1 I)) (point (.block (-1) I)) t}
  inner_eq_zero {α β : Type} {Z : SampleSpace → α} {Z' : SampleSpace → β} : Independent Z Z' →
    ∀ x ∈ centered, ∀ y ∈ centered, DependsOnVar x Z → DependsOnVar y Z' → ⟪x, y⟫ = 0

open EntropyCone

variable {X : Type*} [CatZeroCone X] [MulAction LocalPerm X] [EntropyCone X] {α β γ δ : Type}
  {Z : SampleSpace → α} {Z' : SampleSpace → β} {x x' y y' u w : X}

variable (x) in
class IsCentered : Prop where
  mem : x ∈ centered X

variable [hx : IsCentered x] [IsCentered x'] [hy : IsCentered y] [IsCentered y'] [IsCentered u]

instance : IsCentered (0 : X) := ⟨isSubcone_centered.zero_mem⟩

instance (z) : IsCentered (point X z) := ⟨point_mem_centered z⟩

instance (c : ℝ≥0) : IsCentered (c • x) := ⟨isSubcone_centered.smul_mem c x hx.mem⟩

instance (g : LocalPerm) : IsCentered (g • x) := ⟨smul_mem_centered g x hx.mem⟩

instance : IsCentered (x ∔ y) := ⟨isSubcone_centered.coneAdd_mem x hx.mem y hy.mem⟩

instance : IsCentered (condProj Z x) :=
  ⟨condProj_mem isSubcone_centered.isConvex isClosed_centered
    (fun g _ => smul_mem_centered g) hx.mem⟩

end ModP

namespace Discrete.Independent

open ModP

variable {X : Type*} [CatZeroCone X] [MulAction LocalPerm X] [EntropyCone X] {α β γ : Type}
  {Z : SampleSpace → α} {Z' : SampleSpace → β} {x x' y y' u w : X}
  [IsCentered x] [IsCentered x'] [IsCentered y] [IsCentered y'] [IsCentered u]
  (h : Independent Z Z') (hx : DependsOnVar x Z) (hy : DependsOnVar y Z')
include h hx hy

theorem inner_eq_zero : ⟪x, y⟫ = 0 :=
  EntropyCone.inner_eq_zero h x IsCentered.mem y IsCentered.mem hx hy

omit hy in
theorem condProj_eq_zero : condProj Z' x = 0 := by
  simpa [inner_condProj_self] using h.inner_eq_zero hx (dependsOnVar_condProj Z' x)

omit hy in
theorem inner_nonpos (hw : DependsOnVar w Z') : ⟪x, w⟫ ≤ 0 := by
  simpa [h.condProj_eq_zero hx] using hw.inner_le_inner_condProj x

theorem inner_coneAdd_le (hw : DependsOnVar w Z') : ⟪x ∔ y, w⟫ ≤ ⟪y, w⟫ := by
  have zero := h.condProj_eq_zero hx
  grw [hw.inner_le_inner_condProj, hy.condProj_coneAdd (by simp [zero, h.symm.inner_eq_zero hy hx]),
    zero, zero_coneAdd]

theorem inner_coneAdd_left (hu : DependsOnVar u Z') : ⟪x ∔ y, u⟫ = ⟪y, u⟫ :=
  (h.inner_coneAdd_le hx hy hu).antisymm <| by
    simpa [inner_comm u, h.inner_eq_zero hx hu] using inner_add_inner_le u x y

theorem coneAdd_assoc (hy' : DependsOnVar y' Z') : x ∔ y ∔ y' = x ∔ (y ∔ y') :=
  coneAdd_assoc_of_additive <| by
    simpa [inner_comm y', h.inner_eq_zero hx hy'] using h.inner_coneAdd_le hx hy hy'

theorem coneAdd_right_comm (hx' : DependsOnVar x' Z) : x ∔ y ∔ x' = x ∔ x' ∔ y := by
  rw [coneAdd_comm x, h.symm.coneAdd_assoc hy hx hx', coneAdd_comm]

theorem condProj_coneAdd {Y : SampleSpace → γ} (hY : Y.FactorsThrough Z') :
    condProj Y (x ∔ y) = condProj Y y :=
  have on_Y := dependsOnVar_condProj Y y
  condProj_eq_of_isGradientOn
    { mem := on_Y
      le_inner _ hw := (h.inner_coneAdd_le hx hy (.mono hw hY)).trans
        (DependsOnVar.inner_le_inner_condProj hw y)
      norm_sq_le := by rw [h.inner_coneAdd_left hx hy (on_Y.mono hY), inner_condProj_self] }

variable (hx' : DependsOnVar x' Z) (hy' : DependsOnVar y' Z')
include hx' hy'

theorem inner_coneAdd_coneAdd_right : ⟪y', x ∔ y ∔ x'⟫ = ⟪y', x ∔ y⟫ + ⟪y', x'⟫ := by
  rw [h.coneAdd_right_comm hx hy hx']
  simp [inner_comm y', h.inner_coneAdd_left, h.inner_eq_zero, hx.coneAdd, *]

theorem coneAdd_coneAdd_coneAdd_comm : (x ∔ y) ∔ (x' ∔ y') = (x ∔ x') ∔ (y ∔ y') := by
  rw [← coneAdd_assoc_of_additive (h.inner_coneAdd_coneAdd_right hx hy hx' hy').le,
    h.coneAdd_right_comm hx hy hx', h.coneAdd_assoc (hx.coneAdd hx') hy hy']

theorem inner_coneAdd_coneAdd : ⟪x ∔ y, x' ∔ y'⟫ = ⟪x, x'⟫ + ⟪y, y'⟫ := by
  rw [inner_coneAdd_rotate (h.inner_coneAdd_coneAdd_right hx hy hx' hy'),
    h.inner_coneAdd_left hx hy hy', coneAdd_comm, h.symm.inner_coneAdd_left hy hx hx']

omit hx' hy'

variable {δ : Type} {Y : SampleSpace → γ} {Y' : SampleSpace → δ}

theorem condProj_pair_coneAdd_of_dependsOnVar (hY' : Y'.FactorsThrough Z') :
    condProj (pair Z Y') (x ∔ y) = x ∔ condProj Y' y := by
  have forget : condProj (pair Z Y') y = condProj Y' y := condProj_pair_eq_of_independent h hY' hy
  have unseen : ⟪x, condProj (pair Z Y') y⟫ = ⟪x, y⟫ := by
    rw [forget, h.inner_eq_zero hx hy, h.inner_eq_zero hx ((dependsOnVar_condProj Y' y).mono hY')]
  rw [coneAdd_comm, (hx.pair_left Y').condProj_coneAdd unseen.le, forget, coneAdd_comm]

theorem condProj_pair_coneAdd (hY : Y.FactorsThrough Z) (hY' : Y'.FactorsThrough Z') :
    condProj (pair Y Y') (x ∔ y) = condProj Y x ∔ condProj Y' y := by
  have on_Y := dependsOnVar_condProj Y x
  have on_Y' := dependsOnVar_condProj Y' y
  refine condProj_eq_of_isGradientOn
    ⟨(on_Y.pair_left Y').coneAdd (on_Y'.pair_right Y), fun w hw => ?_, ?_⟩
  · calc ⟪x ∔ y, w⟫ ≤ ⟪condProj Y' y ∔ x, w⟫ := by
          rw [coneAdd_comm _ x, ← h.condProj_pair_coneAdd_of_dependsOnVar hx hy hY']
          exact (hw.mono fun _ _ eq => Prod.ext (hY (Prod.mk.inj eq).1)
            (Prod.mk.inj eq).2).inner_le_inner_condProj _
      _ ≤ ⟪condProj Y x ∔ condProj Y' y, w⟫ := by
          rw [coneAdd_comm (condProj Y x),
            ← (h.symm.mono hY' .rfl).condProj_pair_coneAdd_of_dependsOnVar on_Y' hx hY]
          exact (hw.mono fun _ _ => congrArg Prod.swap).inner_le_inner_condProj _
  · rw [h.inner_coneAdd_coneAdd hx hy (on_Y.mono hY) (on_Y'.mono hY'), norm_coneAdd_sq,
      (h.mono hY hY').inner_eq_zero on_Y on_Y', inner_condProj_self, inner_condProj_self]
    simp

end Discrete.Independent
