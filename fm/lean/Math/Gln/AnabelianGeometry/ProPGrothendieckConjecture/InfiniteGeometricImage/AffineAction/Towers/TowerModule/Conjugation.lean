import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Towers.TowerModule.Pairing

noncomputable section
namespace ProPGrothendieck.SO.A.B
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.SO.C (IsOpenInvariant)
open ProPGrothendieck.SO.U (FrattiniTowerStep FrattiniTowerIntersection)
open MulAut (conj)
theorem finsum_coset_subgroupOf {G R : Type} [Group G] [AddCommMonoid R] {O A C : Subgroup G} (hA : A ≤ O) (g : G → R) (hg : ∀ w ∈ A, ∀ v ∈ C, g (w * v) = g w) :
    ∑ᶠ q : A ⧸ C.subgroupOf A, g (q.out : G) = ∑ᶠ v : (A.subgroupOf O) ⧸ (C.subgroupOf O).subgroupOf (A.subgroupOf O), g ((v.out : O) : G) := by
  let e := Subgroup.subgroupOfEquivOfLe hA
  let ε : ((A.subgroupOf O) ⧸ (C.subgroupOf O).subgroupOf (A.subgroupOf O)) ≃ (A ⧸ C.subgroupOf A) := Quotient.congr e.toEquiv fun a b => by
    rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply]; exact Iff.rfl
  rw [← finsum_comp_equiv ε]
  refine finsum_congr fun v => ?_
  obtain ⟨c, hc⟩ := QuotientGroup.mk_out_eq_mul (C.subgroupOf A) (e v.out)
  have : ε v = ((e v.out : A) : A ⧸ C.subgroupOf A) := by
    conv_lhs => rw [← QuotientGroup.out_eq' v]
    rfl
  rw [this, hc]
  exact hg _ (e v.out).2 _ c.2
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {X : Subgroup Y.Q → Subgroup Y.Q} {O : Subgroup Y.Q} {I : Subgroup Y.Q → Y.Q → Y.Q → ℤ_[p]}
namespace mdB
variable (B : mdB X O I)
def R : O →* Module.End ℤ_[p] B.M where
  toFun y := B.LevelPreservingAction (C.hasMultiplier_conj_one y.1) fun i => B.nV i y y.2
  map_one' := B.e_ext fun z => by rw [B.Op_f]; exact congrArg B.f (Subtype.ext (by simp [mdK]))
  map_mul' a b := B.e_ext fun z => by rw [Module.End.mul_apply, B.Op_f, B.Op_f, B.Op_f]; exact congrArg B.f (Subtype.ext (by simp [mdK, mul_assoc]))
include B
theorem hn {w h : Y.Q} (hw : w ∈ O) (hh : h ∈ FrattiniTowerIntersection X O) : w * h * w⁻¹ ∈ FrattiniTowerIntersection X O := (mdK (conj w) (fun i => B.nV i w hw) ⟨h, hh⟩).2
theorem R_f (y : O) (z : FrattiniTowerIntersection X O) : B.R y (B.f z) = B.f ⟨(y : Y.Q) * z * (y : Y.Q)⁻¹, B.hn y.2 z.2⟩ := B.Op_f (C.hasMultiplier_conj_one y.1) (fun i => B.nV i y y.2) z
theorem floorForm_conj_left (j : ℕ) {w : Y.Q} (hw : w ∈ O) (a b : Y.Q) : I (FrattiniTowerStep X O j) (w * a * w⁻¹) b = I (FrattiniTowerStep X O j) a (w⁻¹ * b * w) := by
  have := B.iv j (C.hasMultiplier_conj_one w⁻¹) (B.nV j w⁻¹ (inv_mem hw)) (w * a * w⁻¹) b
  simp only [MulAut.conj_apply, inv_inv, Units.val_one, one_mul] at this
  rw [← this]
  congr 1
  group
theorem rv (j : ℕ) {w v : Y.Q} (hw : w ∈ O) (hv : v ∈ FrattiniTowerStep X O j) (a : Y.Q) (b : FrattiniTowerIntersection X O) :
    I (FrattiniTowerStep X O j) (w * v * a * (w * v)⁻¹) b = I (FrattiniTowerStep X O j) (w * a * w⁻¹) b := by
  rw [B.an, B.an j (w * a * w⁻¹)]
  have := congrFun (C.form_comp_conj (B.ho j (towerTop_le_floor j b.2)) (((B.nV j w hw).2 v).2 hv)) (w * a * w⁻¹)
  simp only [Function.comp_apply, MulAut.conj_apply] at this
  rw [← this]
  congr 2
  group
theorem ms (an : ∀ i j, i ≤ j → FrattiniTowerStep X O j ≤ FrattiniTowerStep X O i) (v0 : ∀ i, FrattiniTowerStep X O i ≤ O) (m m' : B.M) : IsChainMeasure₂ (RelativeTowerStep X O) fun i x => B.J i (B.R x m) m' := by
  obtain ⟨a, rfl⟩ := B.f_sur m
  obtain ⟨b, rfl⟩ := B.f_sur m'
  intro i x
  simp only [B.R_f, B.J_f, Subgroup.coe_mul]
  refine ⟨fun v hv => ?_, fun j hj => ?_⟩
  · exact B.rv i x.2 hv a b
  · have co := ((B.pa _ (B.oV i)).2.2.2.1 (FrattiniTowerStep X O j) (an i j hj) (B.oV j) a (towerTop_le_floor j a.2)).2.2 ((x : Y.Q)⁻¹ * b * x) fun y hy => towerTop_le_floor j (by
      have := B.hn (inv_mem (mul_mem x.2 (v0 i hy))) b.2
      simpa [mul_assoc] using this)
    rw [B.floorForm_conj_left i x.2, co]
    unfold AbsoluteGrothendieck.SurfaceGroupFreeCover.cor
    rw [← finsum_coset_subgroupOf (v0 i) (fun w => I (FrattiniTowerStep X O j) (x * w * a * (x * w)⁻¹) b) fun w hw v hv => by
      rw [← mul_assoc]; exact B.rv j (mul_mem x.2 (v0 i hw)) hv a b]
    refine finsum_congr fun q => ?_
    rw [B.floorForm_conj_left j (mul_mem x.2 (v0 i q.out.2))]
    congr 1
    group
end mdB
end ProPGrothendieck.SO.A.B
