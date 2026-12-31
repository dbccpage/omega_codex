import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Towers.Orthogonality.UnipotentLogarithm

noncomputable section
namespace ProPGrothendieck.SO.A.B
open Module Filter Topology ProPGrothendieck.SO.C ProPGrothendieck.VirtuallySolubleAction
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.HyperbolicCurves (lg)
open Subgroup (zpowers)
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {U : Subgroup Y.Q} {I : Subgroup Y.Q → Y.Q → Y.Q → ℤ_[p]}
theorem mem_of_Rd {D : Subgroup (MulAut Y.Q)} {y : Y.Q} (h : IsRootDifference D U y) : y ∈ U := by
  obtain ⟨t, -, r, c, i, j, -, -, -, rfl⟩ := h
  exact mul_mem (c i).2 (inv_mem (c j).2)
theorem form_apply_one {A : Type} [AddGroup A] [TopologicalSpace A] {l : Y.Q → A} (h : IsZeroExtendedHom U l) : l 1 = 0 := by simpa using h.2.2 1 (one_mem _) 1 (one_mem _)
theorem form_apply_inv₂ {A : Type} [AddGroup A] [TopologicalSpace A] {l : Y.Q → A} (h : IsZeroExtendedHom U l) {y : Y.Q} (m : y ∈ U) : l y⁻¹ = -l y := by
  have := h.2.2 _ m _ (inv_mem m)
  rw [mul_inv_cancel, form_apply_one h] at this
  exact (neg_eq_of_add_eq_zero_right this.symm).symm
theorem closed_form_eq_zero_on_Xb {t s : MulAut Y.Q} {l : Y.Q → ℂ_[p]} (h : IsZeroExtendedHom U l) (a : lg t l = 0) (b : ∀ z, IsRootDifference (zpowers t) U z → l z = 0) (c : ∀ m, ∃ l', IsZeroExtendedHom U l' ∧ l = (lg s)^[m] l') : ∀ y ∈ ImageRootWeightZeroSubgroup t s U, l y = 0 := by
  have k : ∀ y ∈ ImageRootWeightZeroSubgroup t s U, y ∈ U ∧ l y = 0 := fun y hy => by
    induction hy using Subgroup.closure_induction with
    | mem x hx => exact ⟨hx.1, hx.2 l a b c⟩
    | one => exact ⟨one_mem _, form_apply_one h⟩
    | mul x y _ _ hx hy => exact ⟨mul_mem hx.1 hy.1, by rw [h.2.2 _ hx.1 _ hy.1, hx.2, hy.2, add_zero]⟩
    | inv x _ hx => exact ⟨inv_mem hx.1, by rw [form_apply_inv₂ h hx.1, hx.2, neg_zero]⟩
  exact fun y hy => (k y hy).2
variable (pa : IsDualityPairingFamily I) (o : IsOpen (U : Set Y.Q))
def laV (y : U) : laF U := ⟨zC p ∘ I U y, mem_laF_iff_Ho.2 (isForm_padicComplex_comp (((pa U o).1 _).2 ⟨y, y.2, rfl⟩))⟩
theorem laV_mul (y z : U) : laV pa o (y * z) = laV pa o y + laV pa o z := Subtype.ext (funext fun w => by
  change zC p (I U (y * z : Y.Q) w) = zC p (I U y w) + zC p (I U z w)
  rw [← map_add]
  congr 1
  by_cases hw : w ∈ U
  · have h := ((pa U o).1 _).2 ⟨w, hw, rfl⟩
    rw [(pa U o).2.1, (pa U o).2.1 y, (pa U o).2.1 z, h.2.2 _ y.2 _ z.2]
    ring
  · rw [(((pa U o).1 _).2 ⟨_, mul_mem y.2 z.2, rfl⟩).2.1 w hw, (((pa U o).1 _).2 ⟨_, y.2, rfl⟩).2.1 w hw, (((pa U o).1 _).2 ⟨_, z.2, rfl⟩).2.1 w hw, add_zero])
theorem formOfElement_one : laV pa o 1 = 0 := by simpa using laV_mul pa o 1 1
theorem laV_inv (y : U) : laV pa o y⁻¹ = -laV pa o y := by
  have := laV_mul pa o y y⁻¹
  rw [mul_inv_cancel, formOfElement_one] at this
  exact (neg_eq_of_add_eq_zero_right this.symm).symm
theorem formPullback_laV {u : MulAut Y.Q} (h : HasMultiplier₂ u 1) (e : IsOpenInvariant u U) (y : U) (m : u⁻¹ (y : Y.Q) ∈ U) : formPullback₂ h.1 e (laV pa o y) = laV pa o ⟨_, m⟩ := Subtype.ext (by
  change (zC p ∘ I U y) ∘ u = _
  rw [pairing_comp_eq_smul pa o h e, Units.val_one, map_one, one_smul]
  rfl)
theorem formPullback_inv_laV {u : MulAut Y.Q} (h : HasMultiplier₂ u 1) (c' : Continuous ⇑u⁻¹) (e : IsOpenInvariant u U) (y : U) (m : u (y : Y.Q) ∈ U) : formPullback₂ c' e.inv (laV pa o y) = laV pa o ⟨_, m⟩ := by
  have a := formPullback_laV pa o h e ⟨_, m⟩ (by rw [MulAut.inv_apply_self]; exact y.2)
  have b : laV pa o y = formPullback₂ h.1 e (laV pa o ⟨_, m⟩) := by
    rw [a]
    congr 1
    exact Subtype.ext (MulAut.inv_apply_self _ _ _).symm
  rw [b]
  exact Subtype.ext (funext fun w => by
    change (laV pa o ⟨_, m⟩).1 (u (u⁻¹ w)) = _
    rw [MulAut.apply_inv_self])
end ProPGrothendieck.SO.A.B
