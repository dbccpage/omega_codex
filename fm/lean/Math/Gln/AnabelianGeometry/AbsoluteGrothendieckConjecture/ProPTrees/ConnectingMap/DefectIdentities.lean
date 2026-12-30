import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.ConnectingMap.RelationValueNaturality

namespace AbsoluteGrothendieck.ProPTreeDecomposition.ConnectingMap
open AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ MulAction
noncomputable section

section
variable {F : Type} [Group F] {V : Type} [TopologicalSpace V] [MulAction F V] {A : Type} [AddCommGroup A]

def cocycleDefect (v0 : V) (ψ : F → LocallyConstant V A) (x y : F) : A :=
  ψ x v0 + ψ y (x⁻¹ • v0) - ψ (x * y) v0

theorem b_change (v0 : V) (ψ₁ ψ₂ : F → LocallyConstant V A) (M : V → A) (κ : F → A)
    (h : ∀ g v, ψ₁ g v = ψ₂ g v + (M v - M (g⁻¹ • v)) + κ g) (x y : F) :
    cocycleDefect v0 ψ₁ x y = cocycleDefect v0 ψ₂ x y + (κ x + κ y - κ (x * y)) := by
  simp only [cocycleDefect, h, mul_inv_rev, mul_smul]
  abel

theorem b_crossed (v0 : V) (Ψ : F → LocallyConstant V A)
    (hΨ : ∀ g g' v, Ψ (g * g') v = Ψ g v + Ψ g' (g⁻¹ • v)) (x y : F) : cocycleDefect v0 Ψ x y = 0 := by
  simp only [cocycleDefect, hΨ]
  abel

def DefectConstant₂ (ψ : F → LocallyConstant V A) : Prop :=
  ∀ g g' v w, ψ g v + ψ g' (g⁻¹ • v) - ψ (g * g') v = ψ g w + ψ g' (g⁻¹ • w) - ψ (g * g') w

theorem b_cocycle (v0 : V) (ψ : F → LocallyConstant V A) (hc : DefectConstant₂ ψ) (x y z : F) :
    cocycleDefect v0 ψ x y + cocycleDefect v0 ψ (x * y) z = cocycleDefect v0 ψ y z + cocycleDefect v0 ψ x (y * z) := by
  have h1 := hc y z v0 (x⁻¹ • v0)
  simp only [cocycleDefect]
  rw [h1]
  simp only [mul_inv_rev, mul_smul, mul_assoc]
  abel

theorem crossed_of (v0 : V) (ψ : F → LocallyConstant V A) (hc : DefectConstant₂ ψ)
    (h0 : ∀ x y, cocycleDefect v0 ψ x y = 0) (g g' : F) (v : V) : ψ (g * g') v = ψ g v + ψ g' (g⁻¹ • v) := by
  have h := hc g g' v v0
  have h2 := h0 g g'
  simp only [cocycleDefect] at h2
  rw [h2] at h
  exact (sub_eq_zero.mp h).symm

theorem crossed_one (Ψ : F → LocallyConstant V A)
    (hΨ : ∀ g g' v, Ψ (g * g') v = Ψ g v + Ψ g' (g⁻¹ • v)) (v : V) : Ψ 1 v = 0 := by
  have h := hΨ 1 1 v
  simp only [mul_one, inv_one, one_smul] at h
  exact left_eq_add.mp h

theorem crossed_conj (Ψ : F → LocallyConstant V A)
    (hΨ : ∀ g g' v, Ψ (g * g') v = Ψ g v + Ψ g' (g⁻¹ • v)) (x z : F) (v : V) (hz : z • (x • v) = x • v) :
    Ψ (x⁻¹ * z * x) v = Ψ z (x • v) := by
  have hz' : z⁻¹ • (x • v) = x • v := by
    conv_lhs => rw [← hz]
    rw [inv_smul_smul]
  have h1 := hΨ (x⁻¹ * z) x v
  have h2 := hΨ x⁻¹ z v
  have h3 := hΨ x⁻¹ x v
  rw [inv_mul_cancel, crossed_one Ψ hΨ] at h3
  simp only [mul_inv_rev, inv_inv, mul_smul] at h1 h2 h3
  rw [h1, h2, hz', add_right_comm, ← h3, zero_add]
end
end
end AbsoluteGrothendieck.ProPTreeDecomposition.ConnectingMap
