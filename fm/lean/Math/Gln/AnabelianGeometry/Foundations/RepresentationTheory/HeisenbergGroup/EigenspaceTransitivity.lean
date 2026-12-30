import Mathlib
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.HeisenbergGroup.EigenspaceDecomposition

noncomputable section

namespace PadicSections.G.HeisenbergEigenTransitivity
open PadicSections.G.ThetaVarieties PadicSections.G.HeisenbergRepresentation PadicSections.G.HeisenbergCommutatorScalar PadicSections.G.HeisenbergCharacterExtension PadicSections.G.HeisenbergEigenspaces

variable {k G V : Type} [Field k] [AddCommGroup G] [AddCommGroup V] [Module k V]
  {e : G → G → kˣ} {T : G → V ≃ₗ[k] V}

theorem ex_mem {W : AddSubgroup G} {α : G → k} (h : JointEigenspace₅ T W α ≠ ⊥) :
    ∃ v ∈ JointEigenspace₅ T W α, v ≠ 0 := Submodule.exists_mem_ne_zero_of_ne_bot h

theorem eig_ne {W : AddSubgroup G} {α : G → k} (h : JointEigenspace₅ T W α ≠ ⊥) {a : G} (ha : a ∈ W) :
    α a ≠ 0 := by
  obtain ⟨v, hv, hv0⟩ := ex_mem h
  intro h0
  have := (mem_simultaneousEigenspace W α v).mp hv a ha
  rw [h0, zero_smul] at this
  exact hv0 ((T a).map_eq_zero_iff.mp this)

theorem cocyc {W : AddSubgroup G} {α : G → k} (h : JointEigenspace₅ T W α ≠ ⊥) {a a' : G} (ha : a ∈ W)
    (ha' : a' ∈ W) (c : kˣ) (hc : ∀ v, T (a + a') v = (c : k) • T a (T a' v)) :
    α (a + a') = c * (α a * α a') := by
  obtain ⟨v, hv, hv0⟩ := ex_mem h
  have hm := (mem_simultaneousEigenspace W α v).mp hv
  have h1 := hc v
  rw [hm _ (W.add_mem ha ha'), hm a' ha', map_smul, hm a ha, smul_smul, smul_smul] at h1
  rw [scal_eq hv0 h1]; ring

open Classical in
def rat (W : AddSubgroup G) (α α' : G → k) : G → kˣ := fun a =>
  if h : α a ≠ 0 ∧ α' a ≠ 0 then Units.mk0 (α' a / α a) (div_ne_zero h.2 h.1) else 1

theorem rat_val {W : AddSubgroup G} {α α' : G → k} (h : JointEigenspace₅ T W α ≠ ⊥) (h' : JointEigenspace₅ T W α' ≠ ⊥)
    {a : G} (ha : a ∈ W) : (rat W α α' a : k) = α' a / α a := by
  simp [rat, eig_ne h ha, eig_ne h' ha]

theorem rat_mul (hy : Hy e T) {W : AddSubgroup G} {α α' : G → k} (h : JointEigenspace₅ T W α ≠ ⊥)
    (h' : JointEigenspace₅ T W α' ≠ ⊥) : ∀ a ∈ W, ∀ a' ∈ W, rat W α α' (a + a') = rat W α α' a * rat W α α' a' := by
  intro a ha a' ha'
  ext
  obtain ⟨c, hc⟩ := hy.ml a a'
  rw [Units.val_mul, rat_val h h' (W.add_mem ha ha'), rat_val h h' ha, rat_val h h' ha',
    cocyc h ha ha' c hc, cocyc h' ha ha' c hc]
  have := eig_ne h ha; have := eig_ne h ha'; have := c.ne_zero
  field_simp

theorem trans [Finite G] [FiniteDimensional k V] [IsAlgClosed k] (hy : Hy e T)
    (W : AddSubgroup G) (α : G → k) (h : JointEigenspace₅ T W α ≠ ⊥) (α' : G → k) (h' : JointEigenspace₅ T W α' ≠ ⊥) :
    ∃ b, (JointEigenspace₅ T W α).map (T b : V →ₗ[k] V) = JointEigenspace₅ T W α' := by
  have := nontriv hy
  obtain ⟨b, hb⟩ := ext_W hy W (rat W α α') (rat_mul hy h h')
  refine ⟨b, ?_⟩
  rw [map_simultaneousEigenspace hy]
  apply Eg_congr_of_eqOn
  intro a ha
  rw [hb a ha, rat_val h h' ha]
  have := eig_ne h ha
  field_simp

end PadicSections.G.HeisenbergEigenTransitivity
