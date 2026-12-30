import Gln.AnabelianGeometry.Foundations.MagnusExpansion.SurfaceMagnusMap

namespace PadicSections
namespace MagnusFiltration

open SurfaceWeightFiltration SurfaceWordRingMaps SurfaceMagnusMaps

namespace SurfaceStepProperties

variable (p : ℕ) [Fact p.Prime] {g w : ℕ} (hw : 1 ≤ w) {F : Type} [Group F]
  [TopologicalSpace F] (x : SL g → F) (hF : IsPresented p F x {surfaceWord g})
include hw hF

theorem props (m : ℕ) : (SurfaceMagnusStep p g w x m).Normal ∧ IsOpen (SurfaceMagnusStep p g w x m : Set F) ∧
    IsClosed (SurfaceMagnusStep p g w x m : Set F) := by
  have := hF.prop.grp
  obtain ⟨φ, hφ⟩ := exists_good p hw x hF m
  rw [step_eq p x hF m φ hφ]
  exact ⟨inferInstance, hφ.1, Subgroup.isClosed_of_isOpen _ hφ.1⟩

theorem anti_step : Antitone (SurfaceMagnusStep p g w x) := by
  intro m n hmn f hf
  have := hF.prop.grp
  obtain ⟨φ, hφ⟩ := exists_good p hw x hF n
  rw [step_eq p x hF n φ hφ, MonoidHom.mem_ker] at hf
  rw [step_eq p x hF m _ (down_good p hw hmn x φ hφ), MonoidHom.mem_ker]
  unfold down; rw [MonoidHom.comp_apply, hf, map_one]

theorem top_step (m : ℕ) (hm : m ≤ w) : SurfaceMagnusStep p g w x m = ⊤ := by
  have hX : ∀ i : SL g, SurfaceWordRing.mk p g w m (FreeAlgebra.ι ℤ i) = 0 := fun i =>
    eq_zero hm (X_mem p g w m i)
  have h1 : Good p g w x m (1 : F →* (SurfaceWordRing p g w m)ˣ) :=
    ⟨by rw [MonoidHom.ker_one, Subgroup.coe_top]; exact isOpen_univ,
      fun i => by rw [MonoidHom.one_apply, Units.val_one, hX, add_zero]⟩
  rw [step_eq p x hF m _ h1, MonoidHom.ker_one]

theorem comm_step (a b : ℕ) :
    ⁅SurfaceMagnusStep p g w x a, SurfaceMagnusStep p g w x b⁆ ≤ SurfaceMagnusStep p g w x (a + b) := by
  rw [Subgroup.commutator_le]
  intro f hf h hh
  obtain ⟨φ, hφ⟩ := exists_good p hw x hF (a + b)
  have dP := mem_J p hw x hF (Nat.le_add_right a b) φ hφ f hf
  have dQ := mem_J p hw x hF (Nat.le_add_left b a) φ hφ h hh
  have z1 := eq_zero (le_refl _) (mul_mem dP dQ)
  have z2 := eq_zero (by omega : a + b ≤ b + a) (mul_mem dQ dP)
  rw [step_eq p x hF (a + b) φ hφ, MonoidHom.mem_ker, map_commutatorElement,
    commutatorElement_eq_one_iff_mul_comm]
  apply Units.ext
  rw [Units.val_mul, Units.val_mul]
  have e1 : ((φ f : (SurfaceWordRing p g w (a + b))ˣ) : SurfaceWordRing p g w (a + b)) * (φ h : (SurfaceWordRing p g w (a + b))ˣ) =
      (((φ f : (SurfaceWordRing p g w (a + b))ˣ) : SurfaceWordRing p g w (a + b)) - 1) *
        (((φ h : (SurfaceWordRing p g w (a + b))ˣ) : SurfaceWordRing p g w (a + b)) - 1) +
        (φ f : (SurfaceWordRing p g w (a + b))ˣ) + (φ h : (SurfaceWordRing p g w (a + b))ˣ) - 1 := by
    noncomm_ring
  have e2 : ((φ h : (SurfaceWordRing p g w (a + b))ˣ) : SurfaceWordRing p g w (a + b)) * (φ f : (SurfaceWordRing p g w (a + b))ˣ) =
      (((φ h : (SurfaceWordRing p g w (a + b))ˣ) : SurfaceWordRing p g w (a + b)) - 1) *
        (((φ f : (SurfaceWordRing p g w (a + b))ˣ) : SurfaceWordRing p g w (a + b)) - 1) +
        (φ f : (SurfaceWordRing p g w (a + b))ˣ) + (φ h : (SurfaceWordRing p g w (a + b))ˣ) - 1 := by
    noncomm_ring
  rw [e1, e2, z1, z2]

end SurfaceStepProperties

end MagnusFiltration
end PadicSections
