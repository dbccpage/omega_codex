import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResidueTheorem.ResidueNondegenerate

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem residue_at_place_zero {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel)
    (Δ : CoordinateDerivation₂ C) (V : C.CurvePlace₂) : Δ.rs V 0 = 0 := by
  have := residue_smul_add hp hU hC Δ V 1 0 0
  rw [one_smul, add_zero, one_mul] at this
  exact left_eq_add.1 this

def ResidueDualMap {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel)
    (Δ : CoordinateDerivation₂ C) (V : C.CurvePlace₂) (U : Submodule Ω C.F) : C.F →ₗ[Ω] Module.Dual Ω U :=
  LinearMap.mk₂ Ω (fun x (h : U) => Δ.rs V (x * h))
    (fun x y h => by
      have := residue_smul_add hp hU hC Δ V 1 (x * h) (y * h)
      rw [one_smul, one_mul] at this; rw [add_mul, this])
    (fun a x h => by
      have := residue_smul_add hp hU hC Δ V a (x * h) 0
      rw [add_zero, residue_at_place_zero hp hU hC Δ V, add_zero] at this
      rw [smul_mul_assoc, this, smul_eq_mul])
    (fun x h h' => by
      have := residue_smul_add hp hU hC Δ V 1 (x * h) (x * h')
      rw [one_smul, one_mul] at this; rw [Submodule.coe_add, mul_add, this])
    (fun a x h => by
      have := residue_smul_add hp hU hC Δ V a (x * h) 0
      rw [add_zero, residue_at_place_zero hp hU hC Δ V, add_zero] at this
      rw [Submodule.coe_smul, mul_smul_comm, this, smul_eq_mul])

theorem functionalIsLocalResidue_holds : FunctionalIsLocalResidue := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ D φ V
  have : FiniteDimensional Ω (Δ.FormsWithBoundedPoles (-D)) := (hC.2.1.1 (Δ.K₀ + -D)).1
  let Ψ := ResidueDualMap hp hU hC Δ V (Δ.FormsWithBoundedPoles (-D))
  have hs : Submodule.span Ω (Set.range Ψ) = ⊤ := by
    apply Submodule.span_eq_top_of_ne_zero
    intro z hz
    have hz' : (z : C.F) ≠ 0 := fun h => hz (Subtype.ext h)
    obtain ⟨x, hx⟩ := key_exists_residue_mul_ne_zero hp hU hC Δ V z hz'
    exact ⟨Ψ x, ⟨x, rfl⟩, hx⟩
  have hr : LinearMap.range Ψ = ⊤ := by
    rw [eq_top_iff, ← hs]
    exact Submodule.span_le.2 (by rintro _ ⟨x, rfl⟩; exact ⟨x, rfl⟩)
  obtain ⟨x, hx⟩ := LinearMap.range_eq_top.1 hr φ
  exact ⟨x, fun h => by rw [← hx]; rfl⟩

end PadicSections.G.Mv
