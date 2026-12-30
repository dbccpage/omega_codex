import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrameExistence.ModelStatements

noncomputable section

open Classical

namespace PadicSections.G.AutomorphismLift

open PadicSections.G.Mv PadicSections.G.ThetaVarieties PadicSections.B

theorem lf (hEx2 : CurveMapExistence) : PadicSections.G.ModelStatements.KernelActionLiftsToModel := by
  intro p K k _ _ _ Ω _ _ hp hU G X _ _ _ d ρ N hNn hρk M hM
  have keep : ∀ g ∈ d.ker, ∀ x : fx k ρ N, ρ g x ∈ fx k ρ N := by
    intro g hg x
    have hk : ∀ c : k, ρ g (algebraMap k X c) = algebraMap k X c := fun c => by
      rw [hρk g c, MonoidHom.mem_ker.1 hg]; rfl
    let σ : X ≃ₐ[k] X := AlgEquiv.ofRingEquiv (f := ρ g) hk
    have hS : (σ : X → X) '' Fxd ρ N ⊆ Fxd ρ N := by
      rintro _ ⟨y, hy, rfl⟩ h hh
      have hc : g⁻¹ * h * g ∈ N := by simpa using hNn.conj_mem h hh g⁻¹
      show ρ h (ρ g y) = ρ g y
      have e1 : ρ h (ρ g y) = ρ (h * g) y := by rw [map_mul]; rfl
      have e2 : h * g = g * (g⁻¹ * h * g) := by group
      rw [e1, e2, map_mul]
      show ρ g (ρ (g⁻¹ * h * g) y) = ρ g y
      rw [hy _ hc]
    have hmap : (fx k ρ N).map σ.toAlgHom ≤ fx k ρ N := by
      unfold fx; rw [IntermediateField.adjoin_map]; exact IntermediateField.adjoin.mono k _ _ hS
    exact hmap ⟨x, x.2, rfl⟩
  intro g hg
  refine ⟨keep g hg, ?_⟩
  have hg' := inv_mem hg
  let a : fx k ρ N →ₐ[k] fx k ρ N :=
    { toFun := fun x => ⟨ρ g x, keep g hg x⟩
      map_one' := Subtype.ext (map_one (ρ g))
      map_mul' := fun x y => Subtype.ext (map_mul (ρ g) (x : X) (y : X))
      map_zero' := Subtype.ext (map_zero (ρ g))
      map_add' := fun x y => Subtype.ext (map_add (ρ g) (x : X) (y : X))
      commutes' := fun c => Subtype.ext (by
        show ρ g (algebraMap k X c) = algebraMap k X c
        rw [hρk g c, MonoidHom.mem_ker.1 hg]; rfl) }
  have hab : Function.Bijective a := by
    refine ⟨fun x y h => Subtype.ext ((ρ g).injective (congrArg Subtype.val h)), fun y =>
      ⟨⟨ρ g⁻¹ y, keep g⁻¹ hg' y⟩, Subtype.ext ?_⟩⟩
    show (ρ g * ρ g⁻¹) (y : X) = y
    rw [← map_mul, mul_inv_cancel, map_one]; rfl
  obtain ⟨J, hJu, -, -, -, hbij⟩ := hEx2 p k Ω hp hU M.C M.C hM.2.1.1 hM.2.1.1 M.C.g M.C.g _ _ hM.1 hM.1
    M.j M.e M.j M.e hM.2.2 hM.2.2 a
  have hJ := (hJu J).2 rfl
  have hJx : ∀ x, J (M.j x) = M.j (a x) := fun x => RingHom.congr_fun hJ x
  have hJb := hbij hab
  refine ⟨AlgEquiv.ofBijective J hJb, ?_, fun x x₁ hx => ?_⟩
  · intro f
    have hFL := hM.2.2.2.2.1
    show f ∈ M.C.FunctionSubfieldOver (k0 k k Ω) ↔ J f ∈ M.C.FunctionSubfieldOver (k0 k k Ω)
    rw [hFL, RingHom.mem_fieldRange, RingHom.mem_fieldRange]
    constructor
    · rintro ⟨y, rfl⟩; exact ⟨a y, (hJx y).symm⟩
    · rintro ⟨y', hy'⟩
      obtain ⟨y, rfl⟩ := hab.2 y'
      refine ⟨y, hJb.1 ?_⟩
      rw [hJx]; exact hy'
  · show J (M.j x) = M.j x₁
    rw [hJx]; congr 1; exact Subtype.ext hx.symm

end PadicSections.G.AutomorphismLift
