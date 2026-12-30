import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicDerivative.MittagLefflerDescent
import Gln.AnabelianGeometry.Foundations.Valuations.PlaceExtension.Main

noncomputable section

open Classical Polynomial

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem memBaseOfMemAllSpecializations_holds : MemBaseOfMemAllSpecializations := by
  intro p K k Ω _ _ _ _ _ _ _ hU x hx
  by_contra hxk
  obtain ⟨-, hcl, -, -⟩ := hU
  have hkc : IsAlgClosed k := hcl.isAlgClosed
  let L' : Subfield Ω := (k0 K k Ω).toSubfield
  have hL'e : k ≃+* L' :=
    (AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom K k Ω)).toRingEquiv
  have hL' : IsAlgClosed L' := IsAlgClosed.of_ringEquiv k L' hL'e
  have hx0 : x ≠ 0 := by rintro rfl; exact hxk (zero_mem _)
  set y := x⁻¹ with hy
  have hyL : y ∉ Set.range (algebraMap L' Ω) := by
    rintro ⟨c, hc⟩
    apply hxk
    have : x = (c : Ω)⁻¹ := by rw [hy] at hc; change (c : Ω) = x⁻¹ at hc; rw [hc, inv_inv]
    rw [this]
    exact inv_mem c.2
  have hinj : Function.Injective (aeval y : L'[X] →ₐ[L'] Ω) := by
    refine (injective_iff_map_eq_zero _).2 fun q hq => ?_
    by_contra hq0
    have hint : IsIntegral L' y := (IsAlgebraic.isIntegral ⟨q, hq0, hq⟩)
    exact hyL (minpoly.mem_range_of_degree_eq_one L' y
      (IsAlgClosed.degree_eq_one_of_irreducible L' (minpoly.irreducible hint)))
  have hal : ∀ c : L', algebraMap L' Ω c = c := fun c => rfl
  let f : L'[X] →ₐ[L'] Ω := aeval y
  let e := AlgEquiv.ofInjective f hinj
  let R : Subring Ω := f.range.toSubring
  let τ : R →+* Ω := ((algebraMap L' Ω).comp (constantCoeff : L'[X] →+* L')).comp
    (e.symm : f.range →+* L'[X])
  obtain ⟨s, hs1, -⟩ := ringHomExtendsToSpecialization_holds Ω R L' τ hL'
    (fun a => (constantCoeff ((e.symm : f.range →+* L'[X]) a)).2)
  have hC : ∀ c : L', τ ⟨(c : Ω), ⟨C c, by simp [f, hal]⟩⟩ = c := by
    intro c
    have h1 : e.symm ⟨(c : Ω), ⟨C c, by simp [f, hal]⟩⟩ = C c := by
      rw [AlgEquiv.symm_apply_eq]; ext; simp [e, f, hal]
    simp only [τ, RingHom.coe_comp, Function.comp_apply]
    erw [h1]; simp [hal]
  have hOv : s.IsSpecializationOver (k0 K k Ω) := by
    intro c hc
    have := hs1 ⟨c, ⟨C ⟨c, hc⟩, by simp [f, hal]⟩⟩
    rwa [hC ⟨c, hc⟩] at this
  have hxs := hx s hOv
  have hy0 : τ ⟨y, ⟨X, by simp [f]⟩⟩ = 0 := by
    have h1 : e.symm ⟨y, ⟨X, by simp [f]⟩⟩ = X := by
      rw [AlgEquiv.symm_apply_eq]; ext; simp [e, f]
    simp only [τ, RingHom.coe_comp, Function.comp_apply]
    erw [h1]; simp
  obtain ⟨hyw, hρy⟩ := hs1 ⟨y, ⟨X, by simp [f]⟩⟩
  rw [hy0] at hρy
  have h1 : (⟨x, hxs⟩ : s.w) * ⟨y, hyw⟩ = 1 := by
    ext; simp [hy, mul_inv_cancel₀ hx0]
  have h2 := congrArg s.ρ h1
  rw [map_mul, map_one] at h2
  change s.ρ ⟨x, hxs⟩ * s.ρ ⟨y, hyw⟩ = 1 at h2
  rw [hρy, mul_zero] at h2
  exact zero_ne_one h2

end PadicSections.G.Mv
