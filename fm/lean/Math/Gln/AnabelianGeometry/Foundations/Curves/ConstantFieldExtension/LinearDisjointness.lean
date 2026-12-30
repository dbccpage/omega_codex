import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.Places

noncomputable section

open Classical

namespace PadicSections.G.LinearDisjointness

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.Mv

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {g : ℕ} {Fk : Type} [Field Fk]
  [Algebra k Fk]

theorem gen_top {C : Cv k Ω} (hC : C.IsCurveModel) {j : Fk →+* C.F} {e : HPlace k Fk → C.CurvePlace₂}
    (hL : ZarhinThetaJacobians.CarriesFunctionFieldToCurve C (k0 k k Ω) g j e) :
    Subfield.closure (Set.range (algebraMap Ω C.F) ∪ Set.range j) = ⊤ := by
  rw [eq_top_iff, ← hC.2.2.2.2.1]
  apply Subfield.closure_le.2
  rintro x (hx | ⟨b, -, rfl⟩)
  · have h1 : x ∈ C.FunctionSubfieldOver (k0 k k Ω) := Subfield.subset_closure (Or.inl hx)
    rw [hL.2.2.1] at h1
    obtain ⟨y, rfl⟩ := RingHom.mem_fieldRange.1 h1
    exact Subfield.subset_closure (Or.inr ⟨y, rfl⟩)
  · exact Subfield.subset_closure (Or.inl ⟨b, rfl⟩)

theorem in_F0 {C : Cv k Ω} (hC : C.IsCurveModel) {j : Fk →+* C.F} {e : HPlace k Fk → C.CurvePlace₂}
    (hL : ZarhinThetaJacobians.CarriesFunctionFieldToCurve C (k0 k k Ω) g j e) (x : Fk) : j x ∈ C.F₀ := by
  have h1 : j x ∈ C.FunctionSubfieldOver (k0 k k Ω) := by rw [hL.2.2.1]; exact RingHom.mem_fieldRange.2 ⟨x, rfl⟩
  have hle : C.FunctionSubfieldOver (k0 k k Ω) ≤ C.F₀ := by
    apply Subfield.closure_le.2
    rintro y (hy | ⟨b, hb, rfl⟩)
    · exact hy
    · obtain ⟨c, rfl⟩ := AlgHom.mem_fieldRange.1 hb
      show algebraMap Ω C.F (IsScalarTower.toAlgHom k k Ω c) ∈ C.F₀
      rw [IsScalarTower.toAlgHom_apply, ← IsScalarTower.algebraMap_apply]
      exact hC.2.2.2.1 c
  exact hle h1

theorem disj {C : Cv k Ω} (hC : C.IsCurveModel) {j : Fk →+* C.F} {e : HPlace k Fk → C.CurvePlace₂}
    (hL : ZarhinThetaJacobians.CarriesFunctionFieldToCurve C (k0 k k Ω) g j e) :
    ∀ (n : ℕ) (x : Fin n → Fk), LinearIndependent k x → LinearIndependent Ω (j ∘ x) := by
  intro n x hx
  have hc : ∀ c : k, j (algebraMap k Fk c) = algebraMap k C.F c := fun c => by
    rw [hL.1 c, ← IsScalarTower.algebraMap_apply]
  let jk : Fk →ₐ[k] C.F := { toRingHom := j, commutes' := hc }
  have h1 : LinearIndependent k (jk ∘ x) :=
    hx.map' jk.toLinearMap (LinearMap.ker_eq_bot.2 jk.toRingHom.injective)
  exact hC.2.2.2.2.2.1 n (jk ∘ x) (fun i => in_F0 hC hL (x i)) h1

end PadicSections.G.LinearDisjointness
