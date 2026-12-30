import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceGroupDuality.ExtensionSections.Sections
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceGroupDuality.ExtensionSections.DenseGenerators

namespace AbsoluteGrothendieck.ProPSurfaceGroupDuality.ExtensionSections
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProPSurfaceGroupDuality AbsoluteGrothendieck.ProPSurfaceGroupDuality.DualityTheorem Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem isCoc_map_one {V R : Type} [Group V] [TopologicalSpace V] [CommRing R] [TopologicalSpace R]
    (ψ : V →* Rˣ) (φ : V → R) (h : IsCoc ψ φ) : φ 1 = 0 := by
  have e := h.2 1 1
  rw [mul_one, map_one, Units.val_one, one_mul] at e
  linear_combination -e

theorem isCoc_map_inv {V R : Type} [Group V] [TopologicalSpace V] [CommRing R] [TopologicalSpace R]
    (ψ : V →* Rˣ) (φ : V → R) (h : IsCoc ψ φ) (v : V) : φ v⁻¹ = -((ψ v⁻¹ : R) * φ v) := by
  have e := h.2 v⁻¹ v
  rw [inv_mul_cancel, isCoc_map_one ψ φ h] at e
  linear_combination -e

theorem isCoc_eq_of_eq_on_generators {V R : Type} [Group V] [TopologicalSpace V] [CommRing R] [TopologicalSpace R]
    [T2Space R] {g n : ℕ} (s : Gen g n → V) (hD : Dense (Subgroup.closure (Set.range s) : Set V))
    (ψ : V →* Rˣ) (φ₁ φ₂ : V → R) (h₁ : IsCoc ψ φ₁) (h₂ : IsCoc ψ φ₂) (he : φ₁ ∘ s = φ₂ ∘ s) :
    φ₁ = φ₂ := by
  let H : Subgroup V :=
    { carrier := {v | φ₁ v = φ₂ v}
      mul_mem' := fun {v w} hv hw => by
        have hv' : φ₁ v = φ₂ v := hv
        have hw' : φ₁ w = φ₂ w := hw
        show φ₁ (v * w) = φ₂ (v * w)
        rw [h₁.2, h₂.2, hv', hw']
      one_mem' := by
        show φ₁ 1 = φ₂ 1
        rw [isCoc_map_one ψ φ₁ h₁, isCoc_map_one ψ φ₂ h₂]
      inv_mem' := fun {v} hv => by
        have hv' : φ₁ v = φ₂ v := hv
        show φ₁ v⁻¹ = φ₂ v⁻¹
        rw [isCoc_map_inv ψ φ₁ h₁, isCoc_map_inv ψ φ₂ h₂, hv'] }
  have hle : Subgroup.closure (Set.range s) ≤ H := by
    rw [Subgroup.closure_le]
    rintro _ ⟨j, rfl⟩
    exact congrFun he j
  have hcl : IsClosed (H : Set V) := isClosed_eq h₁.1 h₂.1
  funext v
  exact (closure_minimal (fun x hx => hle hx) hcl) (hD v)

def heisenbergHomOfCrossedHom {V R : Type} [Group V] [CommRing R] (ψ : V →* Rˣ) (φ : V → R)
    (hφ : ∀ v w, φ (v * w) = φ v + ψ v * φ w) (h1 : φ 1 = 0) : V →* TwistedHeisenbergMatrix R where
  toFun v := ⟨ψ v, φ v, 0, 0⟩
  map_one' := by apply TwistedHeisenbergMatrix.ext <;> simp [TwistedHeisenbergMatrix.one_def, h1]
  map_mul' v w := by apply TwistedHeisenbergMatrix.ext <;> simp [TwistedHeisenbergMatrix.mul_def, hφ v w]

def heisenbergDiagonalEntry (R : Type) [CommRing R] : TwistedHeisenbergMatrix R →* Rˣ where
  toFun x := x.u
  map_one' := rfl
  map_mul' _ _ := rfl

theorem cuspGroupConditionsImply_crossedHom : LinkStatement p := by
  intro V _ _ _ _ _ _ g n s hP hs R _ _ _ hR ψ hψ
  have hT2 : T2Space R := hR.2.2.2.2.1
  refine ⟨fun φ hφ => ?_, fun a ha => ?_⟩
  · have h2 : surfaceRelator₄ ((heisenbergHomOfCrossedHom ψ φ hφ.2 (isCoc_map_one ψ φ hφ)) ∘ s) = 1 := by
      rw [← map_surfaceRelator₅, hs.1, map_one]
    exact congrArg TwistedHeisenbergMatrix.a h2
  · set hgen : Gen g n → TwistedHeisenbergMatrix R := fun j => ⟨ψ (s j), a j, 0, 0⟩ with hgd
    have hu : (heisenbergDiagonalEntry R).comp (FreeGroup.lift hgen) = ψ.comp (FreeGroup.lift s) :=
      FreeGroup.ext_hom _ _ fun j => by
        show (FreeGroup.lift hgen (FreeGroup.of j)).u = ψ (FreeGroup.lift s (FreeGroup.of j))
        rw [FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
    have hZ : ∀ v w : FreeGroup (Gen g n), (FreeGroup.lift hgen (v * w)).a =
        (FreeGroup.lift hgen v).a + (ψ (FreeGroup.lift s v) : R) * (FreeGroup.lift hgen w).a +
          (fun _ _ : V => (0 : R)) (FreeGroup.lift s v) (FreeGroup.lift s w) := by
      intro v w
      have e : (FreeGroup.lift hgen v).u = ψ (FreeGroup.lift s v) := DFunLike.congr_fun hu v
      rw [map_mul, TwistedHeisenbergMatrix.mul_def, e]
      simp
    have hZr : (FreeGroup.lift hgen (surfaceRelator₄ fun j : Gen g n => FreeGroup.of j)).a = 0 := by
      rw [freeGroup_lift_surfaceRelator]; exact ha
    obtain ⟨z, hzc, hzco, hzj⟩ := twistedExtension_sections_exist p V g n s hP hs R hR ψ hψ (fun _ _ => 0) continuous_const
      rfl (fun _ _ _ => by simp) (fun w => (FreeGroup.lift hgen w).a) hZ hZr
    have hzc' : IsCoc ψ z := ⟨hzc, fun v w => by rw [hzco]; simp⟩
    have hzs : z ∘ s = a := funext fun j => by
      show z (s j) = a j
      rw [hzj j]
      show (FreeGroup.lift hgen (FreeGroup.of j)).a = a j
      rw [FreeGroup.lift_apply_of]
    refine ⟨z, ⟨hzc', hzs⟩, fun φ hφ => ?_⟩
    exact isCoc_eq_of_eq_on_generators s (surface_generators_dense p V g n s hP hs) ψ φ z hφ.1 hzc' (hφ.2.trans hzs.symm)

end
end AbsoluteGrothendieck.ProPSurfaceGroupDuality.ExtensionSections
