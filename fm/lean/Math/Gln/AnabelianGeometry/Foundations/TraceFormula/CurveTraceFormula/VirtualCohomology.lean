import Gln.AnabelianGeometry.Foundations.RepresentationTheory.EigenvalueFunctions.Defs
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.Defs

noncomputable section

namespace PadicSections
namespace G
namespace FreeProLEulerCharacteristic

open VirtualEigenvalueFunctions₂

variable {l : ℕ} [Fact l.Prime] {E : Type} [Group E] {n : ℕ}

def dualAct (ρ : E →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl l)) (e : E) :
    (Fin n → PadicAlgCl l) →ₗ[PadicAlgCl l] (Fin n → PadicAlgCl l) :=
  Matrix.toLin' (Matrix.transpose (ρ e⁻¹ : Matrix (Fin n) (Fin n) (PadicAlgCl l)))

def ContragredientContinuousCocycles [TopologicalSpace E] (ρ : E →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl l))
    (F : Subgroup E) : Submodule (PadicAlgCl l) (F → (Fin n → PadicAlgCl l)) where
  carrier := {z | (∀ f f' : F, z (f * f') = z f + dualAct ρ f (z f')) ∧ Continuous z}
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨fun f f' => ?_, ha'.add hb'⟩
    have h1 := ha f f'
    have h2 := hb f f'
    simp only [Pi.add_apply, map_add]
    rw [h1, h2]; abel
  zero_mem' := ⟨fun f f' => by simp, continuous_const⟩
  smul_mem' := by
    rintro c a ⟨ha, ha'⟩
    refine ⟨fun f f' => ?_, ha'.const_smul c⟩
    have h1 := ha f f'
    simp only [Pi.smul_apply, map_smul]
    rw [h1, smul_add]

def Stmt : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (E H : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] [TotallyDisconnectedSpace E] [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H]
    (pr : E →* H), Continuous pr → Function.Surjective pr →
    PadicSections.G.CgProL l pr.ker → (∃ (d : ℕ) (x : Fin d → pr.ker), PadicSections.G.CgFreeOn l x) →
    ∀ (n : ℕ) (ρ : E →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl l)), IsRep l ⊤ (ρ.comp (⊤ : Subgroup E).subtype) →
    ∃ (n₀ n₁ : ℕ) (ρ₀ : H →* Matrix.GeneralLinearGroup (Fin n₀) (PadicAlgCl l))
      (ρ₁ : H →* Matrix.GeneralLinearGroup (Fin n₁) (PadicAlgCl l)),
      IsRep l ⊤ (ρ₀.comp (⊤ : Subgroup H).subtype) ∧ IsRep l ⊤ (ρ₁.comp (⊤ : Subgroup H).subtype) ∧
      (∀ (e : E) (f : pr.ker),
        (ρ₀ (pr e)⁻¹ : Matrix (Fin n₀) (Fin n₀) (PadicAlgCl l)).charpoly ∣
          (ρ ((f : E) * e)⁻¹ : Matrix (Fin n) (Fin n) (PadicAlgCl l)).charpoly) ∧
      ∀ (e : E) (T : ContragredientContinuousCocycles ρ pr.ker →ₗ[PadicAlgCl l] ContragredientContinuousCocycles ρ pr.ker),
        (∀ z (f : pr.ker), (T z).1 ⟨e * f * e⁻¹, pr.normal_ker.conj_mem _ f.2 e⟩ =
          dualAct ρ e (z.1 f)) →
        (ρ₀ (pr e)⁻¹ : Matrix (Fin n₀) (Fin n₀) (PadicAlgCl l)).trace -
            (ρ₁ (pr e)⁻¹ : Matrix (Fin n₁) (Fin n₁) (PadicAlgCl l)).trace =
          (ρ e⁻¹ : Matrix (Fin n) (Fin n) (PadicAlgCl l)).trace - LinearMap.trace _ _ T

end FreeProLEulerCharacteristic
end G
end PadicSections
