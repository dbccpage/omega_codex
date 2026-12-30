import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ReesIzumi.Statement

namespace PadicSections
namespace G
namespace ModTwoCoboundaries

open CharactersAndValuations (Z2 ModTwoCharacters IsLocallyConstantTwoCocycle IsLocallyConstantCoboundary₂ cup dd)

theorem mem_hc_iff {T : Type} [Group T] [TopologicalSpace T] (α : T → Z2) :
    α ∈ ModTwoCharacters T ↔ IsLocallyConstant α ∧ ∀ g h, α (g * h) = α g + α h := by
  constructor
  · intro hα
    unfold ModTwoCharacters at hα
    induction hα using Submodule.span_induction with
    | mem x hx => exact hx
    | zero => exact ⟨IsLocallyConstant.const 0, fun _ _ => by simp⟩
    | add x y _ _ hx hy =>
      refine ⟨hx.1.add hy.1, fun g h => ?_⟩
      simp only [Pi.add_apply, hx.2, hy.2]; ring
    | smul a x _ hx =>
      refine ⟨hx.1.comp (fun z => a • z), fun g h => ?_⟩
      simp only [Pi.smul_apply, hx.2, smul_add]
  · intro h; exact Submodule.subset_span h

theorem hc_comp {A B : Type} [Group A] [TopologicalSpace A] [Group B] [TopologicalSpace B]
    (φ : A →* B) (hφ : Continuous φ) {α : B → Z2} (hα : α ∈ ModTwoCharacters B) : (fun g => α (φ g)) ∈ ModTwoCharacters A := by
  rw [mem_hc_iff] at hα ⊢
  exact ⟨hα.1.comp_continuous hφ, fun g h => by simp [map_mul, hα.2]⟩

theorem coboundary_comp_continuous_hom {A B : Type} [Group A] [TopologicalSpace A] [Group B] [TopologicalSpace B]
    (φ : A →* B) (hφ : Continuous φ) {κ : B → B → Z2} (hκ : IsLocallyConstantCoboundary₂ B κ) :
    IsLocallyConstantCoboundary₂ A (fun g h => κ (φ g) (φ h)) := by
  obtain ⟨f, hf, rfl⟩ := hκ
  exact ⟨fun g => f (φ g), hf.comp_continuous hφ, by funext g h; simp [dd, map_mul]⟩

theorem cocycle_comp_continuous_hom {A B : Type} [Group A] [TopologicalSpace A] [Group B] [TopologicalSpace B]
    (φ : A →* B) (hφ : Continuous φ) {κ : B → B → Z2} (hκ : IsLocallyConstantTwoCocycle B κ) :
    IsLocallyConstantTwoCocycle A (fun g h => κ (φ g) (φ h)) := by
  refine ⟨?_, fun g h k => by simpa [map_mul] using hκ.2 (φ g) (φ h) (φ k)⟩
  have : Continuous (fun p : A × A => (φ p.1, φ p.2)) :=
    (hφ.comp continuous_fst).prodMk (hφ.comp continuous_snd)
  exact hκ.1.comp_continuous this

theorem modTwo_coboundary_add {T : Type} [Group T] [TopologicalSpace T] {κ κ' : T → T → Z2}
    (h : IsLocallyConstantCoboundary₂ T κ) (h' : IsLocallyConstantCoboundary₂ T κ') : IsLocallyConstantCoboundary₂ T (κ + κ') := by
  obtain ⟨f, hf, rfl⟩ := h
  obtain ⟨f', hf', rfl⟩ := h'
  refine ⟨f + f', hf.add hf', ?_⟩
  funext g h; simp only [dd, Pi.add_apply]; ring

end ModTwoCoboundaries
end G
end PadicSections
