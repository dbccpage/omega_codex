import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open CategoryTheory Limits

namespace ArtinAllFieldsProofs.NeatLevelResolution
open ArtinAllFields.EF.Sh ArtinAllFields.Cx

variable {N : ℕ} {K R : Type} [Field K] [NumberField K] [CommRing R]

def typedJ (S : Set (Pl K)) (J : Subgroup (GA K N)) (W : Rep.{0} R J) : Submodule R (GA K N → W) where
  carrier := {f | (∀ (a : GA K N) (j : J), f (a * j) = W.ρ j⁻¹ (f a)) ∧ ∃ C : Set (GA K N), IsCompact C ∧ ∀ a, part S a ∉ C → f a = 0}
  zero_mem' := ⟨by simp, ∅, isCompact_empty, by simp⟩
  add_mem' := by
    rintro f g ⟨hf, C, hC, zf⟩ ⟨hg, D, hD, zg⟩
    exact ⟨fun a j => by simp [hf a j, hg a j], C ∪ D, hC.union hD, fun a h => by
      simp only [Set.mem_union, not_or] at h; simp [zf a h.1, zg a h.2]⟩
  smul_mem' := by
    rintro r f ⟨hf, C, hC, zf⟩
    exact ⟨fun a j => by simp [hf a j], C, hC, fun a h => by simp [zf a h]⟩

def IsNeatAtPlaces {p : ℕ} (X : Side p K) (S : Set (Pl K)) (J : Subgroup (GA K N)) : Prop :=
  ∀ (a : GA K N) (γ : GL (Fin N) K), a⁻¹ * X.emb γ * a ∈ J ⊔ (cong p K N).map (part Sᶜ) → IsOfFinOrder γ → γ = 1

end ArtinAllFieldsProofs.NeatLevelResolution
