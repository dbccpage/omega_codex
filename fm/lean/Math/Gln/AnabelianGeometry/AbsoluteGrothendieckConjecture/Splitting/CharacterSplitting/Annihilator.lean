import Mathlib

namespace AbsoluteGrothendieck.WeightTowerSplitting.CharacterSplitting
open Module Matrix

section
variable {K : Type} [Field K] {R : ℕ}

def dotProductBilinForm : LinearMap.BilinForm K (Fin R → K) := dotProductBilin K K

def sh_ann (S : Submodule K (Fin R → K)) : Submodule K (Fin R → K) := (dotProductBilinForm (K := K) (R := R)).orthogonal S

theorem sh_mem_ann (S : Submodule K (Fin R → K)) (x : Fin R → K) : x ∈ sh_ann S ↔ ∀ z ∈ S, x ⬝ᵥ z = 0 := by
  unfold sh_ann
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  refine forall₂_congr fun z _ => ?_
  simp [dotProductBilinForm, dotProductBilin, dotProduct_comm]

theorem sh_refl : (dotProductBilinForm (K := K) (R := R)).IsRefl := by
  intro x y h
  simpa [LinearMap.IsRefl, dotProductBilinForm, dotProductBilin, dotProduct_comm] using h

theorem dotProductBilinForm_nondegenerate : (dotProductBilinForm (K := K) (R := R)).Nondegenerate := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · funext i
    have := hx (Pi.single i 1)
    simpa [dotProductBilinForm, dotProductBilin] using this
  · funext i
    have := hx (Pi.single i 1)
    simpa [dotProductBilinForm, dotProductBilin] using this

theorem sh_finrank_ann (S : Submodule K (Fin R → K)) : finrank K (sh_ann S) + finrank K S = R := by
  have h := LinearMap.BilinForm.finrank_orthogonal (dotProductBilinForm_nondegenerate (K := K) (R := R)) S
  have hS := Submodule.finrank_le S
  simp only [finrank_fin_fun] at h hS
  unfold sh_ann
  omega

theorem sh_ann_ann (S : Submodule K (Fin R → K)) : sh_ann (sh_ann S) = S := by
  unfold sh_ann
  exact LinearMap.BilinForm.orthogonal_orthogonal dotProductBilinForm_nondegenerate sh_refl S

theorem sh_ann_anti {S T : Submodule K (Fin R → K)} (h : S ≤ T) : sh_ann T ≤ sh_ann S := by
  intro x hx
  rw [sh_mem_ann] at hx ⊢
  exact fun z hz => hx z (h hz)

theorem sh_ann_sup (S T : Submodule K (Fin R → K)) : sh_ann (S ⊔ T) = sh_ann S ⊓ sh_ann T := by
  ext x
  simp only [Submodule.mem_inf, sh_mem_ann]
  constructor
  · intro h
    exact ⟨fun z hz => h z (Submodule.mem_sup_left hz), fun z hz => h z (Submodule.mem_sup_right hz)⟩
  · rintro ⟨h1, h2⟩ z hz
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hz
    rw [dotProduct_add, h1 a ha, h2 b hb, add_zero]
end

end AbsoluteGrothendieck.WeightTowerSplitting.CharacterSplitting
