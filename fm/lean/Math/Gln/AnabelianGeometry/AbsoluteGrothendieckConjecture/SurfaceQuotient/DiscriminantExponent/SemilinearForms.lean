import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.DiscriminantExponent.Localization
import Mathlib.Tactic.Module
import Mathlib.LinearAlgebra.Matrix.Adjugate

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
noncomputable section

section
variable {S : Type} [CommRing S] [IsDomain S] {J : Type} [AddCommGroup J] [Module S J] (ι : S ≃+* S)

def semilinearFormsSubmodule : Submodule S (J → S) where
  carrier := {l | ∀ (a : S) (w w' : J), l (a • w + w') = ι a * l w + l w'}
  add_mem' := by
    intro l l' hl hl' a w w'
    have h1 : ∀ (a : S) (w w' : J), l (a • w + w') = ι a * l w + l w' := hl
    have h2 : ∀ (a : S) (w w' : J), l' (a • w + w') = ι a * l' w + l' w' := hl'
    simp only [Pi.add_apply]; rw [h1, h2]; ring
  zero_mem' := by intro a w w'; simp
  smul_mem' := by
    intro c l hl a w w'
    have h1 : ∀ (a : S) (w w' : J), l (a • w + w') = ι a * l w + l w' := hl
    simp only [Pi.smul_apply, smul_eq_mul]; rw [h1]; ring

variable {ι}

theorem semilinearForm_map_zero {l : J → S} (hl : l ∈ semilinearFormsSubmodule ι) : l 0 = 0 := by
  have h := hl 1 0 0
  simp only [smul_zero, add_zero, map_one, one_mul] at h
  exact (add_eq_left.mp h.symm)

theorem semilinearForm_map_add {l : J → S} (hl : l ∈ semilinearFormsSubmodule ι) (w w' : J) : l (w + w') = l w + l w' := by
  have h := hl 1 w w'
  simpa using h

theorem semilinearForm_map_smul {l : J → S} (hl : l ∈ semilinearFormsSubmodule ι) (a : S) (w : J) : l (a • w) = ι a * l w := by
  have h := hl a w 0
  rw [add_zero, semilinearForm_map_zero hl, add_zero] at h
  exact h

theorem semilinearForm_map_sum_smul {l : J → S} (hl : l ∈ semilinearFormsSubmodule ι) {n : ℕ} (t : Fin n → S) (y : Fin n → J) :
    l (∑ j, t j • y j) = ∑ j, ι (t j) * l (y j) := by
  let L : J →+ S := AddMonoidHom.mk' l (semilinearForm_map_add hl)
  have : l (∑ j, t j • y j) = L (∑ j, t j • y j) := rfl
  rw [this, map_sum]
  exact Finset.sum_congr rfl fun j _ => semilinearForm_map_smul hl (t j) (y j)

def pairingToForms (b : J → J → S) (hb : ∀ (a : S) (z z' w : J), b (a • z + z') w = a * b z w + b z' w) :
    J →ₗ[S] (J → S) where
  toFun z := b z
  map_add' z z' := by
    funext w; have h := hb 1 z z' w; simpa using h
  map_smul' a z := by
    funext w
    have h0 : b 0 w = 0 := by
      have h := hb 1 0 0 w
      simp only [smul_zero, add_zero, one_mul] at h
      exact add_eq_left.mp h.symm
    have h := hb a z 0 w
    rw [add_zero, h0, add_zero] at h
    simp [h]

def saturationAwayFromPrime {π : S} (hπ : Prime π) (B : Submodule S (J → S)) (k : ℕ) : Submodule S (J → S) where
  carrier := {l | ∃ a : S, ¬ π ∣ a ∧ a • π ^ k • l ∈ B}
  add_mem' := by
    rintro l l' ⟨a, ha, h⟩ ⟨a', ha', h'⟩
    refine ⟨a * a', fun hd => (hπ.dvd_or_dvd hd).elim ha ha', ?_⟩
    have e : (a * a') • π ^ k • (l + l') = a' • (a • π ^ k • l) + a • (a' • π ^ k • l') := by module
    rw [e]; exact B.add_mem (B.smul_mem _ h) (B.smul_mem _ h')
  zero_mem' := ⟨1, hπ.not_dvd_one, by simp⟩
  smul_mem' := by
    rintro c l ⟨a, ha, h⟩
    refine ⟨a, ha, ?_⟩
    have e : a • π ^ k • (c • l) = c • (a • π ^ k • l) := by module
    rw [e]; exact B.smul_mem _ h

theorem saturation_le_succ {π : S} (hπ : Prime π) (B : Submodule S (J → S)) (k : ℕ) :
    saturationAwayFromPrime hπ B k ≤ saturationAwayFromPrime hπ B (k + 1) := by
  rintro l ⟨a, ha, h⟩
  refine ⟨a, ha, ?_⟩
  have e : a • π ^ (k + 1) • l = π • (a • π ^ k • l) := by
    rw [pow_succ]; module
  rw [e]; exact B.smul_mem _ h

theorem saturation_mono {π : S} (hπ : Prime π) (B : Submodule S (J → S)) {k k' : ℕ} (h : k ≤ k') :
    saturationAwayFromPrime hπ B k ≤ saturationAwayFromPrime hπ B k' := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (saturation_le_succ hπ B _)

end
end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
