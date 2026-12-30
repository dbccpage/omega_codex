import Gln.GaussianModel.Foundations.Flow.HaarVolume

namespace FormsAsCovers.Close.Hermite
open GaussianFoundations

variable {Z : Flow} {X : Type*} {f : Z → X}

def kernel (f : Z → X) : Subgroup Z where
  carrier := {g | ∀ a b, f (a * g * b) = f (a * b)}
  one_mem' := by simp
  mul_mem' {g _} h k a b := by rw [← mul_assoc, k, h]
  inv_mem' {g} h a b := by simpa using (h (a * g⁻¹) b).symm

theorem mem_kernel {g : Z} : g ∈ kernel f ↔ ∀ a b, f (a * g * b) = f (a * b) := .rfl

instance : (kernel f).Normal := ⟨fun _ h g a b => by simpa [mul_assoc] using h (a * g) (g⁻¹ * b)⟩

theorem isClosed_kernel [TopologicalSpace X] [T2Space X] (c : Continuous f) : IsClosed (kernel f : Set Z) := by
  change IsClosed {g | ∀ a b, f (a * g * b) = f (a * b)}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_const

def HasRank (d : ℕ) (f : Z → X) : Prop := ∃ ρ : Z →ₜ* Matrix.unitaryGroup (Fin d) ℂ, ∀ g, Z.pos g = 0 → ρ g = 1 → g ∈ kernel f

def stab (f : Z → X) : Subgroup Z where
  carrier := {g | ∀ σ, f (g * σ) = f σ}
  one_mem' := by simp
  mul_mem' h k σ := by rw [mul_assoc, h, k]
  inv_mem' {g} h σ := by simpa using (h (g⁻¹ * σ)).symm

theorem kernel_le_stab : kernel f ≤ stab f := fun _ h σ => by simpa using h 1 σ

theorem le_kernel {V : Subgroup Z} [n : V.Normal] (h : V ≤ stab f) : V ≤ kernel f := fun g m a b => by
  simpa [mul_assoc] using h (n.conj_mem g m a) (a * b)

theorem isClosed_stab [TopologicalSpace X] [T2Space X] (c : Continuous f) : IsClosed (stab f : Set Z) := by
  change IsClosed {g | ∀ σ, f (g * σ) = f σ}
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_const

def HasRankOn (H : Subgroup Z) (d : ℕ) (f : Z → X) : Prop :=
  ∃ ρ : H →ₜ* Matrix.unitaryGroup (Fin d) ℂ, ∀ h, ρ h = 1 → ∀ σ, f (h * σ) = f σ

theorem HasRank.on {d} : HasRank d f → HasRankOn Z.ker d f := fun ⟨ρ, h⟩ =>
  ⟨ρ.comp ⟨Z.ker.subtype, continuous_subtype_val⟩, fun g e => kernel_le_stab (h g g.2 e)⟩

end FormsAsCovers.Close.Hermite
