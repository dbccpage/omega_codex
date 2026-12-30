import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.PlaceDivisors

noncomputable section
open Classical

namespace PadicSections.G.ThetaVarieties

namespace MinimalFieldOfDefinition

variable {Ω : Type} [Field Ω] {n : ℕ}

def Inj (U : Submodule Ω (Fin n → Ω)) (P : Finset (Fin n)) : Prop :=
  ∀ u ∈ U, (∀ i ∈ P, u i = 0) → u = 0

theorem exists_min (U : Submodule Ω (Fin n → Ω)) :
    ∃ P : Finset (Fin n), Inj U P ∧
      ∀ j ∈ P, ∃ u ∈ U, u j = 1 ∧ ∀ i ∈ P, i ≠ j → u i = 0 := by
  obtain ⟨P, hP, hmin⟩ := (wellFounded_lt (α := Finset (Fin n))).has_min {P | Inj U P}
    ⟨Finset.univ, fun u _ h => funext fun i => h i (Finset.mem_univ i)⟩
  refine ⟨P, hP, fun j hj => ?_⟩
  have hne : ¬ Inj U (P.erase j) := fun h =>
    hmin _ h (Finset.erase_ssubset hj)
  simp only [Inj] at hne
  push Not at hne
  obtain ⟨u, hu, hz, hne⟩ := hne
  have huj : u j ≠ 0 := by
    intro h0; apply hne; apply hP u hu; intro i hi
    by_cases hij : i = j
    · subst hij; exact h0
    · exact hz i (Finset.mem_erase.2 ⟨hij, hi⟩)
  refine ⟨(u j)⁻¹ • u, U.smul_mem _ hu, by simp [huj], fun i hi hij => ?_⟩
  simp [hz i (Finset.mem_erase.2 ⟨hij, hi⟩)]

theorem uniq {U : Submodule Ω (Fin n → Ω)} {P : Finset (Fin n)} (hP : Inj U P)
    {v w : Fin n → Ω} (hv : v ∈ U) (hw : w ∈ U) (h : ∀ i ∈ P, v i = w i) : v = w := by
  have := hP (v - w) (U.sub_mem hv hw) (fun i hi => by simp [h i hi])
  exact sub_eq_zero.1 this

theorem proj_exists (K : Type) [Field K] [Algebra K Ω] (L : IntermediateField K Ω) :
    ∃ π : Ω →ₗ[L] L, ∀ c : L, π (c : Ω) = c := by
  obtain ⟨f, hf⟩ : ∃ f : Module.Dual L Ω, f 1 ≠ 0 := by
    by_contra h; push Not at h
    exact one_ne_zero ((Module.forall_dual_apply_eq_zero_iff L (1 : Ω)).1 h)
  refine ⟨(f 1)⁻¹ • f, fun c => ?_⟩
  have : (c : Ω) = c • (1 : Ω) := by rw [Algebra.smul_def, mul_one]; rfl
  rw [this, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, inv_mul_cancel₀ hf, mul_one]

end MinimalFieldOfDefinition

end PadicSections.G.ThetaVarieties
