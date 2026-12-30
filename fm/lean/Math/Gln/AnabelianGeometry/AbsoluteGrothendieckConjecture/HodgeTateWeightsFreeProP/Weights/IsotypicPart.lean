import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Weights.CharacterKernel
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Weights.ProjectorEigenvectors

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights.CrossedHomWeights

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt

noncomputable section

variable (p : ℕ) [Fact p.Prime]

variable {F : Type} [Group F] [TopologicalSpace F] {V U : Subgroup F}

def homPsiPart (hN : ∀ v ∈ V, ∀ u ∈ U, v * u * v⁻¹ ∈ U) (ψ : V →* ℂ_[p]ˣ) :
    Submodule ℂ_[p] (U → ℂ_[p]) where
  carrier := {f | isContinuousHomToCp p U f ∧
    ∀ (v : V) (u : U), f ⟨(v : F) * u * (v : F)⁻¹, hN v v.2 u u.2⟩ = (ψ v : ℂ_[p]) * f u}
  add_mem' := by
    rintro f g ⟨hf1, hf2⟩ ⟨hg1, hg2⟩
    refine ⟨(continuousHomSubmodule p U).add_mem hf1 hg1, fun v u => ?_⟩
    simp only [Pi.add_apply, hf2, hg2]
    ring
  zero_mem' := ⟨(continuousHomSubmodule p U).zero_mem, fun v u => by simp⟩
  smul_mem' := by
    rintro c f ⟨hf1, hf2⟩
    refine ⟨(continuousHomSubmodule p U).smul_mem c hf1, fun v u => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, hf2]
    ring

theorem homPsiPart_le (hN : ∀ v ∈ V, ∀ u ∈ U, v * u * v⁻¹ ∈ U) (ψ : V →* ℂ_[p]ˣ) :
    homPsiPart p hN ψ ≤ continuousHomSubmodule p U := fun _ hf => hf.1

variable {p}

theorem crossedHom_restrict_mem_homPsiPart [IsTopologicalGroup F] (hUV : U ≤ V)
    (hN : ∀ v ∈ V, ∀ u ∈ U, v * u * v⁻¹ ∈ U) (ψ : V →* ℂ_[p]ˣ)
    (hψU : ∀ u : U, ψ ⟨u, hUV u.2⟩ = 1) {φ : V → ℂ_[p]} (hφ : φ ∈ crossedHomSubmodule p V ψ) :
    (fun u : U => φ ⟨u, hUV u.2⟩) ∈ homPsiPart p hN ψ := by
  have hcr := hφ.2
  have h1 : φ 1 = 0 := by
    have := hcr 1 1
    rw [mul_one, map_one, Units.val_one, one_mul] at this
    linear_combination -this
  have hinv : ∀ v : V, (ψ v : ℂ_[p]) * φ v⁻¹ = -φ v := by
    intro v
    have := hcr v v⁻¹
    rw [mul_inv_cancel, h1] at this
    linear_combination -this
  refine ⟨⟨hφ.1.comp (Continuous.subtype_mk continuous_subtype_val _), fun u w => ?_⟩,
    fun v u => ?_⟩
  · have e : (⟨((u * w : U) : F), hUV (u * w).2⟩ : V) = ⟨u, hUV u.2⟩ * ⟨w, hUV w.2⟩ := rfl
    simp only
    rw [e, hcr, hψU, Units.val_one, one_mul]
  · have e : (⟨(v : F) * u * (v : F)⁻¹, hUV (hN v v.2 u u.2)⟩ : V) =
        v * ⟨u, hUV u.2⟩ * v⁻¹ := rfl
    simp only
    rw [e, hcr, hcr, map_mul, hψU, mul_one, hinv]
    ring

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights.CrossedHomWeights
