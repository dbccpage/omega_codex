import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Statement

namespace AbsoluteGrothendieck.CrossedProductExtension.FactorSystem
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.ClosedSurfaceGroups
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def rdX {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (π : E →* Γ) (hπ : Continuous π)
    (ρ : InertiaOfOpenSubgroup p Γ →* MulAut π.ker) (g n : ℕ) (α β : Fin g → π.ker) (x : Fin n → π.ker)
    (hM : AbsoluteGrothendieck.CuspedSurfaceGroupWeights.MarkedGaloisHypotheses p (InertiaOfOpenSubgroup p Γ) π.ker ρ α β x) (hW : AbsoluteGrothendieck.CuspedSurfaceGroupWeights.OnlyWeightsZeroOne p ρ) (hG : AbsoluteGrothendieck.L0.Good p ρ) :
    AbsoluteGrothendieck.L0.Ctx p :=
  { H0 := InertiaOfOpenSubgroup p Γ, F := π.ker, iC := isCompact_iff_compactSpace.mp
      (isClosed_singleton.preimage hπ : IsClosed (π.ker : Set E)).isCompact, ρ := ρ, g := g, n := n,
    α := α, β := β, x := x, hyp := hM, w01 := hW, good := hG }

variable {p}
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] (π : E →* Γ) (s : Γ → E)

def rdR (σ : Γ) : MulAut π.ker := MulAut.conjNormal (s σ)

theorem coe_sectionConj (σ : Γ) (f : π.ker) : ((rdR π s σ f : π.ker) : E) = s σ * f * (s σ)⁻¹ :=
  MulAut.conjNormal_apply _ _

def sectionFactorSystem (hs : ∀ σ, π (s σ) = σ) (σ τ : Γ) : π.ker :=
  ⟨s σ * s τ * (s (σ * τ))⁻¹, by simp [MonoidHom.mem_ker, hs]⟩

theorem sectionFactorSystem_val (hs : ∀ σ, π (s σ) = σ) (σ τ : Γ) :
    ((sectionFactorSystem π s hs σ τ : π.ker) : E) = s σ * s τ * (s (σ * τ))⁻¹ := rfl

variable {π s}

theorem sectionConj_sectionConj (hs : ∀ σ, π (s σ) = σ) (σ τ : Γ) (y : π.ker) :
    rdR π s σ (rdR π s τ y) = sectionFactorSystem π s hs σ τ * rdR π s (σ * τ) y * (sectionFactorSystem π s hs σ τ)⁻¹ := by
  apply Subtype.ext
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, coe_sectionConj, sectionFactorSystem_val]
  group

theorem sectionFactorSystem_cocycle (hs : ∀ σ, π (s σ) = σ) (σ τ υ : Γ) :
    rdR π s σ (sectionFactorSystem π s hs τ υ) * sectionFactorSystem π s hs σ (τ * υ) =
      sectionFactorSystem π s hs σ τ * sectionFactorSystem π s hs (σ * τ) υ := by
  apply Subtype.ext
  simp only [Subgroup.coe_mul, coe_sectionConj, sectionFactorSystem_val, mul_assoc]
  group

theorem sectionFactorSystem_one_left (hs : ∀ σ, π (s σ) = σ) (hs1 : s 1 = 1) (τ : Γ) : sectionFactorSystem π s hs 1 τ = 1 := by
  apply Subtype.ext
  simp [sectionFactorSystem_val, hs1]

theorem sectionFactorSystem_one_right (hs : ∀ σ, π (s σ) = σ) (hs1 : s 1 = 1) (σ : Γ) : sectionFactorSystem π s hs σ 1 = 1 := by
  apply Subtype.ext
  simp [sectionFactorSystem_val, hs1]

theorem sectionFactorSystem_eq_one_of_mem_inertia (hs : ∀ σ, π (s σ) = σ)
    (hsH : ∀ σ τ : Γ, (σ : padicAbsGaloisGroup p) ∈ padicInertiaSubgroup p → (τ : padicAbsGaloisGroup p) ∈ padicInertiaSubgroup p → s (σ * τ) = s σ * s τ)
    (σ τ : Γ) (hσ : (σ : padicAbsGaloisGroup p) ∈ padicInertiaSubgroup p) (hτ : (τ : padicAbsGaloisGroup p) ∈ padicInertiaSubgroup p) :
    sectionFactorSystem π s hs σ τ = 1 := by
  apply Subtype.ext
  simp [sectionFactorSystem_val, hsH σ τ hσ hτ]

variable [IsTopologicalGroup E]

theorem continuous_sectionConj (hsc : Continuous s) : Continuous fun q : Γ × π.ker => rdR π s q.1 q.2 := by
  refine continuous_induced_rng.2 ?_
  simp only [Function.comp_def, coe_sectionConj]
  exact ((hsc.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)).mul
    (hsc.comp continuous_fst).inv

theorem continuous_sectionFactorSystem (hs : ∀ σ, π (s σ) = σ) (hsc : Continuous s) :
    Continuous fun q : Γ × Γ => sectionFactorSystem π s hs q.1 q.2 := by
  refine continuous_induced_rng.2 ?_
  simp only [Function.comp_def, sectionFactorSystem_val]
  exact ((hsc.comp continuous_fst).mul (hsc.comp continuous_snd)).mul
    (hsc.comp (continuous_fst.mul continuous_snd)).inv

end
end AbsoluteGrothendieck.CrossedProductExtension.FactorSystem
