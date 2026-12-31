import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.TensorInduction.LocallyConstantFunctions

namespace AbsoluteGrothendieck.UniformWeights.TensorInduction₃
open Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
variable (N : Subgroup Γ) (hN : IsOpen (N : Set Γ))

open Classical in
def cosetPartProjector (c : Γ ⧸ N) : Module.End (ZMod p) (LocallyConstant Γ (ZMod p)) where
  toFun f := ⟨fun y => if (y : Γ ⧸ N) = c then f y else 0, by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have ho : IsOpen {y : Γ | y⁻¹ * x ∈ N} := hN.preimage (by fun_prop : Continuous fun y : Γ => y⁻¹ * x)
    have h1 : ∀ᶠ y in 𝓝 x, y⁻¹ * x ∈ N := ho.mem_nhds (by simp)
    filter_upwards [h1, f.isLocallyConstant.eventually_eq x] with y hy hf
    have : (y : Γ ⧸ N) = x := QuotientGroup.eq.2 hy
    rw [this]
    split_ifs
    · exact hf
    · rfl⟩
  map_add' f g := by
    ext y
    change (if (y : Γ ⧸ N) = c then f y + g y else 0) =
      (if (y : Γ ⧸ N) = c then f y else 0) + (if (y : Γ ⧸ N) = c then g y else 0)
    split_ifs <;> simp
  map_smul' a f := by
    ext y
    change (if (y : Γ ⧸ N) = c then a * f y else 0) = a * (if (y : Γ ⧸ N) = c then f y else 0)
    split_ifs <;> simp

open Classical in
theorem cosetPartProjector_apply (c : Γ ⧸ N) (f : LocallyConstant Γ (ZMod p)) (y : Γ) :
    cosetPartProjector N hN c f y = if (y : Γ ⧸ N) = c then f y else 0 := rfl

theorem locallyConstant_finset_sum_apply₄ {ι : Type} (s : Finset ι) (f : ι → LocallyConstant Γ (ZMod p)) (y : Γ) :
    (∑ i ∈ s, f i) y = ∑ i ∈ s, f i y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl

theorem sum_cosetPartProjector_apply [Fintype (Γ ⧸ N)] (f : LocallyConstant Γ (ZMod p)) : ∑ c, cosetPartProjector N hN c f = f := by
  ext y
  rw [locallyConstant_finset_sum_apply₄]
  simp [cosetPartProjector_apply]

theorem leftTranslationRep_cosetPartProjector (w : Γ) (c : Γ ⧸ N) (f : LocallyConstant Γ (ZMod p)) :
    leftTranslationRep₂ w (cosetPartProjector N hN c f) = cosetPartProjector N hN (w • c) (leftTranslationRep₂ w f) := by
  ext y
  rw [leftTranslationRep_apply, cosetPartProjector_apply, cosetPartProjector_apply, leftTranslationRep_apply]
  have : ((w⁻¹ * y : Γ) : Γ ⧸ N) = c ↔ (y : Γ ⧸ N) = w • c := by
    rw [← inv_smul_eq_iff]; rfl
  by_cases h : (y : Γ ⧸ N) = w • c
  · rw [if_pos h, if_pos (this.2 h)]
  · rw [if_neg h, if_neg (fun h' => h (this.1 h'))]

def cosetPartProjectorPi (d : ℕ) (c : Γ ⧸ N) : Module.End (ZMod p) (Fin d → LocallyConstant Γ (ZMod p)) :=
  LinearMap.pi (fun i => cosetPartProjector N hN c ∘ₗ LinearMap.proj i)

theorem sum_cosetPartProjector [Fintype (Γ ⧸ N)] : ∑ c, cosetPartProjector (p := p) N hN c = 1 := by
  apply LinearMap.ext; intro f
  rw [LinearMap.sum_apply, sum_cosetPartProjector_apply]; rfl

theorem leftTranslationRep_mul_cosetPartProjector (w : Γ) (c : Γ ⧸ N) :
    leftTranslationRep₂ w * cosetPartProjector (p := p) N hN c = cosetPartProjector N hN (w • c) * leftTranslationRep₂ w :=
  LinearMap.ext fun f => leftTranslationRep_cosetPartProjector N hN w c f

theorem sum_cosetPartProjectorPi [Fintype (Γ ⧸ N)] (d : ℕ) : ∑ c, cosetPartProjectorPi (p := p) N hN d c = 1 := by
  apply LinearMap.ext; intro φ
  rw [LinearMap.sum_apply]
  funext i
  rw [Finset.sum_apply]
  exact sum_cosetPartProjector_apply N hN (φ i)

theorem leftTranslationOnFamilies_mul_cosetPartProjectorPi [CompactSpace Γ] (d : ℕ) (w : Γ) (c : Γ ⧸ N) :
    leftTranslationOnFamilies d w * cosetPartProjectorPi (p := p) N hN d c = cosetPartProjectorPi N hN d (w • c) * leftTranslationOnFamilies d w :=
  LinearMap.ext fun φ => funext fun i => leftTranslationRep_cosetPartProjector N hN w c (φ i)

end
end AbsoluteGrothendieck.UniformWeights.TensorInduction₃
