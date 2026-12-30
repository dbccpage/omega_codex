import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.TensorInduction.LocallyConstantFunctions

namespace AbsoluteGrothendieck.UniformWeights.TensorInduction₃
open Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]

def constantsInclusionMap : ZMod p →ₗ[ZMod p] LocallyConstant Γ (ZMod p) where
  toFun c := LocallyConstant.const Γ c
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def translationDifferenceMap {d : ℕ} (a : Fin d → Γ) :
    LocallyConstant Γ (ZMod p) →ₗ[ZMod p] (Fin d → LocallyConstant Γ (ZMod p)) :=
  LinearMap.pi (fun i => rightTranslationRep (a i) - LinearMap.id)

def groupAlgebraSumMap {d : ℕ} (ρ : Fin d → MonoidAlgebra (ZMod p) Γ) :
    (Fin d → LocallyConstant Γ (ZMod p)) →ₗ[ZMod p] LocallyConstant Γ (ZMod p) :=
  ∑ i : Fin d, (rightTranslationRep : Representation (ZMod p) Γ _).asAlgebraHom (ρ i) ∘ₗ LinearMap.proj i

theorem translationDifferenceMap_apply {d : ℕ} (a : Fin d → Γ) (f : LocallyConstant Γ (ZMod p)) (i : Fin d) :
    translationDifferenceMap a f i = rightTranslationRep (a i) f - f := rfl

theorem groupAlgebraSumMap_apply {d : ℕ} (ρ : Fin d → MonoidAlgebra (ZMod p) Γ) (φ : Fin d → LocallyConstant Γ (ZMod p)) :
    groupAlgebraSumMap ρ φ = ∑ i : Fin d, (rightTranslationRep : Representation (ZMod p) Γ _).asAlgebraHom (ρ i) (φ i) := by
  rw [groupAlgebraSumMap, LinearMap.sum_apply]; rfl

theorem asAlgebraHom_leftTranslationRep_comm (ρ : MonoidAlgebra (ZMod p) Γ) (w : Γ) (f : LocallyConstant Γ (ZMod p)) :
    (rightTranslationRep : Representation (ZMod p) Γ _).asAlgebraHom ρ (leftTranslationRep₂ w f) =
      leftTranslationRep₂ w ((rightTranslationRep : Representation (ZMod p) Γ _).asAlgebraHom ρ f) := by
  induction ρ using MonoidAlgebra.induction_on with
  | of g => rw [Representation.asAlgebraHom_of, rightTranslation_leftTranslation_comm]
  | add a b ha hb => rw [map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, ha, hb]
  | smul c a ha => rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, ha]

theorem translationDifferenceMap_leftTranslationRep {d : ℕ} (a : Fin d → Γ) (w : Γ) (f : LocallyConstant Γ (ZMod p)) :
    translationDifferenceMap a (leftTranslationRep₂ w f) = leftTranslationOnFamilies d w (translationDifferenceMap a f) := by
  funext i
  rw [leftTranslationOnFamilies_apply, translationDifferenceMap_apply, translationDifferenceMap_apply, map_sub, rightTranslation_leftTranslation_comm]

theorem d1_lt {d : ℕ} (ρ : Fin d → MonoidAlgebra (ZMod p) Γ) (w : Γ)
    (φ : Fin d → LocallyConstant Γ (ZMod p)) : groupAlgebraSumMap ρ (leftTranslationOnFamilies d w φ) = leftTranslationRep₂ w (groupAlgebraSumMap ρ φ) := by
  rw [groupAlgebraSumMap_apply, groupAlgebraSumMap_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => asAlgebraHom_leftTranslationRep_comm (ρ i) w (φ i)

theorem ker_d0 {d : ℕ} (a : Fin d → Γ) (ha : (Subgroup.closure (Set.range a)).topologicalClosure = ⊤)
    (f : LocallyConstant Γ (ZMod p)) : translationDifferenceMap a f = 0 ↔ f ∈ Set.range (constantsInclusionMap (Γ := Γ)) := by
  constructor
  · intro h
    have ho : IsOpen ((vectorStabilizer₂ rightTranslationRep f : Subgroup Γ) : Set Γ) := smooth_rightTranslation f
    have hle : Subgroup.closure (Set.range a) ≤ vectorStabilizer₂ rightTranslationRep f := by
      rw [Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      exact sub_eq_zero.1 (congrFun h i)
    have ht := Subgroup.topologicalClosure_minimal _ hle (Subgroup.isClosed_of_isOpen _ ho)
    rw [ha] at ht
    refine ⟨f 1, ?_⟩
    ext y
    have hy : rightTranslationRep y f = f := ht (Subgroup.mem_top y)
    have := congrArg (fun φ : LocallyConstant Γ (ZMod p) => φ 1) hy
    simp only [rightTranslation_apply, one_mul] at this
    exact this.symm
  · rintro ⟨c, rfl⟩
    funext i
    rw [translationDifferenceMap_apply]
    exact sub_eq_zero.2 rfl

theorem exists_crossedHom_iff_mem_range_translationDifferenceMap {d : ℕ} (a : Fin d → Γ) (m : Fin d → LocallyConstant Γ (ZMod p)) :
    (∃ c : Γ → LocallyConstant Γ (ZMod p), IsLocallyConstant c ∧
      (∀ y z : Γ, c (y * z) = c y + rightTranslationRep y (c z)) ∧ ∀ i : Fin d, c (a i) = m i) ↔
    ∃ f, translationDifferenceMap a f = m := by
  constructor
  · rintro ⟨c, hc, hcr, hm⟩
    refine ⟨⟨fun y => c y 1, hc.comp (fun φ => φ 1)⟩, ?_⟩
    funext i
    rw [translationDifferenceMap_apply, ← hm i]
    ext w
    change c (w * a i) 1 - c w 1 = c (a i) w
    rw [hcr]
    change c w 1 + c (a i) (1 * w) - c w 1 = _
    rw [one_mul]; ring
  · rintro ⟨f, rfl⟩
    refine ⟨fun y => rightTranslationRep y f - f, ?_, ?_, fun i => rfl⟩
    · rw [IsLocallyConstant.iff_eventually_eq]
      intro x
      have ho : IsOpen {y : Γ | rightTranslationRep (x⁻¹ * y) f = f} :=
        (smooth_rightTranslation f).preimage (by fun_prop : Continuous fun y : Γ => x⁻¹ * y)
      have h1 : ∀ᶠ y in 𝓝 x, rightTranslationRep (x⁻¹ * y) f = f := ho.mem_nhds (by simp)
      filter_upwards [h1] with y hy
      have : rightTranslationRep y f = rightTranslationRep x f := by
        conv_rhs => rw [← hy, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]
      rw [this]
    · intro y z
      beta_reduce
      rw [map_mul, Module.End.mul_apply, map_sub]; abel

end
end AbsoluteGrothendieck.UniformWeights.TensorInduction₃
