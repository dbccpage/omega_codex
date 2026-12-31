import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.TensorInduction.SmoothRepresentations
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.UniformWeights.TensorInduction₃
open Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]

def locallyConstantPrecomp (h : Γ → Γ) (hc : Continuous h) : LocallyConstant Γ (ZMod p) →ₗ[ZMod p] LocallyConstant Γ (ZMod p) where
  toFun f := ⟨fun y => f (h y), f.isLocallyConstant.comp_continuous hc⟩
  map_add' f g := by ext y; simp
  map_smul' c f := by ext y; simp

theorem locallyConstantPrecomp_apply (h : Γ → Γ) (hc : Continuous h) (f : LocallyConstant Γ (ZMod p)) (y : Γ) :
    locallyConstantPrecomp h hc f y = f (h y) := rfl

def rightTranslationRep : Representation (ZMod p) Γ (LocallyConstant Γ (ZMod p)) where
  toFun z := locallyConstantPrecomp (· * z) (continuous_mul_const z)
  map_one' := by ext f y; simp [locallyConstantPrecomp_apply]
  map_mul' z z' := by ext f y; simp [locallyConstantPrecomp_apply, mul_assoc]

def leftTranslationRep₂ : Representation (ZMod p) Γ (LocallyConstant Γ (ZMod p)) where
  toFun w := locallyConstantPrecomp (w⁻¹ * ·) (continuous_const_mul w⁻¹)
  map_one' := by ext f y; simp [locallyConstantPrecomp_apply]
  map_mul' w w' := by ext f y; simp [locallyConstantPrecomp_apply, mul_assoc]

theorem rightTranslation_apply (z y : Γ) (f : LocallyConstant Γ (ZMod p)) : rightTranslationRep z f y = f (y * z) := rfl
theorem leftTranslationRep_apply (w y : Γ) (f : LocallyConstant Γ (ZMod p)) : leftTranslationRep₂ w f y = f (w⁻¹ * y) := rfl

theorem rightTranslation_leftTranslation_comm (z w : Γ) (f : LocallyConstant Γ (ZMod p)) : rightTranslationRep z (leftTranslationRep₂ w f) = leftTranslationRep₂ w (rightTranslationRep z f) := by
  ext y; simp [rightTranslation_apply, leftTranslationRep_apply, mul_assoc]

def vectorStabilizer₂ {M : Type} [AddCommGroup M] [Module (ZMod p) M] (ρ : Representation (ZMod p) Γ M) (m : M) :
    Subgroup Γ where
  carrier := {y : Γ | ρ y m = m}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at *
    rw [map_mul, Module.End.mul_apply, hb, ha]
  inv_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq] at *
    conv_lhs => rw [← ha]
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

theorem smooth_of_eventually_nhds_one {M : Type} [AddCommGroup M] [Module (ZMod p) M] (ρ : Representation (ZMod p) Γ M)
    (h : ∀ m : M, ∀ᶠ g in 𝓝 (1 : Γ), ρ g m = m) : HasOpenStabilizers p ρ :=
  smooth_of_open_stabilizer ρ (fun m => ⟨vectorStabilizer₂ ρ m, Subgroup.isOpen_of_mem_nhds _ (h m), fun _ hg => hg⟩)

variable [CompactSpace Γ]

theorem locallyConstant_eventually_invariant_nhds_one (f : LocallyConstant Γ (ZMod p)) (m : Γ → Γ → Γ)
    (hm : Continuous (fun z : Γ × Γ => m z.1 z.2)) (h1 : ∀ y, m 1 y = y) :
    ∀ᶠ v in 𝓝 (1 : Γ), ∀ y, f (m v y) = f y := by
  have ho : IsOpen {z : Γ × Γ | f (m z.1 z.2) = f z.2} := by
    have hl : IsLocallyConstant (fun z : Γ × Γ => f (m z.1 z.2) - f z.2) :=
      IsLocallyConstant.comp₂ (f.isLocallyConstant.comp_continuous hm)
        (f.isLocallyConstant.comp_continuous continuous_snd) (· - ·)
    have := hl.isOpen_fiber 0
    convert this using 1; ext z; simp [sub_eq_zero]
  have := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (1 : Γ))
    (P := fun v y => f (m v y) = f y) (fun y _ => ho.mem_nhds (by simp [h1]))
  simpa using this

theorem smooth_rightTranslation : HasOpenStabilizers p (rightTranslationRep : Representation (ZMod p) Γ _) := by
  apply smooth_of_eventually_nhds_one; intro f
  filter_upwards [locallyConstant_eventually_invariant_nhds_one f (fun v y => y * v) (continuous_snd.mul continuous_fst) (fun y => mul_one y)]
    with v hv
  ext y; exact hv y

theorem smooth_leftTranslation : HasOpenStabilizers p (leftTranslationRep₂ : Representation (ZMod p) Γ _) := by
  apply smooth_of_eventually_nhds_one; intro f
  filter_upwards [locallyConstant_eventually_invariant_nhds_one f (fun v y => v⁻¹ * y) (continuous_fst.inv.mul continuous_snd)
    (fun y => by simp)] with v hv
  ext y; exact hv y

def leftTranslationOnFamilies (d : ℕ) : Representation (ZMod p) Γ (Fin d → LocallyConstant Γ (ZMod p)) where
  toFun w := LinearMap.pi (fun i => leftTranslationRep₂ w ∘ₗ LinearMap.proj i)
  map_one' := by ext φ i y; simp
  map_mul' w w' := by ext φ i y; simp

theorem leftTranslationOnFamilies_apply (d : ℕ) (w : Γ) (φ : Fin d → LocallyConstant Γ (ZMod p)) (i : Fin d) :
    leftTranslationOnFamilies d w φ i = leftTranslationRep₂ w (φ i) := rfl

theorem smooth_leftTranslationOnFamilies (d : ℕ) : HasOpenStabilizers p (leftTranslationOnFamilies d : Representation (ZMod p) Γ _) := by
  apply smooth_of_eventually_nhds_one; intro φ
  have h : ∀ i, ∀ᶠ g in 𝓝 (1 : Γ), leftTranslationRep₂ g (φ i) = φ i := by
    intro i
    filter_upwards [locallyConstant_eventually_invariant_nhds_one (φ i) (fun v y => v⁻¹ * y) (continuous_fst.inv.mul continuous_snd)
      (fun y => by simp)] with v hv
    ext y; exact hv y
  filter_upwards [Filter.eventually_all.2 h] with g hg
  funext i; exact hg i

end
end AbsoluteGrothendieck.UniformWeights.TensorInduction₃
