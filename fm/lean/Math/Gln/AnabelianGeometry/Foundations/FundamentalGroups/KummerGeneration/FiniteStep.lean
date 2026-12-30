import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerGeneration.Part01
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerGeneration.FiniteOrbits

namespace PadicSections
namespace G
namespace LayerCommutingAction

open B FrattiniLayerStability LayerLinearAction

variable {K F E : Type} [Field K] [Field F] [Algebra K F] [Field E] [Algebra F E] {l : ℕ}
  {S : Set (HPlace K F)}

theorem rpow_coe {j : ℕ} (p : Submodule (UltralimitFunctionField.FrattiniLayerField K F E l j S) (twT K F E l S))
    (f : twT K F E l S →ₗ[UltralimitFunctionField.FrattiniLayerField K F E l j S] twT K F E l S) (h : ∀ w ∈ p, f w ∈ p) (w : p) :
    ∀ n : ℕ, (((f.restrict h) ^ n) w : twT K F E l S) = (f ^ n) (w : twT K F E l S)
  | 0 => rfl
  | n + 1 => by
    rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply, LinearMap.coe_restrict_apply,
      rpow_coe p f h w n]

theorem pow_apply_eq_pow_mul_of_apply_eq_mul₂ (σ : towerGaloisGroup₂ K F E l S) (u y : twT K F E l S) (hu : σ u = u) (h : σ y = u * y) :
    ∀ n : ℕ, (σ ^ n) y = u ^ n * y
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ', AlgEquiv.mul_apply, pow_apply_eq_pow_mul_of_apply_eq_mul₂ σ u y hu h n, map_mul, map_pow, hu, h]; ring

theorem comm_on {j : ℕ} (σ τ : towerGaloisGroup₂ K F E l S) (hσ : σ ∈ FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ K F E l S) l j)
    (hτ : τ ∈ FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ K F E l S) l j) (w : twT K F E l S)
    (hw : w ∈ UltralimitFunctionField.FrattiniLayerField K F E l (j + 1) S) : σ (τ w) = τ (σ w) := by
  have h := (IntermediateField.mem_fixedField_iff _ _).mp (galois_apply_mem_frattiniLayer τ _ (galois_apply_mem_frattiniLayer σ w hw))
    _ (commutator_mem_frat_succ hσ hτ)
  simp only [AlgEquiv.mul_apply] at h
  rw [← AlgEquiv.mul_apply τ⁻¹ τ, inv_mul_cancel, AlgEquiv.one_apply,
    ← AlgEquiv.mul_apply σ⁻¹ σ, inv_mul_cancel, AlgEquiv.one_apply] at h
  exact h

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in
theorem fin_step {z : F} (hζ : IsPrimitiveRoot (algebraMap F (twT K F E l S) z) l) (hl : 0 < l)
    (hlF : (l : F) ≠ 0) (j : ℕ) (p : Submodule (UltralimitFunctionField.FrattiniLayerField K F E l j S) (twT K F E l S))
    (hpM : ∀ w ∈ p, w ∈ UltralimitFunctionField.FrattiniLayerField K F E l (j + 1) S)
    (hst : ∀ σ : FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ K F E l S) l j, ∀ w ∈ p, lin j σ w ∈ p)
    (R1 : Finset (FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ K F E l S) l j))
    (hR1 : ∀ σ : FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ K F E l S) l j, ∃ r ∈ R1, ∀ w ∈ p,
      (r : towerGaloisGroup₂ K F E l S) w = (σ : towerGaloisGroup₂ K F E l S) w)
    (x : twT K F E l S) (hx : x ∈ p) :
    x ∈ IntermediateField.adjoin F {y : twT K F E l S | y ^ l ∈ UltralimitFunctionField.FrattiniLayerField K F E l j S} := by
  classical
  let R : Finset (p →ₗ[UltralimitFunctionField.FrattiniLayerField K F E l j S] p) := R1.image fun r => (lin j r).restrict (hst r)
  have hζm : IsPrimitiveRoot (algebraMap F (UltralimitFunctionField.FrattiniLayerField K F E l j S) z) l := by
    refine IsPrimitiveRoot.of_map_of_injective (f := algebraMap (UltralimitFunctionField.FrattiniLayerField K F E l j S) (twT K F E l S))
      ?_ (algebraMap (UltralimitFunctionField.FrattiniLayerField K F E l j S) (twT K F E l S)).injective
    rw [← IsScalarTower.algebraMap_apply]; exact hζ
  have hlm : ((l : ℕ) : UltralimitFunctionField.FrattiniLayerField K F E l j S) ≠ 0 := by
    rw [← map_natCast (algebraMap F (UltralimitFunctionField.FrattiniLayerField K F E l j S))]
    exact (map_ne_zero _).mpr hlF
  have hcomm : ∀ f ∈ R, ∀ g ∈ R, g * f = f * g := by
    intro f hf g hg
    obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hg
    refine LinearMap.ext fun w => Subtype.ext ?_
    show (s : towerGaloisGroup₂ K F E l S) ((r : towerGaloisGroup₂ K F E l S) (w : twT K F E l S)) =
      (r : towerGaloisGroup₂ K F E l S) ((s : towerGaloisGroup₂ K F E l S) (w : twT K F E l S))
    exact comm_on _ _ s.2 r.2 _ (hpM _ w.2)
  have hpow : ∀ f ∈ R, f ^ l = 1 := by
    intro f hf
    obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hf
    refine LinearMap.ext fun w => Subtype.ext ?_
    rw [rpow_coe, lin_pow, Module.End.one_apply]
    exact (IntermediateField.mem_fixedField_iff _ _).mp (hpM _ w.2) _ (pow_mem_frattini_succ₂ r.2)
  have hx' := EigenspaceProjection.eig_span hζm hl hlm R hcomm hpow ⟨x, hx⟩
  suffices H : ∀ v ∈ Submodule.span (UltralimitFunctionField.FrattiniLayerField K F E l j S) {w : p | ∀ f ∈ R, ∃ c, f w = c • w},
      (v : twT K F E l S) ∈ IntermediateField.adjoin F {y : twT K F E l S | y ^ l ∈ UltralimitFunctionField.FrattiniLayerField K F E l j S} from
    H _ hx'
  intro v hv
  induction hv using Submodule.span_induction with
  | zero => exact zero_mem _
  | add a b _ _ ha hb => exact add_mem ha hb
  | smul c v _ hv =>
    rw [Submodule.coe_smul, Algebra.smul_def]
    exact mul_mem (IntermediateField.subset_adjoin _ _ (pow_mem c.2 l)) hv
  | mem w hw =>
    refine IntermediateField.subset_adjoin _ _ ?_
    show (w : twT K F E l S) ^ l ∈ UltralimitFunctionField.FrattiniLayerField K F E l j S
    rw [IntermediateField.mem_fixedField_iff]
    intro σ hσ
    obtain ⟨r, hr, hrw⟩ := hR1 ⟨σ, hσ⟩
    obtain ⟨c, hc⟩ := hw _ (Finset.mem_image_of_mem _ hr)
    have hc' := congrArg Subtype.val hc
    rw [LinearMap.coe_restrict_apply, lin_apply, Submodule.coe_smul, Algebra.smul_def, hrw _ w.2] at hc'
    have hcu : σ (algebraMap (UltralimitFunctionField.FrattiniLayerField K F E l j S) _ c) = algebraMap (UltralimitFunctionField.FrattiniLayerField K F E l j S) _ c :=
      (IntermediateField.mem_fixedField_iff _ _).mp c.2 σ hσ
    have h1 := pow_apply_eq_pow_mul_of_apply_eq_mul₂ σ _ _ hcu hc' l
    rw [(IntermediateField.mem_fixedField_iff _ _).mp (hpM _ w.2) _ (pow_mem_frattini_succ₂ hσ)] at h1
    rw [map_pow, hc', mul_pow]
    by_cases hw0 : (w : twT K F E l S) = 0
    · rw [hw0]; simp [hl.ne']
    · have : (algebraMap (UltralimitFunctionField.FrattiniLayerField K F E l j S) (twT K F E l S) c) ^ l = 1 := by
        have h2 : (algebraMap (UltralimitFunctionField.FrattiniLayerField K F E l j S) (twT K F E l S) c) ^ l * (w : twT K F E l S) =
            1 * (w : twT K F E l S) := by rw [one_mul]; exact h1.symm
        exact mul_right_cancel₀ hw0 h2
      rw [this, one_mul]

end LayerCommutingAction
end G
end PadicSections
