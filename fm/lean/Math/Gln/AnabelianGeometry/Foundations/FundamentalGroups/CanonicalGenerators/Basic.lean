import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaGenerators.Marking

noncomputable section

namespace PadicSections
namespace G
namespace CanonicalGeneratorMarking

open B FrattiniFrame CyclicSubgroupClosure ConjugacyStableCyclicCoset CanonicalGeneratorsOverPlace

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

theorem canonicalGenerator_pow {b : ℕ} {W : towerPlace k L A l S} {σ : towerGaloisGroup₂ k L A l S} {ζ : k} (hζ : ζ ≠ 0)
    (h : IsCanonicalGeneratorAtLevel l b ζ W σ) (n : ℕ) : IsCanonicalGeneratorAtLevel l b (ζ ^ n) W (σ ^ n) := by
  refine ⟨Subgroup.pow_mem _ h.1 n, fun V hV t ht m y hy hv => ?_⟩
  have h1 := h.2 V hV t ht m y hy hv
  have h2 := StabilizerPowerConstants.valuation_pow_smul_div_sub_pow_lt_one W σ h.1 hy (StabilizerPowerConstants.const_unit W hζ m) (StabilizerPowerConstants.const_fix σ ζ m) h1 n
  have e : (algebraMap L (twT k L A l S) (algebraMap k L ζ) ^ m) ^ n =
      algebraMap L _ (algebraMap k L (ζ ^ n)) ^ m := by
    rw [map_pow, map_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
  rwa [e] at h2

theorem canonicalGenerator_mul {b : ℕ} {W : towerPlace k L A l S} {σ x : towerGaloisGroup₂ k L A l S} {ζ : k} (hζ : ζ ≠ 0)
    (h : IsCanonicalGeneratorAtLevel l b ζ W σ) (hx : x ∈ twStab W)
    (hn : ∀ V : HPlace k L, W.1.comap (algebraMap L _) = V.1 → ∀ t : L, IsUnif V t →
      ∀ (m : ℤ) (y : twT k L A l S), y ≠ 0 →
        W.1.valuation (y ^ (l ^ b) * algebraMap L _ t ^ (-m)) = 1 → W.1.valuation (x y / y - 1) < 1) :
    IsCanonicalGeneratorAtLevel l b ζ W (σ * x) := by
  refine ⟨(twStab W).mul_mem h.1 hx, fun V hV t ht m y hy0 hv => ?_⟩
  have h1 := h.2 V hV t ht m y hy0 hv
  have h2 := hn V hV t ht m y hy0 hv
  have e2 : σ (x y / y) - 1 = σ (x y / y - 1) := by rw [map_sub, map_one]
  have h3 : W.1.valuation (σ (x y / y) - 1) < 1 := by
    rw [e2]; exact (valuation_aut_lt_one_iff₂ W.1 ⊤ σ (fun a _ => h.1 a) (IntermediateField.mem_top)).2 h2
  rw [CanonicalInertiaGenerators.mul_ratio hy0, ← one_mul (algebraMap L (twT k L A l S) (algebraMap k L ζ) ^ m)]
  exact valuation_mul_sub_mul_units_lt_one W.1 (map_one _) (StabilizerPowerConstants.const_unit W hζ m) h3 h1

theorem mem_stab_galoisActPlace (τ σ : towerGaloisGroup₂ k L A l S) (W : towerPlace k L A l S) :
    σ ∈ twStab (LimitLayerStabilizers.galoisActPlace τ W) ↔ τ⁻¹ * σ * τ ∈ twStab W := by
  constructor
  · intro h a
    have := h (τ a)
    simp only [LimitLayerStabilizers.galoisActPlace_mem, AlgEquiv.symm_apply_apply] at this
    simpa [AlgEquiv.mul_apply, AlgEquiv.aut_inv] using this
  · intro h a
    have := h (τ.symm a)
    simp only [LimitLayerStabilizers.galoisActPlace_mem]
    simpa [AlgEquiv.mul_apply, AlgEquiv.aut_inv] using this

end CanonicalGeneratorMarking
end G
end PadicSections

end
