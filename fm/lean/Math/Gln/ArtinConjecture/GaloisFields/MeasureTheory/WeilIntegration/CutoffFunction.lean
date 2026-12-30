import Gln.ArtinConjecture.GaloisFields.MeasureTheory.WeilIntegration.BumpFunction
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Basic
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Topology Pointwise Filter MeasureTheory

namespace ArtinGaloisProofs.a12_weil

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

lemma integral_mul_right_of_inv {K : Type} [Group K] [MeasurableSpace K] [MeasurableMul K]
    [MeasurableInv K] (ν : Measure K) [ν.IsMulLeftInvariant] [ν.IsInvInvariant]
    (F : K → ℝ) (k : K) : ∫ h, F (h * k) ∂ν = ∫ h, F h ∂ν := by
  have e1 : ∫ h, F (h * k) ∂ν = ∫ h, F ((k⁻¹ * h⁻¹)⁻¹) ∂ν := by simp
  have e2 : ∫ h, F ((k⁻¹ * h⁻¹)⁻¹) ∂ν = ∫ h, F ((k⁻¹ * h)⁻¹) ∂ν :=
    integral_inv_eq_self (fun h => F ((k⁻¹ * h)⁻¹)) ν
  have e3 : ∫ h, F ((k⁻¹ * h)⁻¹) ∂ν = ∫ h, F h⁻¹ ∂ν :=
    integral_mul_left_eq_self (fun h => F h⁻¹) k⁻¹
  rw [e1, e2, e3, integral_inv_eq_self (fun h => F h) ν]

theorem cut_exists (H : Subgroup G) (ν : Measure H) (hH : IsClosed (H : Set G))
    (hν : ν.IsHaarMeasure) (hνi : ν.IsInvInvariant) :
    ∃ β : G → ℝ, Continuous β ∧ (∀ g, 0 ≤ β g) ∧
      (∀ g, ∫⁻ h : H, ENNReal.ofReal (β (h * g)) ∂ν = 1) ∧
      (∀ K : Set G, IsCompact K →
        IsCompact (closure {g | β g ≠ 0 ∧ ∃ h : H, ∃ x ∈ K, g = h * x})) := by
  obtain ⟨β₀, hc, hnn, hcov, hsupp⟩ := bump_exists H hH
  have hemb := hH.isClosedEmbedding_subtypeVal
  have hS : ∀ L : Set G, IsCompact L → ∃ S : Set H, IsCompact S ∧
      ∀ g ∈ L, ∀ h : H, h ∉ S → β₀ ((h : G) * g) = 0 := by
    intro L hL
    obtain ⟨C, hC, hCL⟩ := hsupp L hL
    refine ⟨Subtype.val ⁻¹' (C * L⁻¹), hemb.isCompact_preimage (hC.mul hL.inv), ?_⟩
    intro g hg h hh
    by_contra hne
    apply hh
    have h1 := hCL h g hg hne
    show (h : G) ∈ C * L⁻¹
    exact ⟨_, h1, g⁻¹, Set.inv_mem_inv.mpr hg, by group⟩
  have hcont2 : Continuous fun p : G × H => β₀ ((p.2 : G) * p.1) := by fun_prop
  have hint : ∀ g, Integrable (fun h : H => β₀ ((h : G) * g)) ν := by
    intro g
    obtain ⟨S, hSc, hS0⟩ := hS {g} isCompact_singleton
    refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
    exact HasCompactSupport.intro hSc fun h hh => hS0 g rfl h hh
  let φ : G → ℝ := fun g => ∫ h : H, β₀ ((h : G) * g) ∂ν
  have hφc : Continuous φ := by
    refine continuous_iff_continuousAt.2 fun g₀ => ?_
    obtain ⟨L, hLc, hL⟩ := exists_compact_mem_nhds g₀
    obtain ⟨S, hSc, hS0⟩ := hS L hLc
    have hon : ContinuousOn φ (interior L) := by
      refine continuousOn_integral_of_compact_support hSc ?_ ?_
      · exact (hcont2.comp continuous_id).continuousOn
      · intro p x hp hx
        exact hS0 p (interior_subset hp) x hx
    exact hon.continuousAt (interior_mem_nhds.mpr hL)
  have hφpos : ∀ g, 0 < φ g := by
    intro g
    obtain ⟨h₀, hh₀⟩ := hcov g
    obtain ⟨S, hSc, hS0⟩ := hS {g} isCompact_singleton
    exact Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := h₀) (by fun_prop)
      (HasCompactSupport.intro hSc fun h hh => hS0 g rfl h hh) (fun h => hnn _) hh₀.ne'
  have hφinv : ∀ (k : H) g, φ ((k : G) * g) = φ g := by
    intro k g
    have := integral_mul_right_of_inv ν (fun h : H => β₀ ((h : G) * g)) k
    simp only [Subgroup.coe_mul, mul_assoc] at this
    exact this
  refine ⟨fun g => β₀ g / φ g, hc.div hφc fun g => (hφpos g).ne',
    fun g => div_nonneg (hnn g) (hφpos g).le, ?_, ?_⟩
  · intro g
    have e1 : ∀ h : H, ENNReal.ofReal (β₀ ((h : G) * g) / φ ((h : G) * g)) =
        ENNReal.ofReal (β₀ ((h : G) * g)) * (ENNReal.ofReal (φ g))⁻¹ := by
      intro h
      rw [hφinv, ENNReal.ofReal_div_of_pos (hφpos g), div_eq_mul_inv]
    simp_rw [e1]
    rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (hφpos g)).ne'),
      ← ofReal_integral_eq_lintegral_ofReal (hint g) (Eventually.of_forall fun h => hnn _)]
    exact ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (hφpos g)).ne' ENNReal.ofReal_ne_top
  · intro K hK
    obtain ⟨C, hC, hCK⟩ := hsupp K hK
    refine hC.of_isClosed_subset isClosed_closure (closure_minimal ?_ hC.isClosed)
    rintro g ⟨hg, h, x, hx, rfl⟩
    refine hCK h x hx fun h0 => hg ?_
    simp [h0]

end ArtinGaloisProofs.a12_weil
