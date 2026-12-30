import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Valuations.KummerChebotarev.CountReduction

noncomputable section

namespace PadicSections
namespace G

theorem valuation_ring_extends_algebraic : ValuationRingExtendsAlgebraic := by
  intro K L _ _ _ _ v
  let _ : Algebra v L := ((algebraMap K L).comp v.subtype).toAlgebra
  let B := integralClosure v L
  have hinj : Function.Injective (algebraMap v L) :=
    (algebraMap K L).injective.comp Subtype.val_injective
  obtain ⟨Q, -, hQc⟩ := CompatibilityTheory.Ideal.exists_ideal_over_maximal_of_isIntegral (S := B)
    (IsLocalRing.maximalIdeal v) (by
      intro y hy
      rw [RingHom.mem_ker] at hy
      have : algebraMap v L y = 0 := by
        have := congrArg Subtype.val hy
        simpa using this
      rw [hinj (this.trans (map_zero _).symm)]
      exact zero_mem _)
  have hQ : Q ≠ ⊤ := by
    intro ht
    have h1 : (1 : v) ∈ Q.comap (algebraMap v B) := by rw [ht]; trivial
    rw [hQc] at h1
    exact (IsLocalRing.maximalIdeal.isMaximal v).ne_top ((Ideal.eq_top_iff_one _).mpr h1)
  obtain ⟨V, hVB, hVQ⟩ := Ideal.image_subset_nonunits_valuationSubring (A := B.toSubring) Q hQ
  refine ⟨V, ?_⟩
  ext x
  rw [ValuationSubring.mem_comap]
  constructor
  · intro hx
    by_contra hxv
    have hx0 : x ≠ 0 := fun e => hxv (e ▸ v.zero_mem)
    have hxi : x⁻¹ ∈ v := (v.mem_or_inv_mem x).resolve_left hxv
    have hm : (⟨x⁻¹, hxi⟩ : v) ∈ IsLocalRing.maximalIdeal v := by
      intro hu
      apply hxv
      obtain ⟨u, hu⟩ := hu
      have e1 : ((u : v) : K) = x⁻¹ := congrArg Subtype.val hu
      have e2 : (((u⁻¹ : vˣ) : v) : K) * ((u : v) : K) = 1 := by
        have := congrArg Subtype.val (congrArg Units.val (inv_mul_cancel u))
        exact this
      rw [e1] at e2
      have e3 : x = (((u⁻¹ : vˣ) : v) : K) := by
        field_simp at e2
        exact e2.symm
      rw [e3]
      exact ((u⁻¹ : vˣ) : v).2
    have hmQ : algebraMap v B ⟨x⁻¹, hxi⟩ ∈ Q := by
      rw [← Ideal.mem_comap, hQc]; exact hm
    have := hVQ ⟨_, hmQ, rfl⟩
    have e : ((B.toSubring.subtype) (algebraMap v B ⟨x⁻¹, hxi⟩)) = (algebraMap K L x)⁻¹ := by
      show algebraMap K L x⁻¹ = _
      rw [map_inv₀]
    rw [e] at this
    have this' : (algebraMap K L x)⁻¹ ∈ V.nonunits := this
    rcases (V.inv_mem_nonunits_iff).mp this' with h0 | h0
    · exact hx0 ((map_eq_zero_iff _ (algebraMap K L).injective).mp h0)
    · exact h0 hx
  · intro hx
    have : algebraMap K L x ∈ B := by
      have : algebraMap K L x = algebraMap v L ⟨x, hx⟩ := rfl
      rw [this]
      exact isIntegral_algebraMap
    exact hVB this

end G
end PadicSections
