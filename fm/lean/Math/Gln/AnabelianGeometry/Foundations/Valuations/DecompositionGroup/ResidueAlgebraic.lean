import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.DecompositionGroup.ResidueConstant

noncomputable section

namespace PadicSections
namespace G
namespace FamCut

open Polynomial IsLocalRing

variable {K : Type} [Field K] (u : ValuationSubring (HE.Cl K))

def BelowInclusion : HE.below u →+* u :=
  (algebraMap K (HE.Cl K)).restrict (HE.below u) u (fun _ hx => hx)

theorem belowInclusion_coe (a : HE.below u) :
    ((BelowInclusion u a : u) : HE.Cl K) = algebraMap K (HE.Cl K) a := rfl

instance isLocalHom_inclusion_below : IsLocalHom (BelowInclusion u) := by
  refine ⟨fun a ha => ?_⟩
  obtain ⟨b, hb⟩ := ha.exists_right_inv
  have h1 : algebraMap K (HE.Cl K) a * (b : HE.Cl K) = 1 := by
    have := congrArg Subtype.val hb
    simpa [belowInclusion_coe] using this
  have ha0 : (a : K) ≠ 0 := by
    intro h; rw [h, map_zero, zero_mul] at h1; exact zero_ne_one h1
  have hinv : (a : K)⁻¹ ∈ HE.below u := by
    show algebraMap K (HE.Cl K) (a : K)⁻¹ ∈ u
    rw [map_inv₀, inv_eq_of_mul_eq_one_right h1]
    exact b.2
  refine ⟨⟨a, ⟨_, hinv⟩, ?_, ?_⟩, rfl⟩ <;> apply Subtype.ext <;> simp [ha0]

theorem residue_algebraic_over_residueField_below {x : HE.Cl K} (hx : x ∈ u) :
    ∃ P : (ResidueField (HE.below u))[X], P ≠ 0 ∧
      P.eval₂ (ResidueField.map (BelowInclusion u)) (residue u ⟨x, hx⟩) = 0 := by
  classical
  set f := minpoly K x with hf
  have hint : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  have hf0 : f ≠ 0 := minpoly.ne_zero hint
  have hsupp : f.support.Nonempty := Polynomial.support_nonempty.2 hf0
  obtain ⟨j, hj, hmax⟩ := f.support.exists_max_image
    (fun i => u.valuation (algebraMap K (HE.Cl K) (f.coeff i))) hsupp
  set c := f.coeff j
  have hc0 : c ≠ 0 := Polynomial.mem_support_iff.1 hj
  set g := C c⁻¹ * f with hg
  have hgc : ∀ i, g.coeff i ∈ HE.below u := by
    intro i
    show algebraMap K (HE.Cl K) (g.coeff i) ∈ u
    rw [← ValuationSubring.valuation_le_one_iff, hg, coeff_C_mul, map_mul, map_mul, map_inv₀]
    by_cases hi : f.coeff i = 0
    · rw [hi, map_zero, map_zero, mul_zero]; exact zero_le
    · have hle := hmax i (Polynomial.mem_support_iff.2 hi)
      have hcv : u.valuation (algebraMap K (HE.Cl K) c) ≠ 0 := by
        rw [Valuation.ne_zero_iff]; exact (_root_.map_ne_zero _).2 hc0
      rw [map_inv₀, inv_mul_le_iff₀ (zero_lt_iff.2 hcv), mul_one]
      exact hle
  have hsub : (↑g.coeffs : Set K) ⊆ (HE.below u).toSubring := by
    intro y hy
    obtain ⟨i, -, rfl⟩ := Polynomial.mem_coeffs_iff.1 hy
    exact hgc i
  set gv := g.toSubring (HE.below u).toSubring hsub
  have hgj : gv.coeff j = 1 := by
    apply Subtype.ext
    rw [Polynomial.coeff_toSubring]
    simp [hg, c, hc0]
  refine ⟨gv.map (residue (HE.below u)), ?_, ?_⟩
  · intro h0
    have := congrArg (fun P => P.coeff j) h0
    simp only [coeff_map, hgj, map_one, coeff_zero] at this
    exact one_ne_zero this
  · rw [Polynomial.eval₂_map]
    have hcomp : (ResidueField.map (BelowInclusion u)).comp (residue (HE.below u)) =
        (residue u).comp (BelowInclusion u) := by
      ext a; exact ResidueField.map_residue _ a
    rw [hcomp, ← Polynomial.hom_eval₂]
    have h0 : gv.eval₂ (BelowInclusion u) ⟨x, hx⟩ = 0 := by
      apply Subtype.ext
      have := Polynomial.hom_eval₂ gv (BelowInclusion u) u.subtype ⟨x, hx⟩
      simp only [ValuationSubring.coe_subtype] at this
      rw [this]
      have hc2 : u.subtype.comp (BelowInclusion u) =
          (algebraMap K (HE.Cl K)).comp (HE.below u).toSubring.subtype := by
        ext a; rfl
      rw [hc2, ← Polynomial.eval₂_map, Polynomial.map_toSubring]
      simp only [ZeroMemClass.coe_zero]
      rw [hg, Polynomial.eval₂_mul, Polynomial.eval₂_C, ← Polynomial.aeval_def, minpoly.aeval,
        mul_zero]
    rw [h0, map_zero]

end FamCut
end G
end PadicSections
