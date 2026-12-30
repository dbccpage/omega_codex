import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusExistence.Main
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.TorsionAutomorphisms

noncomputable section
namespace PadicSections
namespace G
namespace IntegralResidueLocalHom

open Polynomial

theorem int_of_finite {F : Type} [Field F] (E : Subfield F) [Finite E] (r : F) (hr : r ∈ E) :
    IsIntegral ℤ r := by
  obtain ⟨a, b, hab, he⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun n : ℕ => (⟨r ^ n, pow_mem hr n⟩ : E))
  have he' : r ^ a = r ^ b := congrArg Subtype.val he
  rcases lt_or_gt_of_ne hab with h | h
  · refine ⟨X ^ b - X ^ a, ?_, ?_⟩
    · exact monic_X_pow_sub (by rw [degree_X_pow]; exact_mod_cast h)
    · simp [he']
  · refine ⟨X ^ a - X ^ b, ?_, ?_⟩
    · exact monic_X_pow_sub (by rw [degree_X_pow]; exact_mod_cast h)
    · simp [he']

section Res

variable {K : Type} [Field K]

def rho (u : ValuationSubring (HE.Cl K)) : HE.below u →+* u :=
  ((algebraMap K (HE.Cl K)).comp (HE.below u).subtype).codRestrict u.toSubring (fun a => a.2)

instance rho_local (u : ValuationSubring (HE.Cl K)) : IsLocalHom (rho u) := by
  refine ⟨fun a ha => ?_⟩
  have ha0 : (a : K) ≠ 0 := by
    intro h0
    apply not_isUnit_zero (M₀ := u)
    have : rho u a = 0 := Subtype.ext (by
      show algebraMap K (HE.Cl K) (a : K) = 0
      rw [h0, map_zero])
    rwa [this] at ha
  obtain ⟨b, hb⟩ := ha.exists_right_inv
  have hinv : ((a : K))⁻¹ ∈ HE.below u := by
    show algebraMap K (HE.Cl K) (a : K)⁻¹ ∈ u
    have h2 : algebraMap K (HE.Cl K) (a : K) * (b : HE.Cl K) = 1 := congrArg Subtype.val hb
    rw [map_inv₀]
    have : (algebraMap K (HE.Cl K) (a : K))⁻¹ = (b : HE.Cl K) :=
      (eq_inv_of_mul_eq_one_right h2).symm
    rw [this]; exact b.2
  exact isUnit_iff_exists_inv.2 ⟨⟨_, hinv⟩, Subtype.ext (mul_inv_cancel₀ ha0)⟩

theorem res_int (u : ValuationSubring (HE.Cl K)) [Finite (IsLocalRing.ResidueField (HE.below u))]
    (c : u) : IsIntegral ℤ (IsLocalRing.residue u c) := by
  classical
  set w := HE.below u
  have hint : IsIntegral K (c : HE.Cl K) := Algebra.IsIntegral.isIntegral _
  set m := minpoly K (c : HE.Cl K)
  have hm0 : m ≠ 0 := minpoly.ne_zero hint
  obtain ⟨i0, hi0, hmax⟩ := Finset.exists_max_image m.support (fun i => w.valuation (m.coeff i))
    (Polynomial.support_nonempty.2 hm0)
  have hc0 : m.coeff i0 ≠ 0 := Polynomial.mem_support_iff.1 hi0
  have hpos : 0 < w.valuation (m.coeff i0) := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 hc0
  have hdiv : ∀ j, m.coeff j / m.coeff i0 ∈ w := by
    intro j
    rw [← w.valuation_le_one_iff, map_div₀, div_le_one₀ hpos]
    by_cases hj : j ∈ m.support
    · exact hmax j hj
    · rw [Polynomial.notMem_support_iff.1 hj, map_zero]; exact zero_le
  set m1 := C (m.coeff i0)⁻¹ * m
  have hm1 : ∀ j, m1.coeff j = m.coeff j / m.coeff i0 := by
    intro j; rw [coeff_C_mul, div_eq_inv_mul]
  have hl : m1 ∈ Polynomial.lifts w.subtype := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro j; refine ⟨⟨m1.coeff j, ?_⟩, rfl⟩; rw [hm1]; exact hdiv j
  obtain ⟨mw, hmw0⟩ := hl
  have hmw : mw.map w.subtype = m1 := hmw0
  set Pb := mw.map (IsLocalRing.residue w)
  have hPb : Pb ≠ 0 := by
    intro h0
    have := congrArg (fun P => P.coeff i0) h0
    simp only [Pb, coeff_map, coeff_zero] at this
    have hc1 : (mw.coeff i0 : K) = 1 := by
      have := congrArg (fun P => P.coeff i0) hmw
      simp only [coeff_map] at this
      exact this.trans (by rw [hm1, div_self hc0])
    have hu : IsUnit (mw.coeff i0) := by
      rw [show mw.coeff i0 = 1 from Subtype.ext hc1]; exact isUnit_one
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).2 hu this
  letI : Algebra (IsLocalRing.ResidueField w) (IsLocalRing.ResidueField u) :=
    (IsLocalRing.ResidueField.map (rho u)).toAlgebra
  have hroot : aeval (IsLocalRing.residue u c) Pb = 0 := by
    have hcomp : u.subtype.comp (rho u) = (algebraMap K (HE.Cl K)).comp w.subtype := RingHom.ext fun _ => rfl
    have h1 : (mw.map (rho u)).eval c = 0 := by
      apply Subtype.ext
      have e1 : (((mw.map (rho u)).eval c : u) : HE.Cl K) = ((mw.map (rho u)).map u.subtype).eval (c : HE.Cl K) := by
        rw [Polynomial.eval_map (f := u.subtype), eval₂_map]
        rw [eval_map]
        exact Polynomial.hom_eval₂ mw (rho u) u.subtype c
      rw [e1, Polynomial.map_map, hcomp, ← Polynomial.map_map, hmw, eval_map, ← aeval_def, map_mul, aeval_C,
        minpoly.aeval, mul_zero]
      rfl
    have h2 := congrArg (IsLocalRing.residue u) h1
    rw [map_zero, ← eval₂_at_apply, eval₂_map] at h2
    rw [aeval_def, eval₂_map]
    convert h2 using 2
    ext a
    exact IsLocalRing.ResidueField.map_residue (rho u) a
  have halg : IsIntegral (IsLocalRing.ResidueField w) (IsLocalRing.residue u c) :=
    (isAlgebraic_iff_isIntegral).1 ⟨Pb, hPb, hroot⟩
  set E := IntermediateField.adjoin (IsLocalRing.ResidueField w) {IsLocalRing.residue u c}
  have : FiniteDimensional (IsLocalRing.ResidueField w) E := IntermediateField.adjoin.finiteDimensional halg
  have : Finite E := Module.finite_of_finite (IsLocalRing.ResidueField w)
  exact int_of_finite E.toSubfield _ (IntermediateField.mem_adjoin_simple_self _ _)

end Res

end IntegralResidueLocalHom
end G
end PadicSections
