import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.PoleChebotarev.CommonRootTrace
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.DualInvariants.MatricesNearOne
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.DualInvariants.Reduction

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem poleCheb_holds : PoleCheb := by
  intro l p _ hp hlp ka K _ _ _ _ _ hK pi hUnif E _ _ _ _ _ j W hW s hsc hs2 hs1 f ch et hH hGal b S hS
  intro g hg
  obtain ⟨n, hn, hchn⟩ := hH.1
  have hetn : et (g ^ n) = 1 := by
    obtain ⟨x, hx, ph, hph, hmem⟩ := cFDenL_holds p hp ka K hK et.ker hGal.1 g f
    rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at hmem
    rw [map_pow, hmem, hGal.2.2 x hx ph hph, hchn]
  have hτ : j (HE.tau W (g ^ n)) = 4 := by
    by_contra hne
    have hpos : 0 < ‖j (HE.tau W (g ^ n)) - 4‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have := tau_near_four_of_common_root hp hlp hK pi j W hW s hsc hs2 hs1 f ch et hH hGal b S hS (g ^ n)
      (dualInvariantsVanishOpen_barPow p g hg n) hetn _ (half_pos hpos)
    linarith
  set A := normalizedRepMatrix j W s g with hAdef
  have hBt : (A ^ n).trace ^ 2 = 4 := by
    rw [hAdef, ← dualInvariantsVanishOpen_W0pow]
    have hs0 : (s (g ^ n) : EllAdicAlgClosure l) ≠ 0 := (s _).ne_zero
    have e : j (HE.tau W (g ^ n)) = (normalizedRepMatrix j W s (g ^ n)).trace ^ 2 := by
      rw [HE.tau, map_div₀, map_pow j, dualInvariantsVanishOpen_tr j W s (g ^ n), ← hs2 (g ^ n)]
      field_simp
    rw [← e, hτ]
  have hBd : (A ^ n).det = 1 := by
    rw [hAdef, ← dualInvariantsVanishOpen_W0pow]; exact dualInvariantsVanishOpen_det j W s hs2 _
  have h0 := det_mul_self_sub_one_eq_zero_of_trace_sq_eq_four (A ^ n) hBd hBt
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
  have hfix : Matrix.vecMul w (A ^ (2 * n)) = w := by
    rw [show 2 * n = n * 2 from mul_comm 2 n, pow_mul, pow_two]
    rw [Matrix.vecMul_sub, Matrix.vecMul_one, sub_eq_zero] at hw
    exact hw
  have hA := traceSqEqFourOfPowFixedRowVector_holds l A (dualInvariantsVanishOpen_det j W s hs2 g) (dualInvariantsVanishOpen_close j W hW s hs1 g)
    w hw0 (2 * n) (by omega) hfix
  apply (j : E →+* EllAdicAlgClosure l).injective
  have hs0 : (s g : EllAdicAlgClosure l) ≠ 0 := (s g).ne_zero
  simp only [HE.tau, RingHom.coe_coe, map_div₀, map_pow, dualInvariantsVanishOpen_tr j W s g, ← hs2 g, map_ofNat]
  rw [mul_pow, hA]
  field_simp

end FunctionFieldLFunctionRoots
end G
end PadicSections
