import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.LegendreCurvePoints
import Gln.AnabelianGeometry.Foundations.EllipticCurves.RationalEndomorphisms.AdditiveAgreement
import Gln.AnabelianGeometry.Foundations.EllipticCurves.SupersingularFrobenius.Iterate
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.WeilPairing.GaloisEquivariance
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section
open Classical

namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

section S2
variable {κ K L : Type} [Field κ] [Field K] [Field L] [Algebra κ K] [Algebra K L]

theorem val_push_of_fixed (s : ConstantPreservingAut₃ K L) (g : K → K) (hs : ∀ d, s.σ (algebraMap K L d) = algebraMap K L (g d))
    (Q : HPlace K L) {z : L} (hz : s.σ z = z) {d : K} (h : Val Q z d) : Val (HPlace.push s Q) z (g d) := by
  show (HPlace.push s Q).1.valuation (z - algebraMap K L (g d)) < 1
  have e : s.σ.symm (z - algebraMap K L (g d)) = z - algebraMap K L d := by
    rw [RingEquiv.symm_apply_eq, map_sub, hz, hs]
  have h2 := (HPlace.push_lt_iff s Q (z - algebraMap K L (g d)) 1).2 (by
    rw [e, map_one, map_one]; exact h)
  simpa using h2

theorem valuation_le_one_of_push_of_fixed (s : ConstantPreservingAut₃ K L) (Q : HPlace K L) {z : L} (hz : s.σ z = z)
    (h : (HPlace.push s Q).1.valuation z ≤ 1) : Q.1.valuation z ≤ 1 := by
  have h2 := (HPlace.push_le_iff s Q z 1).1 (by simpa using h)
  have e : s.σ.symm z = z := by rw [RingEquiv.symm_apply_eq, hz]
  simpa [e] using h2

theorem vp_push_eq_frobenius_smul [IsAlgClosed K] (hL : IsFunField K L) {l : ℕ} {ε : ℤˣ} {a : κ} (hS : IsSupersingularParameter l ε a) (f : ℕ)
    (s : ConstantPreservingAut₃ K L) (hs : ∀ d, s.σ (algebraMap K L d) = algebraMap K L (d ^ l ^ (2 * f)))
    (u : PtL (algebraMap κ K a) L) (hu : HasCoordsIn₂ {z | s.σ z = z} u) (Q : HPlace K L) :
    vp _ u (HPlace.push s Q) = (((ε : ℤ) * l) ^ f) • vp _ u Q := by
  have hq : ∀ d : K, d ^ l ^ (2 * f) = d ^ (l ^ 2) ^ f := fun d => by rw [← pow_mul]
  have hOk : IsLegendreParameter (algebraMap κ K a) := hS.1 |> fun h => PadicSections.G.LtL_T0_A.admissible_parameter_algebraMap h
  rcases PadicSections.G.LtL_TR_A.co_cases u with rfl | ⟨x, y, hxy⟩
  · rw [PadicSections.G.LtL_T0_A.valueAtPlace_zero₂, PadicSections.G.LtL_T0_A.valueAtPlace_zero₂, smul_zero]
  have hx : s.σ x = x := ((hu x y hxy).1 : _)
  have hy : s.σ y = y := ((hu x y hxy).2 : _)
  by_cases h0 : vp _ u Q = 0
  · rw [h0, smul_zero]
    by_contra hne
    obtain ⟨x1, y1, hx1, hy1, -⟩ := PadicSections.G.LtL_T0_A.exists_coords_valueAtPlace_of_ne_zero (HPlace.push s Q) hxy hne
    have hdeg := (PadicSections.V.CBaseT_base K L hL).2.2.2.2.2.1 Q
    obtain ⟨x0, hx0⟩ := PadicSections.V.exists_value_of_deg_eq_one Q hdeg
      (valuation_le_one_of_push_of_fixed s Q hx (PadicSections.G.LtL_T0_A.val_mem _ hx1))
    obtain ⟨y0, hy0⟩ := PadicSections.V.exists_value_of_deg_eq_one Q hdeg
      (valuation_le_one_of_push_of_fixed s Q hy (PadicSections.G.LtL_T0_A.val_mem _ hy1))
    have he := PadicSections.G.LtL_T0_A.eqn_of_co hxy
    have hv1 : Val Q (y ^ 2) (y0 ^ 2) := PadicSections.G.LtL_T0_A.val_pow Q hy0 2
    have hv2 : Val Q (x * (x - 1) * (x - algebraMap K L (algebraMap κ K a)))
        (x0 * (x0 - 1) * (x0 - algebraMap κ K a)) :=
      PadicSections.G.LtL_T0_A.val_mul Q (PadicSections.G.LtL_T0_A.val_mul Q hx0
        (PadicSections.G.LtL_T0_A.val_sub Q hx0 (by simpa using PadicSections.G.LtL_T0_A.val_const Q (1 : K))))
        (PadicSections.G.LtL_T0_A.val_sub Q hx0 (PadicSections.G.LtL_T0_A.val_const Q _))
    rw [he] at hv1
    have he0 := PadicSections.G.LtL_T0_A.val_uniq Q hv1 hv2
    have hns := PadicSections.G.LtL_T0_A.legendre_nonsingular_of_equation hOk he0
    have := PadicSections.G.LtL_T0_A.vp_eq_of_val_coords Q hxy hx0 hy0 (⟨hns, rfl⟩ : HasAffineCoordinates₂ (WeierstrassCurve.Affine.Point.some x0 y0 hns) x0 y0)
    rw [this] at h0
    exact WeierstrassCurve.Affine.Point.some_ne_zero hns h0
  · obtain ⟨x0, y0, hx0, hy0, hP⟩ := PadicSections.G.LtL_T0_A.exists_coords_valueAtPlace_of_ne_zero Q hxy h0
    have hx' := val_push_of_fixed s (fun d => d ^ l ^ (2 * f)) hs Q hx hx0
    have hy' := val_push_of_fixed s (fun d => d ^ l ^ (2 * f)) hs Q hy hy0
    have hP' := PadicSections.G.LtL_TR_A.supersingular_coords_zsmul_pow_eq_frobenius_iterate hS f (vp _ u Q) x0 y0 hP
    rw [← hq, ← hq] at hP'
    exact PadicSections.G.LtL_T0_A.vp_eq_of_val_coords _ hxy hx' hy' hP'

theorem pu_push_eq_frobenius_smul (hE2 : E2) [IsAlgClosed K] (hL : IsFunField K L) {l : ℕ} {ε : ℤˣ} {a : κ} (hS : IsSupersingularParameter l ε a)
    (f : ℕ) (s : ConstantPreservingAut₃ K L) (hs : ∀ d, s.σ (algebraMap K L d) = algebraMap K L (d ^ l ^ (2 * f)))
    (u : PtL (algebraMap κ K a) L) (hu : HasCoordsIn₂ {z | s.σ z = z} u) (x : Pic K L) :
    pu _ u (Pic.push s x) = (((ε : ℤ) * l) ^ f) • pu _ u x := by
  have hOk : IsLegendreParameter (algebraMap κ K a) := PadicSections.G.LtL_T0_A.admissible_parameter_algebraMap hS.1
  have hPu := (hE2 K L _ hL hOk u).1
  induction x using QuotientAddGroup.induction_on with
  | H D =>
    let f1 : HDiv K L →+ Pt (algebraMap κ K a) :=
      (pu _ u).comp ((QuotientAddGroup.mk' (Prin K L)).comp (HDiv.push s))
    let f2 : HDiv K L →+ Pt (algebraMap κ K a) :=
      (((ε : ℤ) * l) ^ f) • (pu _ u).comp (QuotientAddGroup.mk' (Prin K L))
    have hf : f1 = f2 := by
      apply Finsupp.addHom_ext
      intro Q n
      rw [← Finsupp.smul_single_one Q n, map_zsmul, map_zsmul]
      congr 1
      simp only [f1, f2, AddMonoidHom.comp_apply, AddMonoidHom.smul_apply, QuotientAddGroup.mk'_apply]
      rw [show HDiv.push s (Finsupp.single Q 1) = Finsupp.single (HPlace.push s Q) 1 from
        Finsupp.mapDomain_single, hPu, hPu, vp_push_eq_frobenius_smul hL hS f s hs u hu Q]
    have := congrArg (fun g => g D) hf
    have e : Pic.push s (QuotientAddGroup.mk D) = QuotientAddGroup.mk (HDiv.push s D) := rfl
    rw [e]
    simpa [f1, f2] using this

end S2
end PadicSections.G.LocalCurveModels
