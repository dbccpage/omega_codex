import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.RegularDifferentials.SubspaceAvoidance

noncomputable section

open Classical

namespace PadicSections.G.Mv.PointDivisorDegreeEll

open PadicSections.G.ThetaVarieties PadicSections.B PadicSections.G.Mv.SubspaceAvoidance

section
variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω] {C : Cv K Ω}

theorem deg_pointDivisor (hU : IsUniversalDomain p K k Ω) (hC : C.IsCurveModel) (V : C.CurvePlace₂) : HDiv.deg (C.pnt V) = 1 := by
  rw [PadicSections.G.Mv.divisor_deg_eq_sum_of_support_subset hU hC (C.pnt V) {V} (by
    intro W hW
    rw [Finset.mem_singleton]
    by_contra h
    rw [Finsupp.mem_support_iff, pointDivisor_apply, if_neg (Ne.symm h)] at hW
    exact hW rfl)]
  simp [pointDivisor_apply]

theorem deg_nInf (hU : IsUniversalDomain p K k Ω) (hC : C.IsCurveModel) (N : ℤ) : HDiv.deg (C.nInf N) = N := by
  rw [PadicSections.G.Mv.divisor_deg_eq_sum_of_support_subset hU hC (C.nInf N) {C.inf} (by
    intro W hW
    rw [Finset.mem_singleton]
    by_contra h
    rw [Finsupp.mem_support_iff] at hW
    apply hW
    unfold Cv.nInf
    rw [Finsupp.smul_apply, Finsupp.single_apply, if_neg (Ne.symm h), smul_zero])]
  simp [Cv.nInf]

theorem deg_add (D D' : C.Dv) : HDiv.deg (D + D') = HDiv.deg D + HDiv.deg D' := by
  have e := map_add (B.degHom Ω C.F) D D'
  exact e

theorem deg_sub (D D' : C.Dv) : HDiv.deg (D - D') = HDiv.deg D - HDiv.deg D' := by
  have e := map_sub (B.degHom Ω C.F) D D'
  exact e

theorem deg_sum (hU : IsUniversalDomain p K k Ω) (hC : C.IsCurveModel) {n : ℕ} (E : Fin n → C.CurvePlace₂) :
    HDiv.deg (∑ i, C.pnt (E i)) = n := by
  have e := map_sum (B.degHom Ω C.F) (fun i => C.pnt (E i)) Finset.univ
  change HDiv.deg (∑ i, C.pnt (E i)) = ∑ i, HDiv.deg (C.pnt (E i)) at e
  rw [e]
  simp [deg_pointDivisor hU hC]

theorem ell_zero_of_neg (hC : C.IsCurveModel) {D : C.Dv} (hD : HDiv.deg D < 0) : C.ℓ D = 0 := by
  unfold Cv.ℓ
  rw [PadicSections.G.PrincipalDivisorDegreeZero₃.riemannRochSpace_eq_bot_of_deg_neg₄ hC.1 D hD]
  exact finrank_bot Ω C.F

theorem ell_K (hU : IsUniversalDomain p K k Ω) (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) : C.ℓ Δ.K₀ = C.g := by
  obtain ⟨hRR, -⟩ := PadicSections.G.Mv.riemannRoch_and_deg_canonical hU hC Δ
  have h := hRR 0
  have h0 : C.ℓ 0 = 1 := PadicSections.G.PrincipalDivisorDegreeZero₃.finrank_riemannRochSpace_zero₃ hC.1
  rw [h0, sub_zero] at h
  have hd : HDiv.deg (0 : C.Dv) = 0 := by simp [HDiv.deg]
  rw [hd] at h
  omega

end

end PadicSections.G.Mv.PointDivisorDegreeEll
