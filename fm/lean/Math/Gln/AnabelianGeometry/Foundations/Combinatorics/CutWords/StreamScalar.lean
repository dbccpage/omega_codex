import Mathlib
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.WordOperators.TraceRotation
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.WordOperators.RankOneCoefficient
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.WordOperators.SandwichUnit

noncomputable section

namespace PadicSections
namespace G
namespace StreamMu

open KummerReductionSourceData TruncatedWittModel

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {X : Src K} {om : TeichmullerMapData X.k p}
  {W0 : Subring (PadicAlgCl p)}

theorem stream_mu (hW : WRing X om W0) (Mv : Model W0 (p : W0) (SiV X)) (hAx : Mv.IsNonemptyWordModel)
    (hTg : TgtV Mv) (k : ℕ)
    (ev exponentialPolynomialValue gv : Mv.L (k + 1) →ₗ[PowerQuotientRing W0 (p : W0) (k + 1)] Mv.L (k + 1))
    (hev : ev * ev = ev) (hepv : exponentialPolynomialValue * ev = exponentialPolynomialValue)
    (bv : Module.Basis (Fin 1) (PowerQuotientRing W0 (p : W0) (k + 1)) (LinearMap.range ev))
    (Ej wepj A1 Bk B1 x1 x2 f1w fj : List (SiV X))
    (hEjS : ∀ a ∈ Ej, a ∈ BackgroundLetterSet X) (hx1S : ∀ a ∈ x1, a ∈ BackgroundLetterSet X) (hx2S : ∀ a ∈ x2, a ∈ BackgroundLetterSet X)
    (hfjS : ∀ a ∈ fj, a ∈ BackgroundLetterSet X) (hf1S : ∀ a ∈ f1w, a ∈ BackgroundLetterSet X) (hwordNeNil : f1w ≠ [])
    (hevw : ∀ y : Mv.L (k + 1), (ev y : Mv.A (k + 1)) = Mv.ModelWordOperator (k + 1) Ej y)
    (hepw : ∀ y : Mv.L (k + 1), (exponentialPolynomialValue y : Mv.A (k + 1)) = Mv.ModelWordOperator (k + 1) wepj y)
    (hgv : ∀ y : Mv.L (k + 1), (gv y : Mv.A (k + 1)) =
      Mv.ModelWordOperator (k + 1) Ej (Mv.ModelWordOperator (k + 1) B1 (Mv.ModelWordOperator (k + 1) Bk (Mv.ModelWordOperator (k + 1) A1 (exponentialPolynomialValue y)))))
    (tj s1 z s2 : W0)
    (hwj : ∀ x ∈ Mv.L (k + 1), Mv.ModelWordOperator (k + 1) wepj x =
      (Ideal.Quotient.mk (Ideal.span {(p : W0) ^ (k + 1)}) tj : PowerQuotientRing W0 (p : W0) (k + 1)) • Mv.ModelWordOperator (k + 1) fj x)
    (hA1 : ∀ x ∈ Mv.L (k + 1), Mv.ModelWordOperator (k + 1) A1 x =
      (Ideal.Quotient.mk (Ideal.span {(p : W0) ^ (k + 1)}) s1 : PowerQuotientRing W0 (p : W0) (k + 1)) • Mv.ModelWordOperator (k + 1) x1 x)
    (hBk : ∀ x ∈ Mv.L (k + 1), Mv.ModelWordOperator (k + 1) Bk x =
      (Ideal.Quotient.mk (Ideal.span {(p : W0) ^ (k + 1)}) z : PowerQuotientRing W0 (p : W0) (k + 1)) • Mv.ModelWordOperator (k + 1) f1w x)
    (hB1 : ∀ x ∈ Mv.L (k + 1), Mv.ModelWordOperator (k + 1) B1 x =
      (Ideal.Quotient.mk (Ideal.span {(p : W0) ^ (k + 1)}) s2 : PowerQuotientRing W0 (p : W0) (k + 1)) • Mv.ModelWordOperator (k + 1) x2 x)
    (hF1 : ∀ κ, 1 ≤ κ → κ ≤ k + 1 → ∃ v ∈ Mv.L κ,
      ∃ φ : Mv.A κ →ₗ[PowerQuotientRing W0 (p : W0) κ] PowerQuotientRing W0 (p : W0) κ,
        φ v = 1 ∧ ∀ x ∈ Mv.L κ, Mv.ModelWordOperator κ f1w x = φ x • v)
    (hFj : ∃ v ∈ Mv.L (k + 1), ∃ φ : Mv.A (k + 1) →ₗ[PowerQuotientRing W0 (p : W0) (k + 1)] PowerQuotientRing W0 (p : W0) (k + 1),
        φ v = 1 ∧ ∀ x ∈ Mv.L (k + 1), Mv.ModelWordOperator (k + 1) fj x = φ x • v) :
    ∃ lam : W0, IsUnit lam ∧ ∀ x : Mv.L (k + 1),
      ev (gv (ev x)) =
        (Ideal.Quotient.mk (Ideal.span {(p : W0) ^ (k + 1)}) (tj * s1 * z * s2 * lam) :
          PowerQuotientRing W0 (p : W0) (k + 1)) • ev x := by
  have hAx' := hAx
  obtain ⟨hfr, hT, -, -, -, -⟩ := hAx'
  haveI : Module.Free (PowerQuotientRing W0 (p : W0) (k + 1)) (Mv.L (k + 1)) := (hfr (k + 1)).1
  haveI : Module.Finite (PowerQuotientRing W0 (p : W0) (k + 1)) (Mv.L (k + 1)) := (hfr (k + 1)).2.1
  obtain ⟨v', hv'L, φ', hφ'v, hFjw⟩ := hFj
  have hx'S : ∀ a ∈ x2 ++ Ej ++ fj ++ x1, a ∈ BackgroundLetterSet X := by
    intro a ha
    simp only [List.mem_append] at ha
    rcases ha with ((h | h) | h) | h
    exacts [hx2S a h, hEjS a h, hfjS a h, hx1S a h]
  obtain ⟨lam, hlu, v, hvL, φ, hφv, hF, hlam⟩ :=
    LambdaUnit.lam_unit hW Mv hAx hTg k f1w hwordNeNil hf1S hF1 (x2 ++ Ej ++ fj ++ x1) hx'S
  have tw := fun (u : List (SiV X)) (y : Mv.A (k + 1)) (hy : y ∈ Mv.L (k + 1)) =>
    TracePowerCommute.tw_L Mv hT (k + 1) u y hy
  set w : Mv.A (k + 1) := Mv.ModelWordOperator (k + 1) Ej (Mv.ModelWordOperator (k + 1) x2 v) with hw
  have hwL : w ∈ Mv.L (k + 1) := tw _ _ (tw _ _ hvL)
  have hprod : φ (Mv.ModelWordOperator (k + 1) x1 v') * φ' w = (Ideal.Quotient.mk (Ideal.span {(p : W0) ^ (k + 1)})) lam := by
    rw [← hlam]
    simp only [TracePowerCommute.tw_append, Module.End.mul_apply]
    rw [hFjw _ hwL, map_smul, map_smul, smul_eq_mul, mul_comm]
  set C : PowerQuotientRing W0 (p : W0) (k + 1) := (Ideal.Quotient.mk (Ideal.span {(p : W0) ^ (k + 1)})) tj * (Ideal.Quotient.mk (Ideal.span {(p : W0) ^ (k + 1)})) s1 * (Ideal.Quotient.mk (Ideal.span {(p : W0) ^ (k + 1)})) z * (Ideal.Quotient.mk (Ideal.span {(p : W0) ^ (k + 1)})) s2 * φ (Mv.ModelWordOperator (k + 1) x1 v') with hC
  have hgvy : ∀ y : Mv.L (k + 1), (gv y : Mv.A (k + 1)) = (C * φ' (y : Mv.A (k + 1))) • w := by
    intro y
    rw [hgv y, hepw y, hwj _ y.2, hFjw _ y.2]
    simp only [map_smul]
    rw [hA1 _ hv'L]
    simp only [map_smul]
    rw [hBk _ (tw _ _ hv'L)]
    simp only [map_smul]
    rw [hF _ (tw _ _ hv'L)]
    simp only [map_smul]
    rw [hB1 _ hvL]
    simp only [map_smul, smul_smul]
    rw [hw]
    congr 1
    rw [hC]
    ring
  set ψ : Mv.L (k + 1) →ₗ[PowerQuotientRing W0 (p : W0) (k + 1)] PowerQuotientRing W0 (p : W0) (k + 1) :=
    C • (φ' ∘ₗ (Mv.L (k + 1)).subtype) with hψ
  have hgvψ : gv = ψ.smulRight ⟨w, hwL⟩ := by
    ext y
    simp only [LinearMap.smulRight_apply, hψ, LinearMap.smul_apply, LinearMap.comp_apply,
      Submodule.subtype_apply, Submodule.coe_smul, smul_eq_mul]
    exact hgvy y
  have htr1 : LinearMap.trace _ _ gv = (Ideal.Quotient.mk (Ideal.span {(p : W0) ^ (k + 1)})) (tj * s1 * z * s2 * lam) := by
    rw [hgvψ, LinearMap.trace_smulRight]
    simp only [hψ, LinearMap.smul_apply, LinearMap.comp_apply, Submodule.subtype_apply, smul_eq_mul,
      hC, map_mul]
    calc _ = (Ideal.Quotient.mk (Ideal.span {(p : W0) ^ (k + 1)})) tj * (Ideal.Quotient.mk (Ideal.span {(p : W0) ^ (k + 1)})) s1 * (Ideal.Quotient.mk (Ideal.span {(p : W0) ^ (k + 1)})) z * (Ideal.Quotient.mk (Ideal.span {(p : W0) ^ (k + 1)})) s2 *
          (φ (Mv.ModelWordOperator (k + 1) x1 v') * φ' w) := by ring
      _ = _ := by rw [hprod]
  have hevb0 : ev (bv 0 : Mv.L (k + 1)) = (bv 0 : Mv.L (k + 1)) := by
    obtain ⟨y, hy⟩ := (bv 0).2
    rw [← hy, ← Module.End.mul_apply, hev]
  have hψb0 : PsiRankOne.psi ev bv (bv 0 : Mv.L (k + 1)) = 1 := by
    have : ev.rangeRestrict (bv 0 : Mv.L (k + 1)) = bv 0 := Subtype.ext hevb0
    simp [PsiRankOne.psi, this]
  obtain ⟨b0, hb0⟩ : ∃ b0 : Mv.L (k + 1), (bv 0 : Mv.L (k + 1)) = b0 := ⟨_, rfl⟩
  have hrk : ∀ y, ev y = PsiRankOne.psi ev bv y • b0 := fun y => by rw [← hb0]; exact PsiRankOne.rk1 ev bv y
  have hψb : PsiRankOne.psi ev bv b0 = 1 := by rw [← hb0]; exact hψb0
  have hEjid : ∀ z ∈ Mv.L (k + 1), Mv.ModelWordOperator (k + 1) Ej (Mv.ModelWordOperator (k + 1) Ej z) = Mv.ModelWordOperator (k + 1) Ej z := by
    intro z hz
    have h1 := hevw ⟨z, hz⟩
    calc Mv.ModelWordOperator (k + 1) Ej (Mv.ModelWordOperator (k + 1) Ej z) = Mv.ModelWordOperator (k + 1) Ej ((ev ⟨z, hz⟩ : Mv.L (k + 1))) := by
          rw [h1]
      _ = ((ev (ev ⟨z, hz⟩) : Mv.L (k + 1)) : Mv.A (k + 1)) := (hevw _).symm
      _ = ((ev ⟨z, hz⟩ : Mv.L (k + 1)) : Mv.A (k + 1)) := by rw [← Module.End.mul_apply, hev]
      _ = _ := h1
  have hevgv : ∀ y, ev (gv y) = gv y := by
    intro y
    apply Subtype.ext
    rw [hevw, hgvy, map_smul]
    congr 1
    rw [hw, hEjid _ (tw _ _ hvL)]
  have hgvev : ∀ y, gv (ev y) = gv y := by
    intro y
    apply Subtype.ext
    rw [hgv, hgv, ← Module.End.mul_apply exponentialPolynomialValue ev, hepv]
  obtain ⟨s0, hs0⟩ : ∃ s0, PsiRankOne.psi ev bv (gv b0) = s0 := ⟨_, rfl⟩
  have hgb : gv b0 = s0 • b0 := by rw [← hs0]; exact (hevgv b0).symm.trans (hrk (gv b0))
  have hgy : ∀ y, gv y = PsiRankOne.psi ev bv y • gv b0 := fun y => by rw [← hgvev y, hrk y, map_smul]
  have hgvr : gv = (s0 • PsiRankOne.psi ev bv).smulRight b0 := by
    refine LinearMap.ext fun y => ?_
    show gv y = (s0 * PsiRankOne.psi ev bv y) • b0
    calc gv y = PsiRankOne.psi ev bv y • gv b0 := hgy y
      _ = PsiRankOne.psi ev bv y • (s0 • b0) := congrArg (fun q => PsiRankOne.psi ev bv y • q) hgb
      _ = _ := by rw [smul_smul, mul_comm]
  have htr2 : LinearMap.trace _ _ gv = s0 := by
    rw [hgvr, LinearMap.trace_smulRight, LinearMap.smul_apply, hψb, smul_eq_mul, mul_one]
  refine ⟨lam, hlu, fun x => ?_⟩
  have e1 : (Ideal.Quotient.mk (Ideal.span {(p : W0) ^ (k + 1)}) (tj * s1 * z * s2 * lam) :
      PowerQuotientRing W0 (p : W0) (k + 1)) = s0 := htr1.symm.trans htr2
  rw [e1]
  calc ev (gv (ev x)) = gv x := by rw [hevgv, hgvev]
    _ = PsiRankOne.psi ev bv x • (s0 • b0) := (hgy x).trans (congrArg (fun q => PsiRankOne.psi ev bv x • q) hgb)
    _ = s0 • (PsiRankOne.psi ev bv x • b0) := smul_comm _ _ _
    _ = s0 • ev x := congrArg (fun q => s0 • q) (hrk x).symm

end StreamMu
end G
end PadicSections
