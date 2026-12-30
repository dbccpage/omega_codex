import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.LogarithmicDifferentialPTorsion.RationalCoefficients

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace BasePointFreeDivisor

theorem divOf_mul' {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω} {f g : C.F} {D E : C.Dv}
    (hf : B.IsDivOf Ω C.F f D) (hg : B.IsDivOf Ω C.F g E) : B.IsDivOf Ω C.F (f * g) (D + E) := by
  intro V t ht
  rw [map_mul, hf V t ht, hg V t ht, Finsupp.add_apply, zpow_add₀ (B.Voc_unif_ne_zero V ht)]

theorem mem_riemannRochSpace_of_base_point_free {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (C : Cv K Ω)
    (hF : B.IsFunField Ω C.F) (A D₁ : C.Dv) {m : ℕ} (s : Fin m → C.F) (hs : ∀ ν, s ν ∈ B.LSp D₁)
    (hb : ∀ V : C.CurvePlace₂, ∃ ν, s ν ∉ B.LSp (D₁ - C.pnt V)) (x : C.F) (hx : ∀ ν, x * s ν ∈ B.LSp (D₁ + A)) :
    x ∈ B.LSp A := by
  by_cases hx0 : x = 0
  · rw [hx0]; exact zero_mem _
  have hdiv := (PadicSections.V.CBaseT_base Ω C.F hF).2.2.1
  obtain ⟨Dx, hDx⟩ := hdiv x hx0
  rw [mem_riemannRochSpace_iff_neg_le_div hF hDx]
  intro V
  obtain ⟨ν, hν⟩ := hb V
  have hs0 : s ν ≠ 0 := by rintro h0; rw [h0] at hν; exact hν (zero_mem _)
  obtain ⟨Ds, hDs⟩ := hdiv (s ν) hs0
  have h1 := (mem_riemannRochSpace_iff_neg_le_div hF hDs D₁).1 (hs ν)
  rw [mem_riemannRochSpace_iff_neg_le_div hF hDs] at hν
  push Not at hν
  obtain ⟨W, hW⟩ := hν
  have hWV : W = V := by
    by_contra hne
    have : C.pnt V W = 0 := by simp [Cv.pnt, Finsupp.single_apply, Ne.symm hne]
    have h2 := h1 W
    simp only [Finsupp.sub_apply, this, sub_zero] at hW
    exact absurd h2 (not_le.2 hW)
  subst hWV
  have hpV : C.pnt W W = 1 := by simp [Cv.pnt]
  simp only [Finsupp.sub_apply, hpV] at hW
  have hDsV : Ds W = -D₁ W := by have := h1 W; omega
  have h3 := (mem_riemannRochSpace_iff_neg_le_div hF (divOf_mul' hDx hDs) (D₁ + A)).1 (hx ν) W
  simp only [Finsupp.add_apply, hDsV] at h3
  omega

theorem umem (hCf : CurveWithFormSecondClause) (hDe2 : DerivationStatementTwo) (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω]
    [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    (C : Cv K Ω) (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) (M : ℤ) (Y 𝔞 : C.Dv) (γ : C.F) (hγ : γ ≠ 0)
    (hdiv : B.IsDivOf Ω C.F γ (p • 𝔞 - Y)) (s : C.F) (hs : s ∈ B.LSp (C.nInf (p * M) + Y)) :
    Δ.dr s - Δ.dl γ * s ∈ B.LSp (C.nInf (p * M) + Y + Δ.K₀) := by
  set E : C.Dv := C.nInf M + 𝔞
  have hq : s * γ⁻¹ ∈ B.LSp (p • E) := by
    rw [mem_riemannRochSpace_iff₄] at hs ⊢
    intro V t ht
    have hvt := B.Voc_unif_ne_zero V ht
    rw [map_mul, map_inv₀, hdiv V t ht]
    have h1 := hs V t ht
    have e : -((p • E) V) = -((C.nInf (p * M) + Y) V) + -((p • 𝔞 - Y) V) := by
      simp only [E, Cv.nInf, Finsupp.smul_apply, Finsupp.add_apply, Finsupp.sub_apply, nsmul_eq_mul,
        smul_eq_mul]
      push_cast; ring
    rw [e, zpow_add₀ hvt, ← zpow_neg]
    gcongr
  have hdq := deriv_mem_riemannRochSpace_add_canonical hCf hDe2 p K k Ω hp hU C hC Δ E _ hq
  have hmul : γ * Δ.dr (s * γ⁻¹) ∈ B.LSp (C.nInf (p * M) + Y + Δ.K₀) := by
    rw [mem_riemannRochSpace_iff₄] at hdq ⊢
    intro V t ht
    have hvt := B.Voc_unif_ne_zero V ht
    rw [map_mul, hdiv V t ht]
    have h1 := hdq V t ht
    have e : -((C.nInf (p * M) + Y + Δ.K₀) V) = (p • 𝔞 - Y) V + -((p • E + Δ.K₀) V) := by
      simp only [E, Cv.nInf, Finsupp.smul_apply, Finsupp.add_apply, Finsupp.sub_apply, nsmul_eq_mul,
        smul_eq_mul]
      push_cast; ring
    rw [e, zpow_add₀ hvt]
    gcongr
  have e2 : γ * Δ.dr (s * γ⁻¹) = Δ.dr s - Δ.dl γ * s := by
    rw [Derivation.leibniz, Derivation.leibniz_inv]
    simp only [CoordinateDerivation₂.dl, smul_eq_mul]
    field_simp
    ring
  rw [← e2]; exact hmul

end BasePointFreeDivisor

end PadicSections.G.Mv
