import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.PlaceDivisors
import Gln.AnabelianGeometry.Foundations.Curves.SupportRationality.NegativeDegree
import Gln.AnabelianGeometry.Foundations.Curves.CoefficientDeterminant.Main

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

def KeyReductionAlongFramePair {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω) (s : Sp Ω)
    (rp : C.CurvePlace₂ → C.CurvePlace₂) (Ψ Φ₁ : C.Frm) (Q : C.Dv → Ωˣ) : Prop :=
  ∀ (dΨ : C.Dv → Ω) (Z : C.Dv) (h : C.F), Z.deg = (C.g : ℤ) → Cv.IsLeadingCoeffRepresentative Ψ dΨ Z h → h ≠ 0 →
    ∃ μ : Ω, μ ≠ 0 ∧ ∃ h' : C.F, h' ≠ 0 ∧ h' ∈ B.LSp (Finsupp.mapDomain rp Z) ∧
      ∀ x : C.CurvePlace₂, s.SpecializesTo₂ (μ * (dΨ (Z - C.pnt x) / (Q (Z - C.pnt x) : Ω)))
        (Cv.sg Φ₁ (Finsupp.mapDomain rp Z) (rp x) *
          C.cf (rp x) (Φ₁.t (rp x)) (Finsupp.mapDomain rp Z (rp x)) h')

def KeyFramesAndQuadraticFactor : Prop := PlaceDivisorTowerClause → PlaceDivisorNinthStatement → PlaceDivisorFourthStatement → Qb → ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (Φ : C.Frm) (s : Sp Ω) (u : ValuationSubring C.F) (rd : u →+* C.F) (rp : C.CurvePlace₂ → C.CurvePlace₂),
    s.IsSpecializationOver (k0 K k Ω) → C.IsCurveReductionAlong (k0 K k Ω) s u rd rp →
    ∃ (Ψ Φ₁ : C.Frm) (Q : C.Dv → Ωˣ), Ψ.D₀ = Φ.D₀ ∧ Φ₁.D₀ = Φ.D₀ ∧ IsQuadraticUnitsFunction Q ∧ Q Φ.D₀ = 1 ∧
      KeyReductionAlongFramePair C s rp Ψ Φ₁ Q

def ThetaReductionAllDivisors : Prop := PlaceDivisorSeventhStatement → Cnn → PlaceDivisorSecondStatement → PlaceDivisorTowerClause → PlaceDivisorSixthStatement → ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (Φ Ψ Φ₁ : C.Frm) (Q : C.Dv → Ωˣ) (s : Sp Ω) (u : ValuationSubring C.F) (rd : u →+* C.F)
    (rp : C.CurvePlace₂ → C.CurvePlace₂) (dΨ dB : C.Dv → Ω), C.IsRationalFrame (k0 K k Ω) Φ → s.IsSpecializationOver (k0 K k Ω) →
    C.IsCurveReductionAlong (k0 K k Ω) s u rd rp → Ψ.D₀ = Φ.D₀ → Φ₁.D₀ = Φ.D₀ → Q Φ.D₀ = 1 →
    KeyReductionAlongFramePair C s rp Ψ Φ₁ Q → Cv.IsThetaDeterminant Ψ dΨ → Cv.IsThetaDeterminant Φ₁ dB →
    ∀ D : C.Dv, D.deg = (C.g : ℤ) - 1 →
      s.SpecializesTo₂ (dΨ D / (Q D : Ω)) (dB (Finsupp.mapDomain rp D))

theorem qd_mul₂ {M Ω : Type} [AddCommGroup M] [Field Ω] {Q Q' : M → Ωˣ}
    (h : IsQuadraticUnitsFunction Q) (h' : IsQuadraticUnitsFunction Q') : IsQuadraticUnitsFunction (fun x => Q x * Q' x) := by
  intro x a b c
  dsimp only
  have e := h x a b c
  have e' := h' x a b c
  calc Q (x + a + b + c) * Q' (x + a + b + c) * (Q (x + a) * Q' (x + a)) *
        (Q (x + b) * Q' (x + b)) * (Q (x + c) * Q' (x + c))
      = (Q (x + a + b + c) * Q (x + a) * Q (x + b) * Q (x + c)) *
        (Q' (x + a + b + c) * Q' (x + a) * Q' (x + b) * Q' (x + c)) := by ac_rfl
    _ = (Q (x + a + b) * Q (x + a + c) * Q (x + b + c) * Q x) *
        (Q' (x + a + b) * Q' (x + a + c) * Q' (x + b + c) * Q' x) := by rw [e, e']
    _ = _ := by ac_rfl

theorem qd_inv₂ {M Ω : Type} [AddCommGroup M] [Field Ω] {Q : M → Ωˣ}
    (h : IsQuadraticUnitsFunction Q) : IsQuadraticUnitsFunction (fun x => (Q x)⁻¹) := by
  intro x a b c
  have e := h x a b c
  simp only [← mul_inv]
  rw [e]

theorem deg_mapDomain_divisor {Ω F : Type} [Field Ω] [IsAlgClosed Ω] [Field F] [Algebra Ω F]
    (hF : B.IsFunField Ω F) (rp : B.HPlace Ω F → B.HPlace Ω F) (D : B.HDiv Ω F) :
    B.HDiv.deg (Finsupp.mapDomain rp D) = D.deg := by
  rw [DivisorDegreeRank.divisor_deg_eq_sum_coeff hF, DivisorDegreeRank.divisor_deg_eq_sum_coeff hF]
  exact Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)

theorem thetaSpecialization_of_clauses (hK : KeyFramesAndQuadraticFactor) (hM : ThetaReductionAllDivisors) (hCf : CurveWithFormSecondClause) (hGn : PlaceDivisorTowerClause)
    (hCr : PlaceDivisorNinthStatement) (hLd : PlaceDivisorFourthStatement) (hQb : Qb) (hJa : CurveWithFormFirstStatement) (hJh : PlaceDivisorSeventhStatement) (completionFactA : Cnn) (hPv : PlaceDivisorSecondStatement) (hAv : PlaceDivisorSixthStatement) :
    J7c := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Φ d s u rd rp hFr hTh hOv hRj
  have : IsAlgClosed Ω := hU.2.2.1
  obtain ⟨Ψ, Φ₁, Q, hΨ, hΦ₁, hQ, hQ1, hKey⟩ :=
    hK hGn hCr hLd hQb p K k Ω hp hU C hC Φ s u rd rp hOv hRj
  obtain ⟨dΨ, hdΨ, -⟩ := j0_of hCf p K k Ω hp hU C hC Ψ
  obtain ⟨dB, hdB, -⟩ := j0_of hCf p K k Ω hp hU C hC Φ₁
  obtain ⟨Q₁, hQ₁, e₁⟩ := hJa p K k Ω hp hU C hC Φ Ψ d dΨ hTh hdΨ
  obtain ⟨Q₂, hQ₂, e₂⟩ := hJa p K k Ω hp hU C hC Φ Φ₁ d dB hTh hdB
  have hmain := hM hJh completionFactA hPv hGn hAv p K k Ω hp hU C hC Φ Ψ Φ₁ Q s u rd rp dΨ dB hFr hOv hRj
    hΨ hΦ₁ hQ1 hKey hdΨ hdB
  refine ⟨fun D => Q D * (Q₁ D)⁻¹, fun D => (Q₂ D)⁻¹, qd_mul₂ hQ (qd_inv₂ hQ₁),
    qd_inv₂ hQ₂, fun D hD => ?_⟩
  have hdeg : B.HDiv.deg (Finsupp.mapDomain rp D) = (C.g : ℤ) - 1 := by
    rw [deg_mapDomain_divisor hC.1]; exact hD
  have h1 := hmain D hD
  rw [e₁ D hD, e₂ _ hdeg] at h1
  have q1 : ((Q₁ D : Ωˣ) : Ω) ≠ 0 := Units.ne_zero _
  have q2 : ((Q₂ (Finsupp.mapDomain rp D) : Ωˣ) : Ω) ≠ 0 := Units.ne_zero _
  have q0 : ((Q D : Ωˣ) : Ω) ≠ 0 := Units.ne_zero _
  convert h1 using 1
  · simp only [Units.val_mul, Units.val_inv_eq_inv_val]
    field_simp
  · simp only [Units.val_inv_eq_inv_val]
    field_simp

end PadicSections.G.ThetaVarieties
