import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondenceAdditivity.RationalDivisorsAdd

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def HasAdmissibleFunctions {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] (p : ℕ) (C : Cv K Ω) (X : C.Dv) (ξ : C.CurvePlace₂ →₀ C.F) :
    Prop :=
  ∀ (s : Sp Ω) (u : ValuationSubring C.F) (rd : u →+* C.F) (rp : C.CurvePlace₂ → C.CurvePlace₂),
    s.IsSpecializationOver (k0 K k Ω) → C.IsCurveReductionAlong (k0 K k Ω) s u rd rp →
    ∃ (f : C.F) (Df Y : C.Dv), f ≠ 0 ∧ B.IsDivOf Ω C.F f Df ∧
      ∀ x ∈ (X + Df - p • Y).support, rp x ∉ ξ.support

def PairingIndependentAdmissible : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ C' : Cv K Ω, C'.IsCurveModel → ∀ Δ' : CoordinateDerivation₂ C', ∀ P : C'.CurvePlace₂, C'.IsGenericPointOver (k0 K k Ω) P →
  ∀ (X : C.Dv) (ξ : C.CurvePlace₂ →₀ C.F) (ζ ζ' : C'.CurvePlace₂ →₀ C'.F), HasAdmissibleFunctions (k := k) p C X ξ →
    IsRationalRepartition k C ξ → PhR k p Δ Δ' P X ξ ζ → PhR k p Δ Δ' P X ξ ζ' →
    ∀ η : Δ'.FormsWithBoundedPoles 0, Δ'.pr ζ η = Δ'.pr ζ' η

theorem hasAdmissibleFunctions_of_gx (hLeR : LocalEquationAuxiliaryC) {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω]
    [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) {C C' : Cv K Ω} (hC : C.IsCurveModel) (P : C'.CurvePlace₂) (X : C.Dv) (hX : IsPointFieldDegreeZeroDivisor k C P X)
    (ξ : C.CurvePlace₂ →₀ C.F) : HasAdmissibleFunctions (k := k) p C X ξ := by
  intro s u rd rp hs hR
  have hE : k0 K k Ω ≤ C'.ptF (k0 K k Ω) P := fun a ha =>
    IntermediateField.subset_adjoin _ _ (Or.inl ha)
  obtain ⟨f, D, hf, hD, hsp⟩ := exists_admissible_function hLeR hp hU hC s u rd rp hs hR _ hE X hX.1 ξ
  exact ⟨f, D, 0, hf, hD, hsp⟩

theorem hasAdmissibleFunctions_add {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω]
    [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] {C : Cv K Ω}
    (X X' : C.Dv) (ξ : C.CurvePlace₂ →₀ C.F) (h : HasAdmissibleFunctions (k := k) p C X ξ)
    (h' : HasAdmissibleFunctions (k := k) p C X' ξ) : HasAdmissibleFunctions (k := k) p C (X + X') ξ := by
  intro s u rd rp hs hR
  obtain ⟨f₁, D₁, Y₁, hf₁, hD₁, hs₁⟩ := h s u rd rp hs hR
  obtain ⟨f₂, D₂, Y₂, hf₂, hD₂, hs₂⟩ := h' s u rd rp hs hR
  refine ⟨f₁ * f₂, D₁ + D₂, Y₁ + Y₂, mul_ne_zero hf₁ hf₂, fun V t ht => ?_, ?_⟩
  · rw [map_mul, hD₁ V t ht, hD₂ V t ht, Finsupp.add_apply, zpow_add₀ (B.Voc_unif_ne_zero V ht)]
  · intro x hx hxξ
    have e1 : (X + D₁ - p • Y₁) x = 0 := by
      by_contra h0; exact hs₁ x (Finsupp.mem_support_iff.2 h0) hxξ
    have e2 : (X' + D₂ - p • Y₂) x = 0 := by
      by_contra h0; exact hs₂ x (Finsupp.mem_support_iff.2 h0) hxξ
    apply Finsupp.mem_support_iff.1 hx
    simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_add,
      nsmul_eq_mul] at e1 e2 ⊢
    linarith

theorem pairingIndependentOfChoice_of_admissible (hLeR : LocalEquationAuxiliaryC) (h : PairingIndependentAdmissible) : PairingIndependentOfChoice := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ C' hC' Δ' P hP X ξ ζ ζ' hX hξ hζ hζ'
  exact h p K k Ω hp hU C hC Δ C' hC' Δ' P hP X ξ ζ ζ'
    (hasAdmissibleFunctions_of_gx hLeR hp hU hC P X hX ξ) hξ hζ hζ'

theorem pairing_dlog_sub_pairing_dlog_mem_of_admissible (hDe : DerivationStatementTwo) (hCa : CartierOperatorStatement) {p : ℕ} {K k Ω : Type} [Field K] [Field k]
    [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) (X : C.Dv) (ξ : C.CurvePlace₂ →₀ C.F)
    (hξ : IsRationalRepartition k C ξ) (s : Sp Ω) (u : ValuationSubring C.F) (rd : u →+* C.F) (rp : C.CurvePlace₂ → C.CurvePlace₂)
    (hs : s.IsSpecializationOver (k0 K k Ω)) (hR : C.IsCurveReductionAlong (k0 K k Ω) s u rd rp) (f f' : C.F) (Df Df' Y Y' : C.Dv)
    (hf : f ≠ 0) (hf' : f' ≠ 0) (hDf : B.IsDivOf Ω C.F f Df) (hDf' : B.IsDivOf Ω C.F f' Df')
    (h1 : ∀ x ∈ (X + Df - p • Y).support, rp x ∉ ξ.support)
    (h2 : ∀ x ∈ (X + Df' - p • Y').support, rp x ∉ ξ.support) :
    Δ.pr ξ (Δ.dl f) - Δ.pr ξ (Δ.dl f') ∈ s.w := by
  rw [← adelePairing_sub_right hp hU hC Δ, ← dlog_div Δ f f' hf hf']
  refine pDivisibleDivisorPairsIntegrally_of_cartierOperator hDe hCa p K k Ω hp hU C hC Δ ξ hξ s u rd rp hs hR (f / f') (Df - Df')
    (div_ne_zero hf hf') (fun V t ht => ?_) (fun x hx => ?_)
  · rw [map_div₀, hDf V t ht, hDf' V t ht, Finsupp.sub_apply,
      zpow_sub₀ (B.Voc_unif_ne_zero V ht)]
  · have e1 : (X + Df - p • Y) x = 0 := by
      by_contra h0; exact h1 x (Finsupp.mem_support_iff.2 h0) hx
    have e2 : (X + Df' - p • Y') x = 0 := by
      by_contra h0; exact h2 x (Finsupp.mem_support_iff.2 h0) hx
    simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul] at e1 e2
    refine ⟨Y x - Y' x, ?_⟩
    rw [Finsupp.sub_apply]
    linarith

end PadicSections.G.Mv
