import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResiduePairingSpecialization.Statement
import Gln.AnabelianGeometry.Foundations.Curves.AdeleCorrespondence.PairingIndependence

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def PDivisibleDivisorPairsIntegrally : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ ξ : C.CurvePlace₂ →₀ C.F, IsRationalRepartition k C ξ →
  ∀ (s : Sp Ω) (u : ValuationSubring C.F) (rd : u →+* C.F) (rp : C.CurvePlace₂ → C.CurvePlace₂),
    s.IsSpecializationOver (k0 K k Ω) → C.IsCurveReductionAlong (k0 K k Ω) s u rd rp →
  ∀ (g : C.F) (G : C.Dv), g ≠ 0 → B.IsDivOf Ω C.F g G →
    (∀ x : C.CurvePlace₂, rp x ∈ ξ.support → ∃ m : ℤ, G x = (p : ℤ) * m) →
    Δ.pr ξ (Δ.dl g) ∈ s.w

theorem dlog_div {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω} (Δ : CoordinateDerivation₂ C)
    (f f' : C.F) (hf : f ≠ 0) (hf' : f' ≠ 0) : Δ.dl (f / f') = Δ.dl f - Δ.dl f' := by
  unfold CoordinateDerivation₂.dl
  have h1 : f = f / f' * f' := by field_simp
  have h2 := Δ.dr.leibniz (f / f') f'
  rw [← h1, smul_eq_mul, smul_eq_mul] at h2
  rw [h2]
  field_simp
  ring

theorem admissiblePairingsDifferIntegrally_of_pDivisibleDivisor (hc : PDivisibleDivisorPairsIntegrally) : AdmissiblePairingsDifferIntegrally := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ C' hC' P hP X ξ hX hξ s u rd rp hs hR f f' Df Df' Y Y'
    hf hf' hDf hDf' h1 h2
  rw [← adelePairing_sub_right hp hU hC Δ, ← dlog_div Δ f f' hf hf']
  refine hc p K k Ω hp hU C hC Δ ξ hξ s u rd rp hs hR (f / f') (Df - Df') (div_ne_zero hf hf')
    (fun V t ht => ?_) (fun x hx => ?_)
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
