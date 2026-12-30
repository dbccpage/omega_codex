import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResidueTheorem.KaehlerFormDivisor
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldPlaces.PrincipalDegreeZero

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section
variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω]

theorem riemannRoch_and_deg_canonical (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) :
    (∀ X : C.Dv, (C.ℓ X : ℤ) - C.ℓ (Δ.K₀ - X) = B.HDiv.deg X + 1 - C.g) ∧
      B.HDiv.deg Δ.K₀ = 2 * (C.g : ℤ) - 2 := by
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  obtain ⟨Kc, ω, hω0, hF, hdeg, hRR⟩ := PadicSections.V.riemannRoch_form_divisor Ω C.F hC.1 C.g hC.2.1
  set g₀ := Δ.dr.liftKaehlerDifferential ω
  have hdiv : B.IsDivOf Ω C.F g₀ (Kc - Δ.K₀) := by
    intro V t ht
    obtain ⟨m, hm, hm2⟩ := valuation_kaehlerForm_value hC Δ Kc ω hF V t ht
    rw [hm, hm2, Finsupp.sub_apply]
  have hg0 : g₀ ≠ 0 := by
    intro h0
    have ht := isUnif_chosen_uniformizer hC.1 C.inf
    have := hdiv C.inf _ ht
    rw [h0, map_zero] at this
    exact zpow_ne_zero _ (B.Voc_unif_ne_zero C.inf ht) this.symm
  have hsh : ∀ X : C.Dv, C.ℓ (Δ.K₀ - X) = C.ℓ (Kc - X) := by
    intro X
    have := PadicSections.G.DivisorShiftDimension.finrank_shift g₀ hg0 (Kc - Δ.K₀) hdiv (Δ.K₀ - X)
    have e : Δ.K₀ - X + (Kc - Δ.K₀) = Kc - X := by abel
    rw [e] at this
    exact this.symm
  refine ⟨fun X => ?_, ?_⟩
  · rw [hsh X]; exact hRR X
  · have h0 : B.HDiv.deg (Kc - Δ.K₀) = 0 :=
      PadicSections.V.principal_degree_zero_of_riemannRoch PadicSections.V.CBaseT_base PadicSections.K.riemannRoch_algClosed Ω C.F hC.1 _ ⟨g₀, hg0, hdiv⟩
    have e := map_sub (B.degHom Ω C.F) Kc Δ.K₀
    change B.HDiv.deg (Kc - Δ.K₀) = B.HDiv.deg Kc - B.HDiv.deg Δ.K₀ at e
    omega

theorem canonicalDivisorDegreeDimension_holds : CanonicalDivisorDegreeDimension := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ
  obtain ⟨hRR, hdeg⟩ := riemannRoch_and_deg_canonical hU hC Δ
  refine ⟨hdeg, ?_⟩
  have h := hRR 0
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  have h0 : C.ℓ 0 = 1 := PadicSections.G.PrincipalDivisorDegreeZero₃.finrank_riemannRochSpace_zero₃ hC.1
  rw [h0, sub_zero] at h
  have hd : B.HDiv.deg (0 : C.Dv) = 0 := by simp [B.HDiv.deg]
  rw [hd] at h
  omega

end

end PadicSections.G.Mv
