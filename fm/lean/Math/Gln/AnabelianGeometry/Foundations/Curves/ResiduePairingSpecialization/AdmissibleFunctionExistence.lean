import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResiduePairingSpecialization.DivisibleDivisorPairing
import Gln.AnabelianGeometry.Foundations.Curves.RegularDifferentials.NonspecialPoints
import Gln.AnabelianGeometry.Foundations.Curves.ResidueTheorem.KaehlerFormDivisor

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem exists_admissible_function (hLeR : LocalEquationAuxiliaryC) {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω]
    [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) (s : Sp Ω) (u : ValuationSubring C.F)
    (rd : u →+* C.F) (rp : C.CurvePlace₂ → C.CurvePlace₂) (hs : s.IsSpecializationOver (k0 K k Ω)) (hR : C.IsCurveReductionAlong (k0 K k Ω) s u rd rp)
    (E : IntermediateField K Ω) (hE : k0 K k Ω ≤ E) (X : C.Dv) (hX : X ∈ RationallySpannedDivisors C E)
    (ξ : C.CurvePlace₂ →₀ C.F) :
    ∃ (f : C.F) (Df : C.Dv), f ≠ 0 ∧ B.IsDivOf Ω C.F f Df ∧
      ∀ x ∈ (X + Df - p • (0 : C.Dv)).support, rp x ∉ ξ.support := by
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  have hinf : Infinite (E ⊓ k0 K k Ω : IntermediateField K Ω) := by
    rw [inf_eq_right.2 hE]; exact RationalPointChoice.k0_infinite hU
  obtain ⟨γ, -, hγu, hγ⟩ := hLeR p K k Ω hp hU C hC s u rd rp hs hR E X hX ξ.support hinf
  have hγ0 : γ ≠ 0 := by
    rintro rfl; rw [Valuation.map_zero] at hγu; exact zero_ne_one hγu
  obtain ⟨D, hD⟩ := PadicSections.G.CapCntZ.div_exists hC.1 (inv_ne_zero hγ0)
  refine ⟨γ⁻¹, D, inv_ne_zero hγ0, hD, fun x hx hxξ => ?_⟩
  rw [Finsupp.mem_support_iff] at hx
  apply hx
  have ht := isUnif_chosen_uniformizer hC.1 x
  have h1 := hD x (un C x) ht
  rw [map_inv₀, hγ x hxξ (un C x) ht, ← zpow_neg] at h1
  have h2 : D x = -X x := by
    apply le_antisymm
    · exact (valuation_uniformizer_zpow_le_iff₂ ht _ _).1 h1.le
    · exact (valuation_uniformizer_zpow_le_iff₂ ht _ _).1 h1.ge
  simp [Finsupp.sub_apply, Finsupp.add_apply, h2]

end PadicSections.G.Mv
