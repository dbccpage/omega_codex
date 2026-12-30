import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.EquivariantJacobianMaps.InducedAutomorphism
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaPullbackSum.SumOfMorphisms
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.FamilyOfTwoForms.Main
import Gln.AnabelianGeometry.Foundations.Curves.CartierStableForms.NegativeMorphism

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem sub_const_of_common_pullbackClass (hSw0 : JacobianGaloisAuxiliaryD) (hKtd : Ktd) (hneg : ThetaPullbackAlongNeg) {p : ℕ} {k Ω : Type} [Field k]
    [Field Ω] [Algebra k Ω] (hp : p.Prime) (hU : IsUniversalDomain p k k Ω) {h : ℕ} {T : ThetaVarietyData k Ω} (hT : T.IsThetaVariety p k h)
    {C : Cv k Ω} (hC : C.IsCurveModel) {π₁ π₂ : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T} (h₁ : Mor k C T π₁) (h₂ : Mor k C T π₂)
    (hK : ∀ (a : T.M) (j : ℕ), (p + 1) ^ j • a ∈ T.Λ → ∃ D, HasThetaPullbackDatum C T π₁ a D ∧ HasThetaPullbackDatum C T π₂ a D) :
    ∀ V V' : C.CurvePlace₂, π₁ V - π₂ V = π₁ V' - π₂ V' := by
  have hneg2 : Mor k C T (-π₂) := by
    have := IntegerMultipleMorphism.morphism_zsmul hT (-1) h₂
    convert this using 1
    funext V; simp
  have hψ : Mor k C T (π₁ + -π₂) := MorphismAddition.mor_add hT h₁ hneg2
  have hp2 : ¬ p ∣ p + 1 := by
    intro hd
    have := (Nat.dvd_add_right (dvd_refl p)).mp hd
    exact hp.one_lt.ne' (Nat.dvd_one.mp this)
  have h2l : 2 ≤ p + 1 := by have := hp.two_le; omega
  have key := hSw0 p k k Ω hp hU h T hT C hC (π₁ + -π₂) hψ (p + 1) hp2 h2l ?_
  · intro V V'
    have := key V V'
    simpa [sub_eq_add_neg] using this
  · intro a j ha
    obtain ⟨D, hD₁, hD₂⟩ := hK a j ha
    have hD₂' := hneg p k k Ω hp hU C hC h T hT π₂ h₂ a D hD₂
    obtain ⟨e₁, c₁, hv₁⟩ := hD₁
    obtain ⟨e₂, c₂, hv₂⟩ := hD₂'
    obtain ⟨e₃, c₃, hv₃, -⟩ := hKtd p k k Ω hp hU C hC h T hT π₁ h₁ (-π₂) hneg2 a D (-D) e₁ e₂ c₁ c₂ hv₁ hv₂
    rw [add_neg_cancel] at hv₃
    exact ⟨e₃, c₃, hv₃⟩

end PadicSections.G.Mv
