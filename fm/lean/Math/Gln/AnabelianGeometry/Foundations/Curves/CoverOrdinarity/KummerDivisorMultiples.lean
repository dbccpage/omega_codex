import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part05
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.FamilyOfTwoForms.Main

noncomputable section
open Classical
namespace PadicSections.G.Mv
open PadicSections.G.ThetaVarieties

theorem hasThetaPullbackDatum_succ_nsmul (hKtd : Ktd) {p : ℕ} {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    (hp : p.Prime) (hU : IsUniversalDomain p k k Ω) {C : Cv k Ω} (hC : C.IsCurveModel) {h : ℕ} {T : ThetaVarietyData k Ω}
    (hT : T.IsThetaVariety p k h) {π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T} (hM : Mor k C T π) {a : T.M} {D : C.Dv}
    (hK : HasThetaPullbackDatum C T π a D) : ∀ m : ℕ, HasThetaPullbackDatum C T (fun V => (((m + 1 : ℕ)) : ℤ) • π V) a ((m + 1) • D) := by
  intro m
  induction m with
  | zero =>
    have e : (fun V => (((0 + 1 : ℕ)) : ℤ) • π V) = π := by funext V; simp
    rw [e, zero_add, one_smul]; exact hK
  | succ m ih =>
    obtain ⟨e₁, c₁, h₁⟩ := ih
    obtain ⟨e₀, c₀, h₀⟩ := hK
    have hM1 := IntegerMultipleMorphism.morphism_zsmul hT ((m + 1 : ℕ) : ℤ) hM
    obtain ⟨e'', c'', h'', -⟩ := hKtd p k k Ω hp hU C hC h T hT _ hM1 π hM a _ D e₁ e₀ c₁ c₀ h₁ h₀
    have e : (fun V => (((m + 1 + 1 : ℕ)) : ℤ) • π V) = (fun V => (((m + 1 : ℕ)) : ℤ) • π V) + π := by
      funext V; simp [add_smul]
    rw [e, succ_nsmul]
    exact ⟨e'', c'', h''⟩

end PadicSections.G.Mv
