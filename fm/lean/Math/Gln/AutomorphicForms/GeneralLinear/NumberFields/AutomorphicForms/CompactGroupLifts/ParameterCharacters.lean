import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.StepStatements
import Gln.GaussianModel.RankTwo.Automorphic.Covers.Characters
import Gln.GaussianModel.RankTwo.Automorphic.Covers.CharacterExtension

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Local
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Main.Top
open GeneralLinearForms.LanglandsGroupStatements.FunctorialLifts₂ (ps)

theorem s_tr : St_tr := fun K _ _ R Λ => by
  have par : ∀ d (ρ : Param Λ.H d) (γ : Sys K), (∀ᶠ v in cofinite, ∀ u, Λ.IsFrob v u → (ρ u).val.charpoly.roots = γ v) → ∃ φ, Tr Λ φ γ ∧ ∀ u, φ u = (ρ u).val.trace :=
    fun d ρ γ h => ⟨⟨fun u => (ρ u).val.trace, (continuous_subtype_val.comp ρ.continuous).matrix_trace⟩,
      ⟨⟨d, Automorphic.isChar_iff.2 ⟨ρ.toMonoidHom, ρ.continuous, fun _ => rfl⟩⟩, h.mono fun v h u hu j => by
        rw [← h u hu, FunctorialLifts₂.ps, uni_pow, ← map_pow]; rfl⟩, fun _ => rfl⟩
  refine ⟨⟨⟨1, by convert Automorphic.isChar_const (G := Λ.H) 1; simp⟩, .of_forall fun v u _ j => by simp [FunctorialLifts₂.ps, ch]⟩,
    fun φ ψ γ δ ⟨⟨_, a⟩, b⟩ ⟨⟨_, c⟩, d⟩ => ⟨⟨_, a.mul c⟩, (b.and d).mono fun v h u hu j => ?_⟩,
    fun φ γ ⟨⟨_, a⟩, b⟩ => ⟨⟨_, a.star⟩, b.mono fun v h u hu j => ?_⟩, par, fun e he => ?_⟩
  · exact (congrArg₂ (· * ·) (h.1 u hu j) (h.2 u hu j)).trans (FunctorialLifts₂.powerSum_tensor₅ ..).symm
  · rw [cj, FunctorialLifts₂.ps_conj, ← h u hu]; rfl
  · obtain ⟨d, ρ, hρ⟩ := Λ.absolute _ he
    have := (numberFieldPlaces_residueCard_holds K).2.1
    obtain ⟨v, ⟨g, hg⟩, e⟩ := (Λ.ex.and hρ).exists
    obtain rfl : d = 1 := by rw [← uni_card (ρ g), e g hg]; rfl
    obtain ⟨χ, h, t⟩ := par _ ρ _ hρ
    exact ⟨χ, h, by simp [t], fun u u' => by simp [t, trace, mul_apply]⟩

end GeneralLinearForms.Local
