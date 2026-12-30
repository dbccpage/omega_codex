import Gln.AnabelianGeometry.ProPReciprocityLaw.BaseCases.Forms.Values
import Gln.AnabelianGeometry.ProPReciprocityLaw.BaseCases.Forms.Hecke

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Seeds

open Forms

theorem formsStep : FormsStep := fun R hR =>
  { holomorphic := fun _ _ hf => hf.mdifferentiable
    zero := fun _ => .zero
    const := fun _ => .const
    add := fun _ _ _ => .add
    mul := fun _ _ _ _ => .mul
    four := isFormOver_E₄ R
    six := isFormOver_E₆ R
    hecke := fun _ _ _ _ h0 hl hχ => isFormOver_slash hR (hasEntriesIn_of_isIntegralAway h0 hl hχ)
    levelOne := fun _ _ hf => mem_isobaric hR hf.hasFourierSeriesOver
    value := fun _ _ _ _ hf _ => value_mem hR hf
    derivative := fun _ _ _ hf h2 h4 h6 n => ((IsQuasimodular.form hf).iterate hR n).value_mem hR h2 h4 h6
    discriminant_dvd := fun _ _ h0 hl hχ =>
      exists_slash_discriminant_mul hR (hasEntriesIn_of_isIntegralAway h0 hl hχ) }

theorem stabilizerStep : StabilizerStep := by
  intro χ h a b
  obtain ⟨γ, ht⟩ := exists_mul_triangular χ
  have hχ := (hasEntriesIn_toRat γ⁻¹).mul <| hasEntriesIn_bot_of_triangular ht <| by
    rw [map_mul, SlashAction.slash_mul, slash_toRat, discriminant_slash, h]
  rw [map_inv, inv_mul_cancel_left] at hχ
  obtain ⟨m, hm⟩ := Subring.mem_bot.mp (hχ a b)
  exact ⟨m, by exact_mod_cast hm.symm⟩

end MainClauses.AnabelianReciprocity.ProP.Seeds
