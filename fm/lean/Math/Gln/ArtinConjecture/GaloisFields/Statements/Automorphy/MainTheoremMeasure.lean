import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.Automorphy.MainTheoremsDescent

set_option autoImplicit false

open ArtinGalois.Data
open DworkFamily.St (Rep)
noncomputable section
namespace ArtinGalois.BEx

def TheoremB0_2V : Prop := ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (κ : ℕ), 0 < κ → p ^ 2 - 1 ∣ κ →
  ∀ [NumberField.IsCMField d2.k], ∃ Tw : ArtinGalois.FieldTowers.Tower2 d2.k, Tw.N = p ∧ (∀ τ, Tw.l τ = stepWeights d3.b κ) ∧
    ∃ δ > (0 : ℝ), ∃ e0 : ℕ, ∀ e ≥ e0, δ * Tw.T e ^ ((Tw.N * (Tw.N + 1) : ℕ) / 4 : ℝ) ≤
      {t ∈ Tw.Floor e | ∃ f, Tw.Member e t f ∧ ∃ r : Rep p f.n,
        Linked d2.k d2.k' d3.ι d3.b κ d3.residualCharpoly d3.v0 d3.v1 f r}.ncard

end ArtinGalois.BEx
