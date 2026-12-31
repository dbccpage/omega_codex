import Mathlib

namespace AbsoluteGrothendieck.GaussFields.H0

open Polynomial

noncomputable section

def gaussLemmaMonicFactor : Prop :=
  ∀ (K : Type) [NormedField K] [IsUltrametricDist K] (F P : K[X]), F.Monic → P.Monic →
    (∀ i, ‖F.coeff i‖ ≤ 1) → P ∣ F →
    (∀ i, ‖P.coeff i‖ ≤ 1) ∧ ∃ G : K[X], G.Monic ∧ (∀ i, ‖G.coeff i‖ ≤ 1) ∧ F = P * G

def discriminantElementAllLevels : Prop :=
  ∀ (K₁ L : Type) [NormedField K₁] [IsUltrametricDist K₁] [Field L] [Algebra K₁ L] (x : L)
    (F : K₁[X]), F.Monic → (∀ i, ‖F.coeff i‖ ≤ 1) → aeval x F = 0 →
    ∃ G : K₁[X], (∀ i, ‖G.coeff i‖ ≤ 1) ∧
      aeval x (derivative F) = aeval x (derivative (minpoly K₁ x)) * aeval x G

end

end AbsoluteGrothendieck.GaussFields.H0
