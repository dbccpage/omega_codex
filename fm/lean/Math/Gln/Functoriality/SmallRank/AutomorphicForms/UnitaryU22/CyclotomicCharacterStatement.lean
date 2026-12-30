import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.SiegelParabolic
open NumberField
open UnitaryLift (cP)
open AdelicSymplecticBasics (Pl)
noncomputable section
namespace ArithmeticGroupCohomology
def PsiEx2 : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : CharactersWithLocalConditions.Fld) [NumberField F] [IsCMField F] (E₁ : LocalLiftingRing.Cf l) (m : ℕ)
  (X : Finset (Pl F)), FiniteDimensional ℚ_[l] E₁ → MiddleDegreeVanishing.SplitsCompletelyIn F l → (∀ w ∈ X, w ∉ UnitaryTraceFormula.ovP F l) →
  (∀ u : (𝓞 F)ˣ, (∀ w ∈ X, (u : 𝓞 F) - 1 ∈ w.asIdeal) → ∃ y : (𝓞 F)ˣ, u = y ^ (l ^ m * (l - 1))) →
  ∃ E' : LocalLiftingRing.Cf l, E₁ ≤ E' ∧ FiniteDimensional ℚ_[l] E' ∧ ∀ (A : Type) [CommRing A] [Algebra (LocalLiftingRing.OE E') A], (l : A) ^ m = 0 →
    (∃ cyc : LocalGlobalTorsion.RC F A, (∀ a, ∃ o : LocalLiftingRing.OE E', (cyc.η a : A) = algebraMap _ _ o) ∧
      (∀ w ∉ UnitaryTraceFormula.ovP F l, cyc.Unr w ∧ ∀ ϖ, TameTaylorWilesSystems.Unif ϖ → (cyc.loc w ϖ.val : A) = LocalGlobalTorsion.qw w) ∧
      ∀ w ∈ UnitaryTraceFormula.ovP F l, ∀ y (n : ℤ), Valued.v y = 1 → CongruentIntModPow w m y n → (cyc.loc w y : A) * n = 1) ∧
    ∀ Js : Set (Pl F), Js ⊆ UnitaryTraceFormula.ovP F l → ∃ ψ : LocalGlobalTorsion.RC F A, (∀ a, ∃ o : LocalLiftingRing.OE E', (ψ.η a : A) = algebraMap _ _ o) ∧
      (∀ w ∉ X, w ∉ Js → ψ.Unr w) ∧ (∀ w ∈ X, ∀ y, Valued.v (y - 1) < 1 → ψ.loc w y = 1) ∧
      ∀ w ∈ Js, ∀ y (n : ℤ), Valued.v y = 1 → CongruentIntModPow w m y n → (ψ.loc w y : A) * n ^ 2 = 1
end ArithmeticGroupCohomology
