import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZero.Defs

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open scoped IntermediateField
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

open Polynomial
variable (k F)
def RiemannRochSpaceBounds : Prop := ∀ A : Dv k F, (∀ P : Place k F, dm k (LL (A + Finsupp.single P 1)) ≤ dm k (LL A) + 1) ∧
  (deg A < 0 → LL A = {0}) ∧ (deg A ≤ 1 → 2 ≤ dm k (LL A) → ∃ u : F, k⟮u⟯ = ⊤) ∧
  (1 ≤ deg A → deg A + 1 ≤ dm k (LL A) → ∃ u : F, k⟮u⟯ = ⊤)
def RegularOffInfinity : Set F := {e | ∀ V : Place k F, ¬ LiesOverInfty V → e ∈ V.1}
def IntegralClosureStrongApproximation : Prop :=
  (∀ e : F, e ∈ RegularOffInfinity k F ↔ ((algebraMap (RatFunc k) F).comp (algebraMap k[X] (RatFunc k))).IsIntegralElem e) ∧
  (∃ b : Module.Basis (Fin (Module.finrank (RatFunc k) F)) (RatFunc k) F, ∀ e : F, e ∈ RegularOffInfinity k F ↔
    ∀ i : Fin (Module.finrank (RatFunc k) F), ∃ q : k[X], b.repr e i = algebraMap k[X] (RatFunc k) q) ∧
  ∀ (S : Finset (Place k F)) (a : Place k F → F) (n : Place k F → ℤ), (∀ V ∈ S, ¬ LiesOverInfty V) →
    ∃ f : F, (∀ V ∈ S, f - a V ≠ 0 ∧ ord V (f - a V) = n V) ∧ ∀ V ∉ S, ¬ LiesOverInfty V → f ∈ V.1
def TraceLogDerivPrincipalParts : Prop := ∀ e f : F, f ≠ 0 →
  (∀ (α : k) (ev : Place k F → k),
    (∀ Q : Place k F, LiesOver Q (X - C α) → Q.1.valuation (e - algebraMap k F (ev Q)) < 1) →
    ¬ (X - C α) ∣ (Algebra.trace (RatFunc k) F (e * dx k F f / f) -
      RatFunc.C (∑ᶠ Q ∈ {Q : Place k F | LiesOver Q (X - C α)}, (ord Q f : k) * ev Q) /
        (RatFunc.X - RatFunc.C α)).denom) ∧
  ∀ m : ℕ, (∀ Q : Place k F, LiesOverInfty Q → e / algebraMap (RatFunc k) F RatFunc.X ^ m ∈ Q.1) →
    Algebra.trace (RatFunc k) F (e * dx k F f / f) = 0 ∨
      (Algebra.trace (RatFunc k) F (e * dx k F f / f)).intDegree ≤ (m : ℤ) - 1
def PoleDetectedByTrace : Prop := ∀ (g : F) (α : k), (∃ Q : Place k F, LiesOver Q (X - C α) ∧ formOrder₂ Q g < 0) ↔
  ∃ e ∈ RegularOffInfinity k F, (X - C α) ∣ (Algebra.trace (RatFunc k) F (e * g)).denom
variable {k F}
def IsExp (V : Place k F) (t : F) (j : V.1 →+* PowerSeries k) : Prop :=
  (∀ c : k, j ⟨algebraMap k F c, V.2.1 c⟩ = PowerSeries.C c) ∧ (∀ h : t ∈ V.1, j ⟨t, h⟩ = PowerSeries.X) ∧
    ∀ z : V.1, z ≠ 0 → (j z).order = ((ord V (z : F)).toNat : ℕ∞)
variable (k F)
def FirstAuxiliaryStatement : Prop := ∀ (V : Place k F) (t : F), IsUnif V t → ∃! j : V.1 →+* PowerSeries k, IsExp V t j
def StabilityStatement : Prop := ∀ (M : Type) [Field M] [Algebra F M] [IsGalois F M] [Algebra k M] [IsScalarTower k F M]
    (N : Set ℕ) (ε : ℕ → k) (O : ValuationSubring M) (V : Place k F) (t : F),
  (∀ E : IntermediateField F M, FiniteDimensional F E → IsGalois F E → ∀ d : ℕ, d ∣ Module.finrank F E → d ∈ N) →
  (∀ m ∈ N, IsPrimitiveRoot (ε m) m) → (∀ m n : ℕ, m ∈ N → m * n ∈ N → ε (m * n) ^ n = ε m) →
  O.comap (algebraMap F M) = V.1 → IsUnif V t →
  ∃ ν : M ≃ₐ[F] M, (∀ σ : M ≃ₐ[F] M, σ ∈ closure (Subgroup.zpowers ν : Set (M ≃ₐ[F] M)) ↔ ∀ z : M, z ∈ O ↔ σ z ∈ O) ∧
    ∀ (s : M) (m : ℕ), O.valuation s ^ m = O.valuation (algebraMap F M t) →
      O.valuation (ν s / s - algebraMap k M (ε m)) < 1
def PlaceStabiliserProP : Prop := ∀ (p : ℕ) [Fact p.Prime] (M : Type) [Field M] [Algebra F M] [IsGalois F M] [Algebra k M] [IsScalarTower k F M]
    (ε : ℕ → k) (O : ValuationSubring M) (V : Place k F) (t : F), AbsoluteGrothendieck.SecondMomentDistributions.ProP p (M ≃ₐ[F] M) →
  (∀ a : ℕ, IsPrimitiveRoot (ε a) (p ^ a) ∧ ε (a + 1) ^ p = ε a) → O.comap (algebraMap F M) = V.1 → IsUnif V t →
  ∃ ν : M ≃ₐ[F] M, (∀ σ : M ≃ₐ[F] M, σ ∈ closure (Subgroup.zpowers ν : Set (M ≃ₐ[F] M)) ↔ ∀ z : M, z ∈ O ↔ σ z ∈ O) ∧
    ∀ (s : M) (a : ℕ), O.valuation s ^ p ^ a = O.valuation (algebraMap F M t) →
      O.valuation (ν s / s - algebraMap k M (ε a)) < 1
def PadicExpansionConverges (p : ℕ) [Fact p.Prime] : Prop := ∀ (F : Type) [Field F] [Algebra (RatFunc (PadicAlgCl p)) F]
    [FiniteDimensional (RatFunc (PadicAlgCl p)) F] [Algebra (PadicAlgCl p) F]
    [IsScalarTower (PadicAlgCl p) (RatFunc (PadicAlgCl p)) F] (V : Place (PadicAlgCl p) F) (t : F)
    (j : V.1 →+* PowerSeries (PadicAlgCl p)), IsUnif V t → IsExp V t j → ∀ z : V.1,
  ∃ (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (ρ B : ℝ), FiniteDimensional ℚ_[p] K ∧ 0 < ρ ∧
    ∀ n : ℕ, PowerSeries.coeff n (j z) ∈ K ∧ ‖PowerSeries.coeff n (j z)‖ * ρ ^ n ≤ B

end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
