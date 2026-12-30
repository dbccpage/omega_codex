import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.TraceStatements

namespace AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP
noncomputable section
variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (M : Type) [Field M]
  [Algebra (RatFunc k) M] [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]
variable {M} in
def Ind {r : ℕ} (f : Fin r → M) : Prop :=
  (∀ i : Fin r, f i ≠ 0) ∧ ∀ a : Fin r → ℕ, (∃ g : M, ∏ i : Fin r, f i ^ a i = g ^ p) → ∀ i : Fin r, p ∣ a i
def PicardGroupStatement : Prop := ∀ (r : ℕ) (f : Fin r → M), Ind p f →
  (∀ (i : Fin r) (V : Place k M), (p : ℤ) ∣ ord V (f i)) → r ≤ 2 * gen k M
def KummerStatement : Prop := ∀ (S : Finset (Place k M)) (r : ℕ) (f : Fin r → M), S.Nonempty → Ind p f →
  (∀ (i : Fin r) (V : Place k M), V ∉ S → (p : ℤ) ∣ ord V (f i)) → r + 1 ≤ 2 * gen k M + S.card
abbrev GaM : Type := AlgebraicClosure M ≃ₐ[M] AlgebraicClosure M
variable {k M} in
def FixesMaxProPUnramifiedOutside (S : Finset (Place k M)) (γ : GaM M) : Prop := ∀ N : Subgroup (GaM M), N.Normal → IsOpen (N : Set (GaM M)) →
  (∃ e : ℕ, N.index = p ^ e) → (∀ (V : Place k M) (O : ValuationSubring (AlgebraicClosure M)), V ∉ S →
    O.comap (algebraMap M (AlgebraicClosure M)) = V.1 → ∀ δ : GaM M, (∀ z : AlgebraicClosure M, z ∈ O ↔ δ z ∈ O) → δ ∈ N) → γ ∈ N
def QuotientBoundByGenus : Prop := ∀ (S : Finset (Place k M)) (m : ℕ) (F : Type) [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (b : Fin m → (⊤ : Subgroup F))
    (π : GaM M →* F), S.Nonempty → ProP p F → FreeSys p ⊤ m b → Continuous π → Function.Surjective π →
    (∀ γ : GaM M, FixesMaxProPUnramifiedOutside p S γ → π γ = 1) →
    m + 1 ≤ 2 * gen k M + S.card ∧ (2 * gen k M + S.card ≤ m + 1 → ∀ γ : GaM M, π γ = 1 → FixesMaxProPUnramifiedOutside p S γ)
end
end AbsoluteGrothendieck.ClassGroupPTorsion
