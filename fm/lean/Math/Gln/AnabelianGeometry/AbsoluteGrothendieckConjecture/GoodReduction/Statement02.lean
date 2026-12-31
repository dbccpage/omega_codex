import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DivisorClasses.PicardStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.CharacteristicZero.SpecialisedField

namespace AbsoluteGrothendieck.ReductionOfPlaces
open AbsoluteGrothendieck.ResiduesAndForms.C.Res Polynomial Filter
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord IsRiemannGenus gen)
open AbsoluteGrothendieck.ClassGroupPTorsion (Fb Ind pcO subringSpecialization pcF pcGood pcK)
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CurvePicardCorrespondences (Cv RankOneReductionValuation)
open scoped IntermediateField
noncomputable section

def Low (l : ℕ) (k : Type) [Field k] (M : Type) [Field M] [Algebra (RatFunc k) M] [Algebra k M] : Prop :=
  ∃ f : Fin (2 * gen k M) → M, Ind l f ∧ ∀ (i : Fin (2 * gen k M)) (V : Place k M), (l : ℤ) ∣ ord V (f i)
def DivisibleOrderFunctionsLeContinuum : Prop := ∀ (l : ℕ) [Fact l.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (X : Cv k),
  Cardinal.mk k ≤ Cardinal.continuum → Low l k X.F

structure Res {k : Type} [Field k] {L : Type} [Field L] (A : ValuationSubring k) (φ : A.toSubring →+* L) : Prop where
  onto : Function.Surjective φ
  unit : ∀ c : A.toSubring, φ c ≠ 0 → (c : k)⁻¹ ∈ A
  rk : ∀ c d : k, c ≠ 0 → c⁻¹ ∉ A → ∃ n : ℕ, c ^ n * d ∈ A
def Val_Cut : Prop := ∀ (k : Type) [Field k] [NumberField k] (T : Finset (Kb k)), ∃ S : Finset ℕ,
  ∀ (p : ℕ) [Fact p.Prime] (j : Kb k →+* Qb p), ∃ (A : ValuationSubring (Kb k)) (φ : A.toSubring →+* Fb p),
    Res A φ ∧ (∀ c : Kb k, c ∈ A ↔ ‖j c‖ ≤ 1) ∧ (p ∉ S → ∀ c ∈ T, c ∈ A)
def Ext {k : Type} [Field k] {Ω : Type} [Field Ω] [Algebra (RatFunc k) Ω] {l : ℕ} [Fact l.Prime] (A : Subring k)
    (φ : A →+* Fb l) (S : Subring Ω) (Φ : S →+* pcO l) : Prop :=
  (∀ (q : A[X]), ∃ h : algebraMap (RatFunc k) Ω (algebraMap k[X] (RatFunc k) (q.map A.subtype)) ∈ S,
    Φ ⟨_, h⟩ = algebraMap (RatFunc (Fb l)) (pcO l) (algebraMap (Fb l)[X] (RatFunc (Fb l)) (q.map φ))) ∧
  ∀ u : S, Φ u ≠ 0 → (u : Ω)⁻¹ ∈ S
def Spec_Cut : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (Ω : Type) [Field Ω]
    [Algebra (RatFunc k) Ω] [Algebra.IsAlgebraic (RatFunc k) Ω] (U : Set (subringSpecialization Ω)), U ∈ pcF Ω k →
  ∃ T : Finset k, ∀ A : Subring k, (∀ c ∈ T, c ∈ A) → ∀ (l : ℕ) [hl : Fact l.Prime] (φ : A →+* Fb l),
    ∃ (S : Subring Ω) (Φ : S →+* pcO l), Ext A φ S Φ ∧ (⟨l, hl, S, Φ⟩ : subringSpecialization Ω) ∈ U
def Gen_Cut : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (X : Cv k) (θ : X.F),
  (RatFunc k)⟮θ⟯ = ⊤ → Low 2 k X.F → ∀ᶠ s : subringSpecialization (AlgebraicClosure X.F) in pcF (AlgebraicClosure X.F) k,
    Module.finrank (RatFunc (Fb s.l)) (pcK θ s) = Module.finrank (RatFunc k) X.F ∧
      IsRiemannGenus (Fb s.l) (pcK θ s) (gen k X.F)
def cvK {k : Type} [Field k] {X : Cv k} (θ : X.F) (s : subringSpecialization (AlgebraicClosure X.F)) : Cv (Fb s.l) := { F := pcK θ s }
def Ring_Cut : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (X : Cv k) (θ : X.F)
    (s : subringSpecialization (AlgebraicClosure X.F)) (A : ValuationSubring k) (φ : A.toSubring →+* Fb s.l),
  (RatFunc k)⟮θ⟯ = ⊤ → Res A φ → Ext A.toSubring φ s.S s.Φ →
  pcGood k s (algebraMap X.F (AlgebraicClosure X.F) θ) → ∃ R : RankOneReductionValuation X (cvK θ s),
    (∃ h : algebraMap (RatFunc k) X.F RatFunc.X ∈ R.O, R.r ⟨_, h⟩ =
      algebraMap (RatFunc (Fb s.l)) (cvK θ s).F RatFunc.X) ∧
    ∀ c : k, algebraMap k X.F c ∈ R.O ↔ c ∈ A

end
end AbsoluteGrothendieck.ReductionOfPlaces
