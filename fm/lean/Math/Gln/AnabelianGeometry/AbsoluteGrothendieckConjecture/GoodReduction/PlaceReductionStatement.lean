import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GoodReduction.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.RiemannInequality.Main

namespace AbsoluteGrothendieck.ReductionOfPlaces
open AbsoluteGrothendieck.ResiduesAndForms.C.Res Polynomial
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv IsRiemannGenus LL dm)
open AbsoluteGrothendieck.ClassGroupPTorsion.C (poleDivisor₇)
open AbsoluteGrothendieck.CurvePicardCorrespondences (Cv RankOneReductionValuation J IsDiv IsReductionOfDivisorClasses)
open AbsoluteGrothendieck.GoodReductionLogForms (Val)
noncomputable section

section Defs
variable {k : Type} [Field k] {κ : Type} [Field κ]
structure ReductionValuationRing (X : Cv k) (Y : Cv κ) where
  O : ValuationSubring X.F
  r : O →+* Y.F
  onto : Function.Surjective r
  cst : ∀ (c : k) (h : algebraMap k X.F c ∈ O), ∃ d : κ, r ⟨_, h⟩ = algebraMap κ Y.F d
  cst' : ∀ d : κ, ∃ (c : k) (h : algebraMap k X.F c ∈ O), r ⟨_, h⟩ = algebraMap κ Y.F d
variable {X : Cv k} {Y : Cv κ}
def ReductionValuationRing.of (R : RankOneReductionValuation X Y) : ReductionValuationRing X Y := ⟨R.O, R.r, R.onto, R.cst, R.cst'⟩
variable (R : ReductionValuationRing X Y)
def ReductionValuationRing.Good (_ : ReductionValuationRing X Y) : Prop := ∃ g : ℕ, IsRiemannGenus k X.F g ∧ IsRiemannGenus κ Y.F g
def ReductionValuationRing.Reg : Prop :=
  (∃ h : algebraMap (RatFunc k) X.F RatFunc.X ∈ R.O, R.r ⟨_, h⟩ = algebraMap (RatFunc κ) Y.F RatFunc.X) ∧
    Module.finrank (RatFunc κ) Y.F = Module.finrank (RatFunc k) X.F
def ReductionValuationRing.Red (red : Place k X.F → Place κ Y.F) : Prop :=
  ∀ (f : R.O) (D : Dv k X.F), R.r f ≠ 0 → IsDiv X (f : X.F) D → IsDiv Y (R.r f) (Finsupp.mapDomain red D)
def ReductionValuationRing.ValueReducesToValue (Q : Place k X.F) (P : Place κ Y.F) (φ : R.O) : Prop :=
  ∃ (c : k) (h : algebraMap k X.F c ∈ R.O) (d : κ), R.r ⟨_, h⟩ = algebraMap κ Y.F d ∧ Val Q (φ : X.F) c ∧
    Val P (R.r φ) d
def Fn (k : Type) [Field k] {F : Type} [Field F] [Algebra k F] (s φ : F) : Prop :=
  ∀ Q : Place k F, s ∈ Q.1 → φ ∈ Q.1
variable [IsAlgClosed k] [IsAlgClosed κ]
def ReductionValuationRing.KeepsDegree (s : R.O) : Prop := Transcendental κ (R.r s) ∧ deg (poleDivisor₇ κ (R.r s)) = deg (poleDivisor₇ k (s : X.F))
def ReductionValuationRing.Loc (red : Place k X.F → Place κ Y.F) (P : Place κ Y.F) : Prop := ∃ s : X.F,
  (∀ φ : R.O, Fn k s (φ : X.F) → R.r φ ∈ P.1) ∧
  (∀ Q : Place k X.F, red Q = P → s ∈ Q.1 ∧ ∀ φ : R.O, Fn k s (φ : X.F) → R.ValueReducesToValue Q P φ) ∧
  (∀ Q : Place k X.F, red Q ≠ P → s ∈ Q.1 → ∃ φ : R.O, Fn k s (φ : X.F) ∧ R.r φ ≠ 0 ∧ ord P (R.r φ) = 0 ∧
    1 ≤ ord Q (φ : X.F)) ∧
  ∃ u : R.O, Fn k s (u : X.F) ∧ ord P (R.r u) = 1 ∧ deg (poleDivisor₇ κ (R.r u)) = deg (poleDivisor₇ k (u : X.F))
end Defs

section Cuts
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {κ : Type} [Field κ] [IsAlgClosed κ] {X : Cv k} {Y : Cv κ}
  (R : ReductionValuationRing X Y)
def Crd_Cut : Prop := (∀ o : R.O, R.r o ≠ 0 → (o : X.F)⁻¹ ∈ R.O) ∧
  ∀ (ι : Type) (b : ι → R.O), LinearIndependent κ (fun i : ι => R.r (b i)) →
    LinearIndependent k (fun i : ι => (b i : X.F)) ∧ ∀ (t : Finset ι) (x : ι → k),
      ∑ i ∈ t, x i • (b i : X.F) ∈ R.O → ∀ i ∈ t, algebraMap k X.F (x i) ∈ R.O
def ExistsBasisWithReducedBasis : Prop := ∀ s : R.O, R.KeepsDegree s → ∃ (N : ℕ) (u : Fin N → R.O),
  LinearIndependent κ (fun p : ℕ × Fin N => R.r (s ^ p.1 * u p.2)) ∧
  ∀ f : X.F, ∃ (d : k[X]) (h : aeval (s : X.F) d ∈ R.O) (q : Fin N → k[X]), R.r ⟨_, h⟩ ≠ 0 ∧
    aeval (s : X.F) d * f = ∑ i : Fin N, aeval (s : X.F) (q i) * (u i : X.F)
def ExistsOrthonormalBasis : Prop := ∀ W : Submodule k X.F, FiniteDimensional k W → ∃ b : Fin (Module.finrank k W) → R.O,
  LinearIndependent κ (fun i : Fin (Module.finrank k W) => R.r (b i)) ∧
  Submodule.span k (Set.range fun i : Fin (Module.finrank k W) => (b i : X.F)) = W
def On_Cut : Prop := ∀ s : R.O, R.KeepsDegree s → ExistsOrthonormalBasis R
def Int_Cut : Prop := ∀ s φ : R.O, R.KeepsDegree s → Fn k (s : X.F) (φ : X.F) → Fn κ (R.r s) (R.r φ) ∧
  ∀ (Q : Place k X.F) (a c : k), algebraMap k X.F a ∈ R.O → Val Q (s : X.F) a → Val Q (φ : X.F) c →
    algebraMap k X.F c ∈ R.O
def Onto_Cut : Prop := ∀ s : R.O, R.Good → R.KeepsDegree s →
  (∃ h : (s : X.F)⁻¹ ∈ R.O, R.KeepsDegree ⟨_, h⟩) ∧
  (∀ (n : ℕ) (o : R.O), (o : X.F) ∈ LL (n • poleDivisor₇ k (s : X.F)) → R.r o ∈ LL (n • poleDivisor₇ κ (R.r s))) ∧
  ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ y ∈ LL (n • poleDivisor₇ κ (R.r s)),
    ∃ o : R.O, (o : X.F) ∈ LL (n • poleDivisor₇ k (s : X.F)) ∧ R.r o = y
def IntegralPlaceHasReduction : Prop := ∀ (s : R.O) (Q : Place k X.F) (a : k), R.Good → R.KeepsDegree s → algebraMap k X.F a ∈ R.O →
  Val Q (s : X.F) a → ∃ P : Place κ Y.F, ∀ φ : R.O, Fn k (s : X.F) (φ : X.F) → R.ValueReducesToValue Q P φ
def Loc_Cut : Prop := ∀ s : R.O, R.Good → R.KeepsDegree s → ∃ red : Place k X.F → Place κ Y.F, ∀ P : Place κ Y.F, R.Loc red P
def Fin_Cut : Prop := ∀ red : Place k X.F → Place κ Y.F, (∀ P : Place κ Y.F, R.Loc red P) → R.Red red ∧
  ∀ (Q : Place k X.F) (φ : R.O), (∀ Q' : Place k X.F, red Q' = red Q → (φ : X.F) ∈ Q'.1) → R.ValueReducesToValue Q (red Q) φ
end Cuts

def PlacesDivisorsReduce : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (κ : Type) [Field κ] [IsAlgClosed κ]
    (X : Cv k) (Y : Cv κ) (R : ReductionValuationRing X Y), R.Good → R.Reg →
  ExistsOrthonormalBasis R ∧ ∃ (red : Place k X.F → Place κ Y.F) (ρ : J X →+ J Y), R.Red red ∧ IsReductionOfDivisorClasses red ρ ∧ Function.Surjective red ∧
    Function.Surjective ρ ∧
    (∀ (Q : Place k X.F) (φ : R.O), (∀ Q' : Place k X.F, red Q' = red Q → (φ : X.F) ∈ Q'.1) → R.ValueReducesToValue Q (red Q) φ) ∧
    ∀ D : Dv k X.F, (∀ o : R.O, (o : X.F) ∈ LL D → R.r o ∈ LL (Finsupp.mapDomain red D)) ∧
      dm k (LL D) ≤ dm κ (LL (Finsupp.mapDomain red D)) ∧
      (dm κ (LL (Finsupp.mapDomain red D)) ≤ dm k (LL D) →
        ∀ y ∈ LL (Finsupp.mapDomain red D), ∃ o : R.O, (o : X.F) ∈ LL D ∧ R.r o = y)
def RankOneReduction : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (p : ℕ) [Fact p.Prime] (X : Cv k)
    (Y : Cv (ClassGroupPTorsion.Fb p)) (R : RankOneReductionValuation X Y), R.Good → R.Reg →
  ∃ (red : Place k X.F → Place (ClassGroupPTorsion.Fb p) Y.F) (ρ : J X →+ J Y), R.Red red ∧ IsReductionOfDivisorClasses red ρ

end
end AbsoluteGrothendieck.ReductionOfPlaces
