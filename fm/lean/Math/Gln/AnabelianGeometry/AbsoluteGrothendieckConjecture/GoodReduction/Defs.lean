import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DivisorClasses.Defs

namespace AbsoluteGrothendieck.GoodReductionLogForms
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurvePicardCorrespondences
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord formOrder₂ deg Dv IsRiemannGenus LL WW gen)
noncomputable section

section Any
variable {k : Type} [Field k] {F : Type} [Field F] [Algebra k F]
def Val (Q : Place k F) (f : F) (c : k) : Prop := Q.1.valuation (f - algebraMap k F c) < 1
def Tay (Q : Place k F) (u f : F) (A : PowerSeries k) : Prop := ∀ N : ℕ,
  Q.1.valuation (f - Polynomial.aeval u (PowerSeries.trunc N A)) ≤ Q.1.valuation u ^ N
def Tr (σ : RingAut F) (Q Q' : Place k F) : Prop := Q'.1.comap (σ : F ≃+* F).toRingHom = Q.1
def IsEverywhereRegularForm (k : Type) [Field k] {F : Type} [Field F] [Algebra k F] (η : Ω[F⁄k]) : Prop :=
  ∀ (V : Place k F) (t h : F), IsUnif V t → η = h • KaehlerDifferential.D k F t → h ∈ V.1
def IsActionOnKaehlerDifferentials (k : Type) [Field k] {F : Type} [Field F] [Algebra k F] (σ : F → F) (T : Ω[F⁄k] →+ Ω[F⁄k]) : Prop :=
  ∀ h f : F, T (h • KaehlerDifferential.D k F f) = σ h • KaehlerDifferential.D k F (σ f)
def IsCar (q : ℕ) (k : Type) [Field k] {F : Type} [Field F] [Algebra k F] (C : Ω[F⁄k] →+ Ω[F⁄k]) : Prop :=
  (∀ (f : F) (η : Ω[F⁄k]), C (f ^ q • η) = f • C η) ∧ (∀ f : F, C (KaehlerDifferential.D k F f) = 0) ∧
    ∀ f : F, C (f ^ (q - 1) • KaehlerDifferential.D k F f) = KaehlerDifferential.D k F f
def Kap {X : Cv k} (n : ℕ) (τ : k ≃+* k) (σ : RingAut X.F) (x : J X) (P Q : Place k X.F) (ζ : k) : Prop :=
  ∃ (E : Dv k X.F) (f h : X.F) (c a b a' b' β : k), Rep x E ∧ IsDiv X f (-(n • E)) ∧
    σ f = algebraMap k X.F c * f * h ^ n ∧ Val P f a ∧ Val Q f b ∧ Val P h a' ∧ Val Q h b' ∧
    a ≠ 0 ∧ b ≠ 0 ∧ a' ≠ 0 ∧ b' ≠ 0 ∧ β ^ n = a / b ∧ τ β = ζ * β * (a' / b')
end Any

section Zero
variable {k : Type} [Field k] [CharZero k] {X : Cv k}
def fm (σ : RingAut X.F) (g : X.F) : X.F := σ g * dx k X.F (σ (algebraMap (RatFunc k) X.F RatFunc.X))
end Zero

section Ser
variable {k : Type} [NontriviallyNormedField k]
def ev (A : PowerSeries k) (a : k) : k := ∑' j : ℕ, PowerSeries.coeff j A * a ^ j
def ig (A : PowerSeries k) (a : k) : k := ∑' j : ℕ, PowerSeries.coeff j A * a ^ (j + 1) / ((j : k) + 1)
end Ser

section Good
variable {k : Type} [NontriviallyNormedField k] {κ : Type} [Field κ]
structure GoodReductionData₂ (X : Cv k) (Y : Cv κ) where
  O : ValuationSubring X.F
  r : O →+* Y.F
  red : Place k X.F → Place κ Y.F
  onto : Function.Surjective r
  nrm : ∀ c : k, algebraMap k X.F c ∈ O ↔ ‖c‖ ≤ 1
  cst : ∀ (c : k) (h : algebraMap k X.F c ∈ O), ∃ d : κ, r ⟨_, h⟩ = algebraMap κ Y.F d
  cst' : ∀ d : κ, ∃ (c : k) (h : algebraMap k X.F c ∈ O), r ⟨_, h⟩ = algebraMap κ Y.F d
  good : ∃ g : ℕ, IsRiemannGenus k X.F g ∧ IsRiemannGenus κ Y.F g
  div : ∀ (f : O) (D : Dv k X.F), r f ≠ 0 → IsDiv X (f : X.F) D → IsDiv Y (r f) (Finsupp.mapDomain red D)
variable {X : Cv k} {Y : Cv κ} (R : GoodReductionData₂ X Y)
def GoodReductionData₂.AbsLeConstant (c : k) (f : X.F) : Prop := ∃ o : R.O, f = algebraMap k X.F c * (o : X.F)
def GoodReductionData₂.Reg (P : Place κ Y.F) (f : X.F) : Prop := ∀ Q : Place k X.F, R.red Q = P → f ∈ Q.1
def GoodReductionData₂.IsDiscCoordinate (P : Place κ Y.F) (u : X.F) : Prop := (∃ h : u ∈ R.O, ord P (R.r ⟨u, h⟩) = 1) ∧ R.Reg P u
def GoodReductionData₂.Iso (τ : k ≃+* k) (σ : RingAut X.F) : Prop :=
  Semi (X := X) (Y := X) τ σ ∧ (∀ c : k, ‖τ c‖ = ‖c‖) ∧ ∀ f : X.F, σ f ∈ R.O ↔ f ∈ R.O
def GoodReductionData₂.Bar (σ : RingAut X.F) (s : RingAut Y.F) : Prop :=
  ∀ o o' : R.O, (o' : X.F) = σ (o : X.F) → R.r o' = s (R.r o)
variable [CharZero k]
def GoodReductionData₂.FLe (c : k) (g : X.F) : Prop := ∀ (P : Place κ Y.F) (u : X.F), R.IsDiscCoordinate P u → R.AbsLeConstant c (g / dx k X.F u)
def GoodReductionData₂.IsFormReduction (g : X.F) (η : Ω[Y.F⁄κ]) : Prop := ∀ (P : Place κ Y.F) (u : R.O), R.IsDiscCoordinate P (u : X.F) →
  ∃ o : R.O, (o : X.F) = g / dx k X.F (u : X.F) ∧ η = R.r o • KaehlerDifferential.D κ Y.F (R.r u)
variable (q : ℕ) [Fact q.Prime]
def GoodReductionData₂.IsDlogOfTateClass (φ : RationalTateModule q (J X)) (ω : X.F) : Prop := ω ∈ WW (0 : Dv k X.F) ∧
  ∀ (m : ℕ) (E : Dv k X.F) (f : X.F), Rep (φ.at ((q : ℚ_[q]) ^ m)⁻¹) E → IsDiv X f (-(q ^ m • E)) →
    R.FLe ((q : k) ^ m) (dx k X.F f / f - ω)
def GoodReductionData₂.IsTateModuleDlogMap [Algebra ℚ_[q] k] (al : RationalTateModule q (J X) →+ X.F) : Prop :=
  (∀ (c : ℚ_[q]) (φ : RationalTateModule q (J X)), al (c • φ) = algebraMap ℚ_[q] k c • al φ) ∧
    ∀ φ ∈ IntegralTateLattice q (J X), R.IsDlogOfTateClass q φ (al φ)
structure GoodReductionData₂.New (ι : Type) [Fintype ι] where
  s : ι → RingAut X.F
  sb : ι → RingAut Y.F
  ψ : ι → J X →+ J X
  c : ι → ℤ
  N : ℤ
  iso : ∀ i : ι, R.Iso (RingEquiv.refl k) (s i)
  bar : ∀ i : ι, R.Bar (s i) (sb i)
  pull : ∀ i : ι, IsPull (X := X) (Z := X) (s i : X.F ≃+* X.F).toRingHom (ψ i)
  cop : ¬ (q : ℤ) ∣ N
  sqJ : ∀ φ : RationalTateModule q (J X), ∑ i : ι, c i • RationalTateModuleMap q (ψ i) (∑ j : ι, c j • RationalTateModuleMap q (ψ j) φ) = N • ∑ j : ι, c j • RationalTateModuleMap q (ψ j) φ
  sqW : ∀ g ∈ WW (0 : Dv k X.F), ∑ i : ι, c i • fm (s i) (∑ j : ι, c j • fm (s j) g) = N • ∑ j : ι, c j • fm (s j) g
  regularExactDifferential : ∀ f : Y.F, IsEverywhereRegularForm κ (KaehlerDifferential.D κ Y.F f) →
    ∑ i : ι, c i • KaehlerDifferential.D κ Y.F (sb i f) = N • KaehlerDifferential.D κ Y.F f →
    KaehlerDifferential.D κ Y.F f = 0
variable {R q} {ι : Type} [Fintype ι] (U : R.New q ι)
def GoodReductionData₂.New.W : Submodule ℚ_[q] (RationalTateModule q (J X)) :=
  LinearMap.ker (∑ i : ι, U.c i • RationalTateModuleMap q (U.ψ i) - U.N • LinearMap.id)
def GoodReductionData₂.New.GoodReductionNewForms : Set X.F := {g | g ∈ WW (0 : Dv k X.F) ∧ ∑ i : ι, U.c i • fm (U.s i) g = U.N • g}
end Good

end
end AbsoluteGrothendieck.GoodReductionLogForms
