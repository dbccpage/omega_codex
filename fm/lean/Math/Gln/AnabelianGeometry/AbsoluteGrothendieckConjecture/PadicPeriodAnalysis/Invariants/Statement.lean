import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Statements.Invariants

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants

noncomputable section

open MvPowerSeries AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

def FrobeniusPowerBinomialBound : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ ε : ℝ, 0 ≤ ε → ε < 1 → ∀ b : ℝ, ∃ e : ℕ, ∀ k : ℕ, 1 ≤ k → k ≤ p ^ e →
    (p : ℝ) ^ (-(padicValNat p ((p ^ e).choose k) : ℝ)) * ε ^ k ≤ (p : ℝ) ^ (-b)

def almostInvariantPowerScaling {S : W4Base p Cp G} (D : LeafData S) (H : Subgroup G) : Prop :=
  ∀ ε : ℝ, ε < 1 → ∀ b : ℝ, ∃ e : ℕ, ∀ (κ : Cp), κ ≠ 0 → ‖κ‖ ≤ 1 → ∀ (f f0 : S.integralPowerSeries),
    (f : MvPowerSeries (Fin S.g) Cp) = C κ * (f0 : MvPowerSeries (Fin S.g) Cp) →
    (∀ σ ∈ H, ∀ I, ‖coeff I ((D.actR σ f : MvPowerSeries (Fin S.g) Cp) -
        (f : MvPowerSeries (Fin S.g) Cp))‖ ≤ ε * ‖κ‖) →
    ∃ c : Cp, (p : ℝ)⁻¹ < ‖c‖ ∧ ‖c‖ ≤ 1 ∧ ∃ g : S.integralPowerSeries,
      (g : MvPowerSeries (Fin S.g) Cp) = C c * (f0 : MvPowerSeries (Fin S.g) Cp) ^ (p ^ e) ∧
      ∀ σ ∈ H, ∀ I, ‖coeff I ((D.actR σ g : MvPowerSeries (Fin S.g) Cp) -
        (g : MvPowerSeries (Fin S.g) Cp))‖ ≤ (p : ℝ) ^ (-b)

def supNormProperties {S : W4Base p Cp G} (D : LeafData S) : Prop :=
  W4Norm S → ∀ n : ℕ, D.n0 ≤ n →
    (∀ x ∈ S.A n ⊤, ∀ y ∈ S.A n ⊤, S.snorm (x + y) ≤ max (S.snorm x) (S.snorm y)) ∧
    (∀ x ∈ S.A n ⊤, ∀ m : ℕ, S.snorm (x ^ m) = S.snorm x ^ m) ∧
    (∀ x ∈ S.A n ⊤, ∀ c : Cp, S.snorm (S.mono 0 (C c) * x) = ‖c‖ * S.snorm x) ∧
    (∀ x ∈ S.A n ⊤, ∀ σ : G, S.snorm (D.actA σ x) = S.snorm x) ∧
    (∀ (s : Finset (padicRationalSpace p S.h)) (f : padicRationalSpace p S.h → S.PS), (∀ a ∈ s, f a ∈ S.PolydiscTateAlgebra ⊤) →
      ∀ M : ℝ, 0 ≤ M → (∀ a ∈ s, S.gauss (f a) ≤ M) → S.snorm (∑ a ∈ s, S.mono a (f a)) ≤ M) ∧
    (∀ x ∈ S.A n ⊤, ∀ σ : G, D.actA σ x ∈ S.A n ⊤)

def KummerSupNormMultiplicative (S : W4Base p Cp G) : Prop :=
  W4Norm S → ∀ F : Subfield Cp, IsClosed (F : Set Cp) → S.F' ≤ F →
    ∀ n : ℕ, S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h)) →
    (∀ x ∈ S.A n F, ∀ y ∈ S.A n F, S.snorm (x * y) = S.snorm x * S.snorm y) ∧
    (∀ k ∈ S.PolydiscTateAlgebra F, S.snorm (S.mono 0 k) = S.gauss k) ∧
    (∀ x ∈ S.A n F, S.snorm x = 0 → x = 0)

def almostInvariantDescent {S : W4Base p Cp G} (D : LeafData S) : Prop :=
  W4Norm S → S.taAreMonomialVariables → ∀ H : Subgroup G, IsOpen (H : Set G) →
    ∀ n : ℕ, D.n0 ≤ n → ∀ x ∈ S.A n ⊤, S.snorm x ≤ 1 → ∀ δ : ℝ, 0 ≤ δ →
    (∀ σ ∈ H, S.snorm (D.actA σ x - x) ≤ δ) → ∀ η : ℝ, 0 < η →
    ∃ k ∈ S.PolydiscTateAlgebra (S.fix H), k ≠ 0 ∧ ∃ u ∈ S.A n (S.fix H),
      S.snorm (S.mono 0 k * x - u) ≤ S.gauss k * max ((p : ℝ) ^ 2 * δ) η

def invariantComponentsBound {S : W4Base p Cp G} (D : LeafData S) : Prop :=
  W4Norm S → S.taAreMonomialVariables → ∀ H : Subgroup G, IsOpen (H : Set G) →
    ∃ m2 : ℕ, D.n0 ≤ m2 ∧ ∃ CF : ℝ, ∃ b0 : ℝ, ∀ b : ℝ, b0 ≤ b →
    ∀ n : ℕ, m2 ≤ n → ∀ x ∈ S.A n ⊤, S.snorm x ≤ 1 →
    (∀ σ ∈ H, S.snorm (D.actA σ x - x) ≤ (p : ℝ) ^ (-b)) →
    ∃ k ∈ S.PolydiscTateAlgebra (S.fix H), k ≠ 0 ∧ ∃ u3 ∈ S.A m2 ⊤,
      S.snorm (S.mono 0 k * x - u3) ≤ (p : ℝ) ^ (-2 : ℝ) * S.gauss k ∧
      S.snorm u3 ≤ CF * S.gauss k

def taylorSeriesLimitBound {S : W4Base p Cp G} (D : LeafData S) : Prop :=
  W4Norm S → KummerSupNormMultiplicative S → supNormProperties D → ∀ (e : ℕ) (c : Cp), (p : ℝ)⁻¹ < ‖c‖ → ‖c‖ ≤ 1 → ∀ (f0 g : S.integralPowerSeries),
    (g : MvPowerSeries (Fin S.g) Cp) = C c * (f0 : MvPowerSeries (Fin S.g) Cp) ^ (p ^ e) →
    ∀ (m2 : ℕ), D.n0 ≤ m2 → ∀ (CF : ℝ) (N1 : ℕ),
    (∀ n (hn : D.n0 ≤ n), N1 ≤ n → ∃ k ∈ S.PolydiscTateAlgebra ⊤, k ≠ 0 ∧ ∃ u3 ∈ S.A m2 ⊤,
      S.snorm (S.mono 0 k * (D.j n hn g : S.Ainf) - u3) ≤ (p : ℝ) ^ (-2 : ℝ) * S.gauss k ∧
      S.snorm u3 ≤ CF * S.gauss k) →
    ∀ I : Fin S.g →₀ ℕ, I ≠ 0 →
      ‖coeff I (f0 : MvPowerSeries (Fin S.g) Cp)‖ ^ (p ^ e) ≤ (p : ℝ)⁻¹

def fixedFieldFinite (S : W4Base p Cp G) : Prop :=
  ∀ H : Subgroup G, IsOpen (H : Set G) →
    IsClosed (S.fix H : Set Cp) ∧ S.F' ≤ S.fix H ∧ S.finOverF' (S.fix H)

def algebraicCoeffDensity (S : W4Base p Cp G) : Prop :=
  fixedFieldFinite S → ∀ H : Subgroup G, IsOpen (H : Set G) → ∀ n : ℕ, ∀ x ∈ S.A n ⊤, ∀ η : ℝ, 0 < η →
    ∃ L : IntermediateField S.F' Cp, FiniteDimensional S.F' L ∧ IsGalois S.F' L ∧
    S.fix H ≤ L.toSubfield ∧
    ∃ (s : Finset (padicRationalSpace p S.h)) (f g : padicRationalSpace p S.h → S.PS),
      (∀ a ∈ s, a ∈ S.lat n ∧ f a ∈ S.PolydiscTateAlgebra ⊤ ∧ g a ∈ S.PolydiscTateAlgebra L.toSubfield ∧
         (∃ P : MvPolynomial (Fin S.g) Cp, (P : MvPowerSeries (Fin S.g) Cp) = g a) ∧
         S.gauss (f a - g a) ≤ η ∧ S.gauss (g a) ≤ S.gauss (f a)) ∧
      x = ∑ a ∈ s, S.mono a (f a) ∧
      S.qnorm (x - ∑ a ∈ s, S.mono a (g a)) ≤ η ∧ S.snorm (x - ∑ a ∈ s, S.mono a (g a)) ≤ η

def AxLemmaFiniteGaloisStep {S : W4Base p Cp G} (D : LeafData S) : Prop :=
  W4Norm S → kummerExtensionStructure S → KummerSupNormMultiplicative S → supNormProperties D → fixedFieldFinite S →
  ∀ H : Subgroup G, IsOpen (H : Set G) →
    ∀ L : IntermediateField S.F' Cp, FiniteDimensional S.F' L → IsGalois S.F' L →
    S.fix H ≤ L.toSubfield →
    ∀ n : ℕ, D.n0 ≤ n → ∀ (s : Finset (padicRationalSpace p S.h)) (g : padicRationalSpace p S.h → S.PS),
    (∀ a ∈ s, a ∈ S.lat n ∧ g a ∈ S.PolydiscTateAlgebra L.toSubfield ∧
      ∃ P : MvPolynomial (Fin S.g) Cp, (P : MvPowerSeries (Fin S.g) Cp) = g a) →
    ∀ y, y = ∑ a ∈ s, S.mono a (g a) → S.snorm y ≤ 1 → ∀ δ : ℝ, 0 ≤ δ →
    (∀ σ ∈ H ⊓ S.De, S.snorm (D.actA σ y - y) ≤ δ) → ∀ η : ℝ, 0 < η →
    ∃ k ∈ S.PolydiscTateAlgebra (S.fix H), k ≠ 0 ∧ ∃ u ∈ S.A n (S.fix H),
      S.snorm (S.mono 0 k * y - u) ≤ S.gauss k * max ((p : ℝ) ^ 2 * δ) η

def invarianceOfSteps : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Cp : Type) [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G) (_ : W4Norm S) (_ : S.taAreMonomialVariables) (D : LeafData S),
    (∀ H : Subgroup G, IsOpen (H : Set G) → almostInvariantPowerScaling D H) → supNormProperties D → KummerSupNormMultiplicative S →
    invariantComponentsBound D → taylorSeriesLimitBound D → ∀ H : Subgroup G, IsOpen (H : Set G) → almostInvariantApproximation D H

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants
