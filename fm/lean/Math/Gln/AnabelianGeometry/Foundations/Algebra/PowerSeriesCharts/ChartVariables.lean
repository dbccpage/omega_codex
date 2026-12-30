import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.PowerSeriesCharts.Generators
import Gln.AnabelianGeometry.Foundations.Algebra.PowerSeriesCharts.DimensionFormula

noncomputable section

namespace PadicSections
namespace G
namespace MarkedProTwoPresentation

open IsLocalRing Finset
open Classical

abbrev ChartVariableIndex (a d s : ℕ) : Type := (Fin a × Fin 3) ⊕ Fin d ⊕ (Fin s × Bool) ⊕ (Fin d ⊕ Fin s)

def vw {a d s : ℕ} (i : Fin a) (m : Fin 3) : ChartVariableIndex a d s := Sum.inl (i, m)
def vb {a d s : ℕ} (i : Fin d) : ChartVariableIndex a d s := Sum.inr (Sum.inl i)
def vb' {a d s : ℕ} (v : Fin s) (β : Bool) : ChartVariableIndex a d s := Sum.inr (Sum.inr (Sum.inl (v, β)))
def vu {a d s : ℕ} (j : Fin d ⊕ Fin s) : ChartVariableIndex a d s := Sum.inr (Sum.inr (Sum.inr j))

def gT {R : Type} [CommRing R] (T : R) : M2 R := !![1, T; 0, 1]

def IsPowerSeriesChart {O : Type} [CommRing O] {a d s : ℕ} {Φ : Type} [Group Φ] (x : MarkedGeneratorIndex a d s → Φ) (χ : Fin a → O)
    (N : Fin s → ℕ) (ρ : Φ →* GL (Fin 2) (R0 O a d s)) {Λ : Type} [CommRing Λ] [Algebra O Λ]
    (t : Fin d ⊕ Fin s → Λ) (Ψ : R0 O a d s →ₐ[O] MvPowerSeries (ChartVariableIndex a d s) Λ) : Prop :=
  let M : MarkedGeneratorIndex a d s → M2 (MvPowerSeries (ChartVariableIndex a d s) Λ) := fun i => (ρ (x i) : M2 (R0 O a d s)).map Ψ
  let V : ChartVariableIndex a d s → MvPowerSeries (ChartVariableIndex a d s) Λ := MvPowerSeries.X
  let T : Fin d ⊕ Fin s → MvPowerSeries (ChartVariableIndex a d s) Λ := fun j => MvPowerSeries.C (t j) + V (vu j)
  IsLocalHom Ψ ∧
    (∀ i, M (fa i) 0 0 = 1 + V (vw i 0) ∧ M (fa i) 0 1 = V (vw i 1) ∧ M (fa i) 1 0 = V (vw i 2) ∧
      (M (fa i)).det = algebraMap O (MvPowerSeries (ChartVariableIndex a d s) Λ) (χ i)) ∧
    (∀ i, M (ci i) = gT (T (Sum.inl i)) * !![-1, 0; V (vb i), 1] * gT (-T (Sum.inl i))) ∧
    ∀ v, M (ph v) = gT (T (Sum.inr v)) * !![1, 0; V (vb' v true), (N v : MvPowerSeries (ChartVariableIndex a d s) Λ)] *
        gT (-T (Sum.inr v)) ∧
      M (ta v) = gT (T (Sum.inr v)) * !![1, 0; V (vb' v false), 1] * gT (-T (Sum.inr v))

def e3 {R : Type} (A : Matrix (Fin 2) (Fin 2) R) : Set R := {A 0 0, A 0 1, A 1 1}

def J0 {O : Type} [CommRing O] {a d s : ℕ} {Φ : Type} [Group Φ] (x : MarkedGeneratorIndex a d s → Φ) (χ : Fin a → O)
    (N : Fin s → ℕ) (ρ : Φ →* GL (Fin 2) (R0 O a d s)) :
    Ideal (MvPolynomial (Fin d ⊕ Fin s) (R0 O a d s)) :=
  let C := MvPolynomial (Fin d ⊕ Fin s) (R0 O a d s)
  let M : MarkedGeneratorIndex a d s → M2 C := fun i => (ρ (x i) : M2 (R0 O a d s)).map MvPolynomial.C
  let Y : Fin d ⊕ Fin s → C := MvPolynomial.X
  Ideal.span (Set.range (fun i : Fin a => (M (fa i)).det - algebraMap O C (χ i)) ∪
    (⋃ i : Fin d, e3 (gT (-Y (Sum.inl i)) * M (ci i) * gT (Y (Sum.inl i)) - !![-1, 0; 0, 1])) ∪
    (⋃ v : Fin s, e3 (gT (-Y (Sum.inr v)) * M (ph v) * gT (Y (Sum.inr v)) - !![1, 0; 0, (N v : C)])) ∪
    ⋃ v : Fin s, e3 (gT (-Y (Sum.inr v)) * M (ta v) * gT (Y (Sum.inr v)) - 1))

def RelationEntriesIdeal {O : Type} [CommRing O] {a d s y : ℕ} {Φ : Type} [Group Φ] (x : MarkedGeneratorIndex a d s → Φ) (χ : Fin a → O)
    (N : Fin s → ℕ) (ρ : Φ →* GL (Fin 2) (R0 O a d s)) (r : Fin y → Φ) :
    Ideal (MvPolynomial (Fin d ⊕ Fin s) (R0 O a d s)) :=
  J0 x χ N ρ ⊔ Ideal.span (Set.range fun p : Fin y × Fin 2 × Fin 2 =>
    MvPolynomial.C (((ρ (r p.1) : M2 (R0 O a d s)) - 1) p.2.1 p.2.2))

def Pp {O : Type} [CommRing O] {a d s : ℕ} {Λ : Type} [CommRing Λ] [Algebra O Λ]
    (t : Fin d ⊕ Fin s → Λ) (Ψ : R0 O a d s →ₐ[O] MvPowerSeries (ChartVariableIndex a d s) Λ) :
    MvPolynomial (Fin d ⊕ Fin s) (R0 O a d s) →+* MvPowerSeries (ChartVariableIndex a d s) Λ :=
  MvPolynomial.eval₂Hom Ψ.toRingHom fun j => MvPowerSeries.C (t j) + MvPowerSeries.X (vu j)

def fP {O : Type} [CommRing O] {a d s y : ℕ} {Φ : Type} [Group Φ] (ρ : Φ →* GL (Fin 2) (R0 O a d s))
    (r : Fin y → Φ) {Λ : Type} [CommRing Λ] [Algebra O Λ]
    (Ψ : R0 O a d s →ₐ[O] MvPowerSeries (ChartVariableIndex a d s) Λ) : Fin y × Fin 3 → MvPowerSeries (ChartVariableIndex a d s) Λ :=
  fun p => (((ρ (r p.1) : M2 (R0 O a d s)) - 1).map Ψ) (![0, 0, 1] p.2) (![0, 1, 0] p.2)

def ChartPointIdeal {O : Type} [CommRing O] {a d s : ℕ} {Λ : Type} [CommRing Λ] [IsLocalRing Λ] [Algebra O Λ]
    (t : Fin d ⊕ Fin s → Λ) (Ψ : R0 O a d s →ₐ[O] MvPowerSeries (ChartVariableIndex a d s) Λ) :
    Ideal (MvPolynomial (Fin d ⊕ Fin s) (R0 O a d s)) :=
  (maximalIdeal (MvPowerSeries (ChartVariableIndex a d s) Λ)).comap (Pp t Ψ)

def Gd {a d s y : ℕ} {Φ : Type} (k : Type) [Field k] (e : Φ → MarkedGeneratorIndex a d s → Z2)
    (q : Φ → MarkedGeneratorIndex a d s → MarkedGeneratorIndex a d s → Z2) (r : Fin y → Φ) (t : Fin d → k) (ν' : ℕ) : Prop :=
  ∀ (κ : Type) [Field κ] [Algebra k κ] (μ μ' : Fin y → κ),
    let ε : (Fin y → κ) → MarkedGeneratorIndex a d s → κ := fun μ i => ∑ j, μ j * ((e (r j) i).val : κ)
    let Q : (Fin y → κ) → Fin d → Fin d → κ := fun μ m i =>
      ∑ j, μ j * ((q (r j) (ci m) (ci i)).val : κ)
    let T : Fin d → κ := fun i => algebraMap k κ (t i)
    (∀ i, ε μ (fa i) = 0 ∧ ε μ' (fa i) = 0) →
      (μ ≠ 0 → ν' ≤ #{i | ε μ (ci i) ≠ 0} ∨
          ν' ≤ (Matrix.of fun m i => (T i + T m) ^ 2 * Q μ m i).rank) ∧
        ((μ, μ') ≠ 0 → (∀ i, T i ^ 2 * ε μ (ci i) + ε μ' (ci i) = 0) →
          ν' ≤ (Matrix.of fun m i => (T i + T m) ^ 2 * Q (fun j => T m ^ 2 * μ j + μ' j) m i).rank)

def PowerSeriesChartExists : Prop := ForallMarkedProTwoPresentation fun O _ _ _ a d s _ _ _ _ _ x _ _ r _ χ N ρ =>
  ∀ t : Fin d ⊕ Fin s → O, ∃ Ψ : R0 O a d s →ₐ[O] MvPowerSeries (ChartVariableIndex a d s) O, IsPowerSeriesChart x χ N ρ t Ψ ∧
    ∃ h : J0 x χ N ρ ≤ RingHom.ker (Pp t Ψ),
      (Ideal.Quotient.lift (J0 x χ N ρ) (Pp t Ψ) fun _ hz => RingHom.mem_ker.mp (h hz)).Flat ∧
      (RelationEntriesIdeal x χ N ρ r).map (Pp t Ψ) = Ideal.span (Set.range (fP ρ r Ψ)) ∧
      ∀ 𝔭 : Ideal (MvPolynomial (Fin d ⊕ Fin s) (R0 O a d s)), 𝔭.IsPrime → J0 x χ N ρ ≤ 𝔭 →
        𝔭 ≤ ChartPointIdeal t Ψ → ringKrullDim (R0 O a d s ⧸ 𝔭.comap MvPolynomial.C) ≤
          ringKrullDim (MvPowerSeries (ChartVariableIndex a d s) O ⧸ 𝔭.map (Pp t Ψ))

def ChartPolynomialExists : Prop := ForallMarkedProTwoPresentation fun O _ _ _ _ d _ y ν _ _ _ _ e q r _ _ _ _ =>
  ∀ I₀ : Finset (Fin d), #I₀ ≤ 3 * y → ∃ Δ : MvPolynomial (Fin d) (ResidueField O), Δ ≠ 0 ∧
    Disjoint Δ.vars I₀ ∧ ∀ t : Fin d → ResidueField O, MvPolynomial.eval t Δ ≠ 0 →
      Gd (ResidueField O) e q r t (ν - 7 * y)

def ChartLogDerivative {O : Type} [CommRing O] {a d s : ℕ} {Φ : Type} [Group Φ] (ρ : Φ →* GL (Fin 2) (R0 O a d s))
    {Λ : Type} [CommRing Λ] [Algebra O Λ] (Ψ : R0 O a d s →ₐ[O] MvPowerSeries (ChartVariableIndex a d s) Λ)
    (v : ChartVariableIndex a d s) (f : Φ) : M2 (MvPowerSeries (ChartVariableIndex a d s) Λ) :=
  ((ρ f : M2 (R0 O a d s)).map Ψ).map (fun z => MvPowerSeries.pderiv (R := Λ) v z) *
    (((ρ f)⁻¹ : GL (Fin 2) (R0 O a d s)) : M2 (R0 O a d s)).map Ψ

def ComplementaryVariablesIdeal (Λ : Type) [CommRing Λ] (a d s : ℕ) : Ideal (MvPowerSeries (ChartVariableIndex a d s) Λ) :=
  Ideal.span (MvPowerSeries.X '' {v | ∀ i, v ≠ vb i})

def FX : Prop := ForallMarkedProTwoPresentation fun O _ _ _ a d s _ _ Φ _ _ x e q _ _ χ N ρ =>
  ∀ (t : Fin d ⊕ Fin s → ResidueField O)
    (Ψ : R0 O a d s →ₐ[O] MvPowerSeries (ChartVariableIndex a d s) (ResidueField O)), IsPowerSeriesChart x χ N ρ t Ψ → ∀ f : Φ,
    let A := MvPowerSeries (ChartVariableIndex a d s) (ResidueField O)
    let Z := ComplementaryVariablesIdeal (ResidueField O) a d s
    let cg : ℕ → A → A → Prop := fun n z z' => z - z' ∈ Z ⊔ maximalIdeal A ^ n
    let D := ChartLogDerivative ρ Ψ
    let E : MarkedGeneratorIndex a d s → A := fun i => ((e f i).val : A)
    let V : ChartVariableIndex a d s → A := MvPowerSeries.X
    let T : Fin d → A := fun i => MvPowerSeries.C (t (Sum.inl i))
    let S : Fin d → (Fin d → A) → A := fun i h =>
      ∑ m, ((q f (ci m) (ci i)).val : A) * (T i + T m) ^ 2 * h m
    (∀ i, cg 2 (D (vb i) f 0 0) (E (ci i) * T i + S i fun m => V (vb m)) ∧
      cg 3 (D (vb i) f 0 1) (E (ci i) * T i ^ 2 + S i fun m => T m ^ 2 * V (vb m) ^ 2) ∧
      cg 3 (D (vb i) f 1 0) (E (ci i) + S i fun m => V (vb m) ^ 2) ∧
      ∀ p l, (D (vu (Sum.inl i)) f - (E (ci i) * V (vb i)) • (1 : M2 A) -
        V (vb i) ^ 2 • D (vb i) f) p l ∈ Z) ∧
    ∀ i, (∀ p l, (D (vw i 0) f - E (fa i) • (1 : M2 A)) p l ∈ Z) ∧
      (∀ p l, cg 1 (D (vw i 1) f p l) ((E (fa i) • !![0, 1; 0, 0] : M2 A) p l)) ∧
      ∀ p l, cg 1 (D (vw i 2) f p l) ((E (fa i) • !![0, 0; 1, 0] : M2 A) p l)

def CharTwoMatrixPairStatement : Prop :=
  ∀ (k κ : Type) [Field k] [Field κ] [Algebra k κ] [CharP κ 2] (d m ν' : ℕ) (γ : Fin m → κ)
    (A₁ A₂ : Matrix (Fin d) (Fin d) κ) (v β : Fin d → κ),
    (∀ i j, A₁ i j ∈ IntermediateField.adjoin k (Set.range γ) ∧
      A₂ i j ∈ IntermediateField.adjoin k (Set.range γ)) →
    (∀ i, v i ∈ IntermediateField.adjoin k (Set.range γ)) →
    A₁.mulVec β + A₂.mulVec (β ^ 2) = v → (ν' ≤ A₂.rank ∨ A₂ = 0 ∧ ν' ≤ A₁.rank) →
    ∀ T : Finset (Fin d), AlgebraicIndependent k (fun i : T => β i) → #T + ν' ≤ d + m

def ResidueFieldChartLemma : Prop := ForallMarkedProTwoPresentation fun O _ _ _ a d s y ν _ _ _ x e q r _ χ N ρ =>
  ∀ (t : Fin d ⊕ Fin s → ResidueField O)
    (Ψ : R0 O a d s →ₐ[O] MvPowerSeries (ChartVariableIndex a d s) (ResidueField O)), IsPowerSeriesChart x χ N ρ t Ψ →
    Gd (ResidueField O) e q r (fun i => t (Sum.inl i)) (ν - 7 * y) →
    ∀ P : Ideal (MvPowerSeries (ChartVariableIndex a d s) (ResidueField O)), P.IsPrime → (∀ j, fP ρ r Ψ j ∈ P) →
      (∀ v : Fin y × Fin 3 → ChartVariableIndex a d s,
        (Matrix.of fun i j => MvPowerSeries.pderiv (R := (ResidueField O)) (v j) (fP ρ r Ψ i)).det ∈ P) →
      ringKrullDim (MvPowerSeries (ChartVariableIndex a d s) (ResidueField O) ⧸ P) + ((6 * y : ℕ) : WithBot ℕ∞) <
        ((3 * a + 2 * d + 3 * s : ℕ) : WithBot ℕ∞)

def L1 : Prop := ForallMarkedProTwoPresentation fun O _ _ _ a d s y ν _ _ _ x e q r _ χ N ρ =>
  ∀ (t : Fin d ⊕ Fin s → O) (Ψ : R0 O a d s →ₐ[O] MvPowerSeries (ChartVariableIndex a d s) O), IsPowerSeriesChart x χ N ρ t Ψ →
    Gd (ResidueField O) e q r (fun i => residue O (t (Sum.inl i))) (ν - 7 * y) →
    (Ideal.span (Set.range (fP ρ r Ψ))).radical.IsPrime ∧
      ringKrullDim (MvPowerSeries (ChartVariableIndex a d s) O ⧸ Ideal.span (Set.range (fP ρ r Ψ))) +
        ((3 * y : ℕ) : WithBot ℕ∞) = ((3 * a + 2 * d + 3 * s + 1 : ℕ) : WithBot ℕ∞)

def G2 : Prop := ForallMarkedProTwoPresentation fun O _ _ _ a d s y _ _ _ _ x _ _ r _ χ N ρ =>
  ∃ 𝔭 : Ideal (MvPolynomial (Fin d ⊕ Fin s) (R0 O a d s)), 𝔭.IsPrime ∧ RelationEntriesIdeal x χ N ρ r ≤ 𝔭 ∧
    ringKrullDim (R0 O a d s ⧸ 𝔭.comap MvPolynomial.C) + ((3 * y : ℕ) : WithBot ℕ∞) ≤
      ((3 * a + 2 * d + 3 * s + 1 : ℕ) : WithBot ℕ∞) ∧
    ∀ (t : Fin d ⊕ Fin s → O) (Ψ : R0 O a d s →ₐ[O] MvPowerSeries (ChartVariableIndex a d s) O), IsPowerSeriesChart x χ N ρ t Ψ →
      ∀ 𝔮 : Ideal (MvPolynomial (Fin d ⊕ Fin s) (R0 O a d s)), 𝔮.IsPrime → RelationEntriesIdeal x χ N ρ r ≤ 𝔮 →
        𝔮 ≤ ChartPointIdeal t Ψ → 𝔭 ≤ 𝔮

def PrimePairDimensionOfFormula : Prop := PowerSeriesDimensionFormula → PowerSeriesPrimePairDimension
def InfiniteFieldDimensionOfFormula : Prop := PowerSeriesDimensionFormula → PowerSeriesPrimeDimensionInfiniteField
def SystemPrimeLemmaOfDimensionFormula : Prop := PowerSeriesDimensionFormula → PowerSeriesSystemPrimeLemma
def FlatnessOfDimensionFormula : Prop := PowerSeriesDimensionFormula → PowerSeriesFlatness₂
def PowerSeriesChartReductionFour : Prop := PowerSeriesDimensionFormula → PowerSeriesFlatness₂ → PowerSeriesChartExists
def ResidueFieldChartReduction : Prop := PowerSeriesDimensionFormula → PowerSeriesPrimeDimensionInfiniteField → FX → CharTwoMatrixPairStatement → ResidueFieldChartLemma
def PowerSeriesChartReductionSix : Prop := PowerSeriesDimensionFormula → PowerSeriesPrimePairDimension → PowerSeriesSystemPrimeLemma → ResidueFieldChartLemma → L1
def PowerSeriesChartReductionSeven : Prop := PowerSeriesDimensionFormula → PowerSeriesChartExists → ChartPolynomialExists → L1 → G2
def PowerSeriesChartFinalReduction : Prop := PowerSeriesDimensionFormula → PowerSeriesChartExists → G2 → IR

end MarkedProTwoPresentation
end G
end PadicSections
