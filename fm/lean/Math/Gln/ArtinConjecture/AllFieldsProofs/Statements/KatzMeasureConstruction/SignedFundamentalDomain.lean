import Gln.ArtinConjecture.AllFieldsProofs.Statements.KatzMeasureConstruction.DeformedThetaIntegrals
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter Topology MeasureTheory
open scoped Classical
namespace ArtinAllFieldsProofs.Z.X
open ArtinAllFieldsProofs.Z

abbrev GaussianIndexRankOne {K : Type} [Field K] (Φ : Finset (K →+* ℂ)) : Type := Φ × Fin 1 × Fin 1

def coneVertexMatrix₂ {K : Type} [Field K] [NumberField K] (Φ : Finset (K →+* ℂ)) {n : ℕ} (u : Fin n → Kˣ)
    (π : Equiv.Perm (Fin n)) : Matrix (GaussianIndexRankOne Φ) (GaussianIndexRankOne Φ) ℝ :=
  .of fun i j => ‖(j.1.1 : K →+* ℂ) (((stdList u π).getD (Fintype.equivFin (GaussianIndexRankOne Φ) i) 1 : Kˣ) : K)‖ ^ 2

def IsSignedDomain {K : Type} [Field K] [NumberField K] (Φ : Finset (K →+* ℂ)) {n : ℕ} (u : Fin n → Kˣ) (ε : ℤˣ) : Prop :=
  ∀ᵐ h : GaussianIndexRankOne Φ → ℝ, (∀ i, 0 < h i) →
    ∑ᶠ γ : Subgroup.closure (Set.range u), ∑ π : Equiv.Perm (Fin n),
      (Equiv.Perm.sign π : ℤ) * (SignType.sign (coneVertexMatrix₂ Φ u π).det : ℤ) *
        (if ∃ t : GaussianIndexRankOne Φ → ℝ, (∀ i, 0 < t i) ∧
            (fun j : GaussianIndexRankOne Φ => ‖(j.1.1 : K →+* ℂ) ((γ : Kˣ) : K)‖ ^ 2 * h j) = ∑ i, t i • (coneVertexMatrix₂ Φ u π) i
          then 1 else 0) = (ε : ℤ)

def HeadSignedDomain : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) (E : Type) [Field E] [NumberField E] (ιE : E →+* ℂ), Std ι E ιE →
    ∀ (K : Type) [Field K] [NumberField K] [Algebra E K] (n : ℕ) (u : Fin n → Kˣ), n + 1 = ArtinSoluble.L.Op.top K 1 →
      (∀ i, ∃ v : (𝓞 K)ˣ, ((v : 𝓞 K) : K) = (u i : K)) → Function.Injective (fun v : Fin n → ℤ => ∏ i, u i ^ v i) →
      ∃ ε : ℤˣ, IsSignedDomain (Φ E ιE K) u ε

def Fst {K : Type} [Field K] [NumberField K] (Φ : Finset (K →+* ℂ)) (T : Set (FinitePlaceType K)) {n : ℕ} (u : Fin n → Kˣ)
    (h : ArtinSoluble.X.Katz.SquareMatrix₂ 1 (FiniteAdeles₆ K) → ℂ) (Q : (K →+* ℂ) → MvPolynomial (Fin 1 × Fin 1) ℂ) (s : ℂ) : ℂ :=
  ∑ π : Equiv.Perm (Fin n), (Equiv.Perm.sign π : ℂ) * gaussThetaIntegrandDetPow (pr1 (stdList u π)) (ArtinSoluble.X.Katz.polynomialWeightFraction Φ (ArtinSoluble.X.Katz.ft T h) Q) s

structure StepHyp {p : ℕ} [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) (E : Type) [Field E] [NumberField E] (ιE : E →+* ℂ)
    (K : Type) [Field K] [NumberField K] [Algebra E K] {n : ℕ} (u : Fin n → Kˣ) (k : (K →+* ℂ) → ℤ)
    (h : ArtinSoluble.X.Katz.SquareMatrix₂ 1 (FiniteAdeles₆ K) → ℂ) : Prop where
  top : n + 1 = ArtinSoluble.L.Op.top K 1
  units : ∀ i, ∃ v : (𝓞 K)ˣ, ((v : 𝓞 K) : K) = (u i : K)
  free : Function.Injective (fun v : Fin n → ℤ => ∏ i, u i ^ v i)
  crit : ∀ σ, (σ ∈ Φ E ιE K → 1 ≤ k σ) ∧ (σ ∉ Φ E ιE K → k σ ≤ 0)
  isLocalSchwartz₂ : ArtinSoluble.X.Katz.IsSchwartzBruhat₂ h
  supp : ∀ y, h y ≠ 0 → ∀ w ∈ P ι E ιE K ∪ ConjugateTypePlaces ι E ιE K, Valued.v ((y 0 0) w) = 1
  inv : ∀ γ ∈ Subgroup.closure (Set.range u), ArtinSoluble.X.Katz.move 1 (gl1 γ)
      (ArtinSoluble.X.Katz.polynomialWeightFraction (Φ E ιE K) (ArtinSoluble.X.Katz.ft (P ι E ιE K) h) (katzMonomialSymbol E ιE K k)) =
    ArtinSoluble.X.Katz.polynomialWeightFraction (Φ E ιE K) (ArtinSoluble.X.Katz.ft (P ι E ιE K) h) (katzMonomialSymbol E ιE K k)

def HeadSteps1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) (E : Type) [Field E] [NumberField E] (ιE : E →+* ℂ), Std ι E ιE →
    ∀ (K : Type) [Field K] [NumberField K] [Algebra E K] (n : ℕ) (u : Fin n → Kˣ) (k : (K →+* ℂ) → ℤ)
      (h : ArtinSoluble.X.Katz.SquareMatrix₂ 1 (FiniteAdeles₆ K) → ℂ), StepHyp ι E ιE K u k h →
      Differentiable ℂ (Fst (Φ E ιE K) (P ι E ιE K) u h (katzMonomialSymbol E ιE K k))

def HeadSteps2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) (E : Type) [Field E] [NumberField E] (ιE : E →+* ℂ), Std ι E ιE →
    ∀ (K : Type) [Field K] [NumberField K] [Algebra E K] (n : ℕ) (u : Fin n → Kˣ) (ε : ℤˣ),
      IsSignedDomain (Φ E ιE K) u ε → ∀ (k : (K →+* ℂ) → ℤ) (h : ArtinSoluble.X.Katz.SquareMatrix₂ 1 (FiniteAdeles₆ K) → ℂ), StepHyp ι E ιE K u k h →
      ∀ᶠ s in far, Fst (Φ E ιE K) (P ι E ιE K) u h (katzMonomialSymbol E ιE K k) s =
        ((ε : ℤ) : ℂ) * (∏ σ ∈ Φ E ιE K, Complex.Gamma (s + k σ)) *
          ∑' c : Kˣ ⧸ Subgroup.closure (Set.range u),
            ArtinSoluble.X.Katz.ft (P ι E ιE K) h (ArtinGalois.Z.iK K 1 (gl1 c.out)).val * (∏ σ, σ (c.out : K) ^ (-k σ)) *
              (((|Algebra.norm ℚ (c.out : K)| : ℚ) : ℂ) ^ (-s))

def HeadSteps12Of : Prop := HeadSignedDomain → HeadSteps1 → HeadSteps2 → HeadSteps12

end ArtinAllFieldsProofs.Z.X
