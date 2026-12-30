import Gln.ArtinConjecture.AllFieldsProofs.Statements.KatzMeasureConstruction.LinearForm
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter Topology MeasureTheory
open scoped Classical
namespace ArtinAllFieldsProofs.Z.X
open ArtinAllFieldsProofs.Z

def gaussS {J : Type} [Fintype J] [DecidableEq J] (H : J → Matrix J J ℂ) (α : ArtinSoluble.Z.K.Frac J) (s : ℂ) : ℂ :=
  ∫ t in {t : J → ℝ | ∀ i, 0 < t i}, (∑ i, (t i : ℂ) • H i).det ^ s * ArtinSoluble.Z.K.gaussAt H α t

def gaussThetaIntegrandDetPow {K : Type} [Field K] [NumberField K] {Φ : Finset (K →+* ℂ)} {N : ℕ}
    (t : List (GL (Fin N) K × GL (Fin N) K)) (α : ArtinSoluble.X.Katz.Fra Φ N) (s : ℂ) : ℂ :=
  gaussS (fun i => ArtinSoluble.L.Op.metric (.refl _) Φ (t.getD (Fintype.equivFin _ i) 1))
    (fun z u => ∑ᶠ (l : GL (Fin N) K) (_ : ∀ i, z i = i.1.1 (l.val i.2.1 i.2.2)), α l fun σ => .of fun i j => u (σ, j, i)) s

def HeadSteps12 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) (E : Type) [Field E] [NumberField E] (ιE : E →+* ℂ), Std ι E ιE →
    ∀ (K : Type) [Field K] [NumberField K] [Algebra E K] (n : ℕ) (u : Fin n → Kˣ), n + 1 = ArtinSoluble.L.Op.top K 1 →
      (∀ i, ∃ v : (𝓞 K)ˣ, ((v : 𝓞 K) : K) = (u i : K)) → Function.Injective (fun v : Fin n → ℤ => ∏ i, u i ^ v i) →
    ∃ ε : ℤˣ, ∀ (k : (K →+* ℂ) → ℤ), (∀ σ, (σ ∈ Φ E ιE K → 1 ≤ k σ) ∧ (σ ∉ Φ E ιE K → k σ ≤ 0)) →
    ∀ h : ArtinSoluble.X.Katz.SquareMatrix₂ 1 (FiniteAdeles₆ K) → ℂ, ArtinSoluble.X.Katz.IsSchwartzBruhat₂ h →
      (∀ y, h y ≠ 0 → ∀ w ∈ P ι E ιE K ∪ ConjugateTypePlaces ι E ιE K, Valued.v ((y 0 0) w) = 1) →
      (∀ γ ∈ Subgroup.closure (Set.range u), ArtinSoluble.X.Katz.move 1 (gl1 γ)
          (ArtinSoluble.X.Katz.polynomialWeightFraction (Φ E ιE K) (ArtinSoluble.X.Katz.ft (P ι E ιE K) h) (katzMonomialSymbol E ιE K k)) =
        ArtinSoluble.X.Katz.polynomialWeightFraction (Φ E ιE K) (ArtinSoluble.X.Katz.ft (P ι E ιE K) h) (katzMonomialSymbol E ιE K k)) →
      let F : ℂ → ℂ := fun s => ∑ π : Equiv.Perm (Fin n), (Equiv.Perm.sign π : ℂ) *
        gaussThetaIntegrandDetPow (pr1 (stdList u π)) (ArtinSoluble.X.Katz.polynomialWeightFraction (Φ E ιE K) (ArtinSoluble.X.Katz.ft (P ι E ιE K) h) (katzMonomialSymbol E ιE K k)) s
      Differentiable ℂ F ∧ ∀ᶠ s in far, F s = ((ε : ℤ) : ℂ) * (∏ σ ∈ Φ E ιE K, Complex.Gamma (s + k σ)) *
        ∑' c : Kˣ ⧸ Subgroup.closure (Set.range u),
          ArtinSoluble.X.Katz.ft (P ι E ιE K) h (ArtinGalois.Z.iK K 1 (gl1 c.out)).val * (∏ σ, σ (c.out : K) ^ (-k σ)) *
            (((|Algebra.norm ℚ (c.out : K)| : ℚ) : ℂ) ^ (-s))

end ArtinAllFieldsProofs.Z.X
