import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.FrobeniusAnnulus.MapToDeRham
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology ArtinGalois.DeRhamFamilies
namespace ArtinGalois.LambdaAdicCohomologyBasis
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {p} {U : Type} [AddCommGroup U] [Module (Qp p) U]

def IsH1Basis {m : ℕ} (H : Subgroup (Γ p)) (ρ : Γ p → Module.End (Qp p) U) (b : Fin m → Γ p → U) : Prop :=
  (∀ j, b j ∈ Z1 H ρ) ∧ (∀ a : Fin m → Qp p, ∑ j, a j • b j ∈ B1 H ρ → a = 0) ∧
    ∀ c ∈ Z1 H ρ, ∃ a : Fin m → Qp p, c - ∑ j, a j • b j ∈ B1 H ρ

def PerfData {C : Type} [NormedField C] [NormedAlgebra (Qp p) C] (B : Boundary p C) (H : Subgroup (Γ p))
    {σ : Type} [Fintype σ] (π : Γ p → σ → ℤ_[p]) (ℓ : σ → ℚ_[p]) (ρ : Γ p → Module.End (Qp p) U) {m : ℕ}
    (s : Chars p σ → Qp p) (b : Fin m → Chars p σ → Γ p → U) : Prop :=
  IsIwasawa s ∧ (∃ t u : MvPowerSeries σ B.F, B.IsTw ℓ (fun χ => algebraMap (Qp p) C (s χ)) t ∧ Bdd u ∧ t * u = 1) ∧
    (∀ χ, ∀ᶠ n in atTop, s (B.θ ℓ n * χ) ≠ 0) ∧ (∀ j, IsFamily H π ρ (b j)) ∧
    (∀ χ, s χ ≠ 0 → IsH1Basis H (twist ρ (along π χ)) fun j => b j χ) ∧
    ∀ c, IsFamily H π ρ c → ∃ (e : ℕ) (a : Fin m → Chars p σ → Qp p), (∀ j, IsIwasawa (a j)) ∧
      ∀ χ, s χ ≠ 0 → s χ ^ e • c χ - ∑ j, a j χ • b j χ ∈ B1 H (twist ρ (along π χ))
end

def LambdaAdicFiniteness : Prop :=
  ∀ (f : ℕ) (C : Type) [NormedField C] [NormedAlgebra (Qp p) C] (B : Boundary p C) (H : Subgroup (Γ p))
    (σ : Type) [Fintype σ] (π : Γ p → σ → ℤ_[p]) (ℓ : σ → ℚ_[p])
    (U : Type) [AddCommGroup U] [Module (Qp p) U] [Module.Finite (Qp p) U] (ρ : Γ p → Module.End (Qp p) U),
    0 < f → IsExt f H → IsHom H π → (∀ g ∈ H, ∑ i, ℓ i * π g i = logEps g) → IsRep H ρ →
    ∃ (s : Chars p σ → Qp p) (b : Fin (H.index * Module.finrank (Qp p) U) → Chars p σ → Γ p → U),
      PerfData B H π ℓ ρ s b

def LambdaAdicSectionInputs : Prop :=
  (7 ≤ p → @ArtinGalois.FrobeniusAnnulusCircle.Circ178 p _) ∧ @ArtinGalois.FrobeniusAnnulusCircle.Open178 p _ ∧ @ArtinGalois.TateSenFontaineInputs.TateEulerCharacteristicDuality p _ ∧ @ArtinGalois.TateSenFontaineInputs.TateSenSemilinearTwist p _ ∧
    @ArtinGalois.TateSenFontaineInputs.TateWeightUnique p _ ∧ @ArtinGalois.TateSenFontaineInputs.FundamentalExactSequenceAlgebraic p _ ∧ @ArtinGalois.DeRhamExtensionStatements.FamFibreM p _

def Nodes : Prop :=
  ArtinGalois.AinfAnnulus.AnnulusQuotModPIsoCircle p ∧ ArtinGalois.AinfAnnulus.AnnulusCohomologyBound p ∧ ArtinGalois.AinfAnnulus.AnnulusToBdRPlus p ∧ ArtinGalois.AinfAnnulus.Beta178 p ∧ ArtinGalois.AinfAnnulus.AnnulusCocycleDeRhamCriterion p

def Coord178 : Prop :=
  7 ≤ p → LambdaAdicSectionInputs p → Nodes p →
  ∀ (f : ℕ) (C : Type) [NormedField C] [NormedAlgebra (Qp p) C] (B : Boundary p C) (H : Subgroup (Γ p))
    (σ : Type) [Fintype σ] (π : Γ p → σ → ℤ_[p]) (ℓ : σ → ℚ_[p])
    (U : Type) [AddCommGroup U] [Module (Qp p) U] [Module.Finite (Qp p) U] (ρ : Γ p → Module.End (Qp p) U)
    (r k : ℕ) (η : Fin k → Γ p → (Qp p)ˣ) (s : Chars p σ → Qp p)
    (b : Fin (H.index * Module.finrank (Qp p) U) → Chars p σ → Γ p → U),
    0 < f → IsExt f H → IsHom H π → (∀ g ∈ H, ∑ i, ℓ i * π g i = logEps g) → IsRep H ρ → Tri H ρ η →
    f * r = H.index * Module.finrank (Qp p) U → PerfData B H π ℓ ρ s b →
    ∃ K : ZMod f → Matrix (Fin r) (Fin (H.index * Module.finrank (Qp p) U)) (MvPowerSeries σ B.F),
      (∀ ν i j, Bdd (K ν i j)) ∧ ∀ χ, (∀ ν i j, ev (K ν i j) χ ∈ B.dagger) ∧
        ∀ᶠ n in atTop, ∃ Kn : ZMod f → Matrix (Fin r) (Fin (H.index * Module.finrank (Qp p) U)) (Qp p),
          (∀ ν i j, B.ι n (ev (K ν i j) χ) = algebraMap (Qp p) C (Kn ν i j)) ∧
          Function.Bijective (fun a : Fin (H.index * Module.finrank (Qp p) U) → Qp p => fun ν => (Kn ν).mulVec a) ∧
          ∀ c ∈ Z1 H (twist ρ (along π (B.θ ℓ n * χ))), ∀ a : Fin (H.index * Module.finrank (Qp p) U) → Qp p,
            c - ∑ j, a j • b j (B.θ ℓ n * χ) ∈ B1 H (twist ρ (along π (B.θ ℓ n * χ))) → ∀ ν,
            (ImExp H (twist ρ (along π (B.θ ℓ n * χ))) (idem p f (ν + n)) c → ∀ ν' ≠ ν, (Kn ν').mulVec a = 0) ∧
            ((Kn ν).mulVec a = 0 → KerExpStar H (twist ρ (along π (B.θ ℓ n * χ))) (idem p f (ν + n)) c)

end
end ArtinGalois.LambdaAdicCohomologyBasis

namespace ArtinGalois.LambdaAdicCohomologyBasis
def Join178 : Prop :=
  (∀ (q : ℕ) [Fact q.Prime], LambdaAdicSectionInputs q) → (∀ (q : ℕ) [Fact q.Prime], Nodes q) →
  (∀ (q : ℕ) [Fact q.Prime], LambdaAdicFiniteness q) → (∀ (q : ℕ) [Fact q.Prime], Coord178 q) → ArtinGalois.TriangularDeRhamStatements.DeRhamCriterionTriangular

def Easy178 : Prop := ArtinGalois.TriangularDeRhamStatements.DeRhamCriterionTriangular → ∀ (q : ℕ) [Fact q.Prime], ArtinSoluble.P.PadicPeriodTheoremForCharacter q

def Sec178q : Prop :=
  (∀ (q : ℕ) [Fact q.Prime], LambdaAdicSectionInputs q) → (∀ (q : ℕ) [Fact q.Prime], Nodes q) →
  (∀ (q : ℕ) [Fact q.Prime], LambdaAdicFiniteness q) → ArtinGalois.TriangularDeRhamStatements.DeRhamCriterionTriangular ∧ ∀ (q : ℕ) [Fact q.Prime], ArtinSoluble.P.PadicPeriodTheoremForCharacter q
end ArtinGalois.LambdaAdicCohomologyBasis

namespace ArtinGalois.PadicHodgeTateDualityStatements
def Coord178C : Prop := ∀ (q : ℕ) [Fact q.Prime], ArtinGalois.LambdaAdicCohomologyBasis.Coord178 q
def LambdaAdicFinitenessAllPrimes : Prop := ∀ (q : ℕ) [Fact q.Prime], ArtinGalois.LambdaAdicCohomologyBasis.LambdaAdicFiniteness q
end ArtinGalois.PadicHodgeTateDualityStatements
