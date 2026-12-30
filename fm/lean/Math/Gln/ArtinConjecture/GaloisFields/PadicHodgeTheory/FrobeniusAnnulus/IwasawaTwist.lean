import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.FrobeniusAnnulus.LambdaAdicCoordinates
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology
open scoped TensorProduct
namespace ArtinGalois.AnnulusLayerDeRhamMap
open ArtinGalois.DeRhamFamilies ArtinGalois.AinfAnnulus ArtinGalois.LambdaAdicCohomologyBasis
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def AnnulusLayerToBdRPlus : Prop :=
  7 ≤ p → ∀ (f n : ℕ) (zr : Roots p) (O : Type) [CommRing O] [Algebra (Polynomial ℤ_[p]) O]
    (ιO : O →+* Qp p), IsLayer p O f n zr ιO → 1 ≤ n →
    (∃ E : IntermediateField ℚ_[p] (Qp p), FiniteDimensional ℚ_[p] E ∧ ∀ o, ιO o ∈ E) →
    ∃ j : AnnulusBaseChange p O →+* BdRScalarExtension p, (∀ a, j (sA p O ((⇑(φA (p := p)))^[n] a)) = 1 ⊗ₜ ainfToBdR p a) ∧
      (∀ o, j (ιQ p O o) = ιO o ⊗ₜ 1) ∧ (∀ y, j y ∈ TensorBdRPlus p) ∧
      ∀ g y, j (annulusBaseChangeAction p O g y) = algClosureTensorMap (σD g) (j y)

def Beta178b : Prop :=
  7 ≤ p → ∀ (f n : ℕ) (zr : Roots p) (O : Type) [CommRing O] [Algebra (Polynomial ℤ_[p]) O]
    (ιO : O →+* Qp p), IsLayer p O f n zr ιO → 1 ≤ n →
    (∃ E : IntermediateField ℚ_[p] (Qp p), FiniteDimensional ℚ_[p] E ∧ ∀ o, ιO o ∈ E) →
    ∃ β : Acris p →+* AnnulusBaseChange p O, (∀ a, β (algebraMap (Ainf p) (Acris p) a) = sA p O ((⇑(φA (p := p)))^[n + 1] a)) ∧
      ∀ g x, β (extA (good_σ g) x) = annulusBaseChangeAction p O g (β x)

def Prop5b : Prop :=
  7 ≤ p → ∀ (f n : ℕ) (zr : Roots p) (O : Type) [CommRing O] [Algebra (Polynomial ℤ_[p]) O]
    (ιO : O →+* Qp p), IsLayer p O f n zr ιO → 1 ≤ n →
    (∃ E : IntermediateField ℚ_[p] (Qp p), FiniteDimensional ℚ_[p] E ∧ ∀ o, ιO o ∈ E) →
    ∀ (H : Subgroup (Γ p)) (d : ℕ) (ρ : Γ p → Matrix (Fin d) (Fin d) O), IsExt f H → ρ 1 = 1 →
      (∀ g ∈ H, ∀ h ∈ H, ρ (g * h) = ρ g * ρ h) →
      (∀ k, ∀ g₀ ∈ H, ∀ᶠ g in 𝓝[(H : Set (Γ p))] g₀, ∀ i j, ρ g i j - ρ g₀ i j ∈ Ideal.span {PolynomialVariableImage p O} ^ k) →
      ∀ τ : ZMod f, ∀ c : Γ p → Fin d → O, IsCoc (PolynomialVariableImage p O) H (twistedMatrixAction p O ρ (cyclotomicTwistAtLevel p O n)) c →
        (NullAt p O f n ιO H ρ τ c → KerExpStar H (ρU p O n ιO ρ) (idem p f τ) fun g => ιO ∘ c g) ∧
        ∀ σ, σ ≠ τ → ImExp H (ρU p O n ιO ρ) (idem p f σ) (fun g => ιO ∘ c g) → NullAt p O f n ιO H ρ τ c

def IwasawaFunctionHasTwist : Prop := ∀ (C : Type) [NormedField C] [NormedAlgebra (Qp p) C] (B : Boundary p C) (σ : Type) [Fintype σ]
  (ℓ : σ → ℚ_[p]) (y : Chars p σ → Qp p), IsIwasawa y → ∃ A, B.IsTw ℓ (fun χ => algebraMap (Qp p) C (y χ)) A

def Nodes2 : Prop := AnnulusQuotModPIsoCircle p ∧ AnnulusCohomologyBound p ∧ AnnulusLayerToBdRPlus p ∧ Beta178b p ∧ Prop5b p

def Coord178b : Prop :=
  7 ≤ p → LambdaAdicSectionInputs p → Nodes2 p → IwasawaFunctionHasTwist p →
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
def Join178b : Prop := (∀ (q : ℕ) [Fact q.Prime], LambdaAdicSectionInputs q ∧ Nodes2 q ∧ LambdaAdicFiniteness q ∧ IwasawaFunctionHasTwist q ∧ Coord178b q) → ArtinGalois.TriangularDeRhamStatements.DeRhamCriterionTriangular
def Sec178b : Prop := (∀ (q : ℕ) [Fact q.Prime], LambdaAdicSectionInputs q ∧ Nodes2 q ∧ LambdaAdicFiniteness q ∧ IwasawaFunctionHasTwist q) →
  ArtinGalois.TriangularDeRhamStatements.DeRhamCriterionTriangular ∧ ∀ (q : ℕ) [Fact q.Prime], ArtinSoluble.P.PadicPeriodTheoremForCharacter q
end ArtinGalois.AnnulusLayerDeRhamMap
namespace ArtinGalois.PadicHodgeTateDualityStatements
def AnnulusLayerToBdRPlusAllPrimes : Prop := ∀ (q : ℕ) [Fact q.Prime], ArtinGalois.AnnulusLayerDeRhamMap.AnnulusLayerToBdRPlus q
def Beta178bC : Prop := ∀ (q : ℕ) [Fact q.Prime], ArtinGalois.AnnulusLayerDeRhamMap.Beta178b q
def Prop5bC : Prop := ∀ (q : ℕ) [Fact q.Prime], ArtinGalois.AnnulusLayerDeRhamMap.Prop5b q
def IwasawaFunctionHasTwistAllPrimes : Prop := ∀ (q : ℕ) [Fact q.Prime], ArtinGalois.AnnulusLayerDeRhamMap.IwasawaFunctionHasTwist q
def Coord178bC : Prop := ∀ (q : ℕ) [Fact q.Prime], ArtinGalois.AnnulusLayerDeRhamMap.Coord178b q
end ArtinGalois.PadicHodgeTateDualityStatements
