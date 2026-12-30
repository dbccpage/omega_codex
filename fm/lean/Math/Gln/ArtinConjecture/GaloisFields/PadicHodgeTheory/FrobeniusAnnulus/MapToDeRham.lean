import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.FrobeniusAnnulus.Cocycles
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.DeRhamFamilies.TrivialSubspace
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Statement
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology
open scoped TensorProduct
namespace ArtinGalois.AinfAnnulus
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section Layer
variable (O : Type) [CommRing O] [Algebra (Polynomial ℤ_[p]) O]

def sA (a : Ainf p) : AnnulusBaseChange p O :=
  AdicCompletion.of (Ideal.span {AnnulusTensorVariable p O}) (AnnulusTensor p O) ((1 : O) ⊗ₜ[Polynomial ℤ_[p]] algebraMap (Ainf p) (Q p) a)

def ainfToBdR (a : Ainf p) : BdR p :=
  algebraMap (BdRPlus p) (BdR p) (algebraMap (AinfP p) (BdRPlus p) (algebraMap (Ainf p) (AinfP p) a))

def TensorBdRPlus : Submodule (Qp p) (BdRScalarExtension p) :=
  Submodule.span (Qp p) {x | ∃ (e : Qp p) (b : BdRPlus p), x = e ⊗ₜ[ℤ_[p]] algebraMap (BdRPlus p) (BdR p) b}

structure IsLayer (f n : ℕ) (zr : Roots p) (ιO : O →+* Qp p) : Prop where
  inj : Function.Injective ιO
  X_eq : ιO (PolynomialVariableImage p O) = zr.ζ n - 1
  zp : ∀ a : ℤ_[p], ιO (algebraMap (Polynomial ℤ_[p]) O (Polynomial.C a)) = algebraMap ℤ_[p] (Qp p) a
  complete : IsAdicComplete (Ideal.span {PolynomialVariableImage p O}) O
  ball : ∀ o, ‖ιO o‖ ≤ 1
  roots : ∀ x : Qp p, x ^ (p ^ f - 1) = 1 → ∃ o, ιO o = x

def eτ (f n : ℕ) (ιO : O →+* Qp p) (τ : ZMod f) : AnnulusBaseChange p O :=
  ∑ᶠ z ∈ {z : O × Fl p | z.1 ^ (p ^ f - 1) = 1 ∧ ((z.2.untilt : PadicComplexIntegers₃ p) : ℂ_[p]) = ((ιO z.1 : Qp p) : ℂ_[p])},
    ιQ p O ((z.1 ^ (p ^ f - 2)) ^ p ^ τ.val) * sA p O ((⇑(φA (p := p)))^[n] (tm z.2))

def cyclotomicTwistAtLevel (n : ℕ) (g : Γ p) : O := thetaTr p (PolynomialVariableImage p O) g n

def ρU (n : ℕ) (ιO : O →+* Qp p) {d : ℕ} (ρ : Γ p → Matrix (Fin d) (Fin d) O) (g : Γ p) :
    Module.End (Qp p) (Fin d → Qp p) :=
  Matrix.toLin' ((ιO (cyclotomicTwistAtLevel p O n g)) • (ρ g).map ιO)

def NullAt (f n : ℕ) (ιO : O →+* Qp p) (H : Subgroup (Γ p)) {d : ℕ} (ρ : Γ p → Matrix (Fin d) (Fin d) O)
    (τ : ZMod f) (c : Γ p → Fin d → O) : Prop :=
  ∃ (m : ℕ) (w : Fin d → AnnulusBaseChange p O), ∀ g ∈ H,
    (p : AnnulusBaseChange p O) ^ m • (eτ p O f n ιO τ • toTensorAnnulus p O (c g)) = tensorAnnulusAction p O ρ (cyclotomicTwistAtLevel p O n) g w - w
end Layer

def AnnulusToBdRPlus : Prop :=
  7 ≤ p → ∀ (f n : ℕ) (zr : Roots p) (O : Type) [CommRing O] [Algebra (Polynomial ℤ_[p]) O]
    (ιO : O →+* Qp p), IsLayer p O f n zr ιO →
    ∃ j : AnnulusBaseChange p O →+* BdRScalarExtension p, (∀ a, j (sA p O ((⇑(φA (p := p)))^[n] a)) = 1 ⊗ₜ ainfToBdR p a) ∧
      (∀ o, j (ιQ p O o) = ιO o ⊗ₜ 1) ∧ (∀ y, j y ∈ TensorBdRPlus p) ∧
      ∀ g y, j (annulusBaseChangeAction p O g y) = algClosureTensorMap (σD g) (j y)

def Beta178 : Prop :=
  7 ≤ p → ∀ (f n : ℕ) (zr : Roots p) (O : Type) [CommRing O] [Algebra (Polynomial ℤ_[p]) O]
    (ιO : O →+* Qp p), IsLayer p O f n zr ιO →
    ∃ β : Acris p →+* AnnulusBaseChange p O, (∀ a, β (algebraMap (Ainf p) (Acris p) a) = sA p O ((⇑(φA (p := p)))^[n + 1] a)) ∧
      ∀ g x, β (extA (good_σ g) x) = annulusBaseChangeAction p O g (β x)

def AnnulusCocycleDeRhamCriterion : Prop :=
  7 ≤ p → ∀ (f n : ℕ) (zr : Roots p) (O : Type) [CommRing O] [Algebra (Polynomial ℤ_[p]) O]
    (ιO : O →+* Qp p), IsLayer p O f n zr ιO →
    ∀ (H : Subgroup (Γ p)) (d : ℕ) (ρ : Γ p → Matrix (Fin d) (Fin d) O), IsExt f H → ρ 1 = 1 →
      (∀ g ∈ H, ∀ h ∈ H, ρ (g * h) = ρ g * ρ h) →
      (∀ k, ∀ g₀ ∈ H, ∀ᶠ g in 𝓝[(H : Set (Γ p))] g₀, ∀ i j, ρ g i j - ρ g₀ i j ∈ Ideal.span {PolynomialVariableImage p O} ^ k) →
      ∀ τ : ZMod f, ∀ c : Γ p → Fin d → O, IsCoc (PolynomialVariableImage p O) H (twistedMatrixAction p O ρ (cyclotomicTwistAtLevel p O n)) c →
        (NullAt p O f n ιO H ρ τ c → KerExpStar H (ρU p O n ιO ρ) (idem p f τ) fun g => ιO ∘ c g) ∧
        ∀ σ, σ ≠ τ → ImExp H (ρU p O n ιO ρ) (idem p f σ) (fun g => ιO ∘ c g) → NullAt p O f n ιO H ρ τ c

def Sec178 : Prop :=
  (∀ (q : ℕ) [Fact q.Prime], (7 ≤ q → @ArtinGalois.FrobeniusAnnulusCircle.Circ178 q _) ∧ @ArtinGalois.FrobeniusAnnulusCircle.Open178 q _ ∧ @ArtinGalois.TateSenFontaineInputs.TateEulerCharacteristicDuality q _ ∧
    @ArtinGalois.TateSenFontaineInputs.TateSenSemilinearTwist q _ ∧ @ArtinGalois.TateSenFontaineInputs.TateWeightUnique q _ ∧ @ArtinGalois.TateSenFontaineInputs.FundamentalExactSequenceAlgebraic q _ ∧ @ArtinGalois.DeRhamExtensionStatements.FamFibreM q _) →
  (∀ (q : ℕ) [Fact q.Prime], AnnulusQuotModPIsoCircle q ∧ AnnulusCohomologyBound q ∧ AnnulusToBdRPlus q ∧ Beta178 q ∧ AnnulusCocycleDeRhamCriterion q) →
  ArtinGalois.TriangularDeRhamStatements.DeRhamCriterionTriangular ∧ ∀ (q : ℕ) [Fact q.Prime], ArtinSoluble.P.PadicPeriodTheoremForCharacter q

end
end ArtinGalois.AinfAnnulus

namespace ArtinGalois.PadicHodgeTateDualityStatements
def AnnulusQuotModPIsoCircleAllPrimes : Prop := ∀ (q : ℕ) [Fact q.Prime], ArtinGalois.AinfAnnulus.AnnulusQuotModPIsoCircle q
def AnnulusCohomologyBoundAllPrimes : Prop := ∀ (q : ℕ) [Fact q.Prime], ArtinGalois.AinfAnnulus.AnnulusCohomologyBound q
def AnnulusToBdRPlusAllPrimes : Prop := ∀ (q : ℕ) [Fact q.Prime], ArtinGalois.AinfAnnulus.AnnulusToBdRPlus q
def Beta178C : Prop := ∀ (q : ℕ) [Fact q.Prime], ArtinGalois.AinfAnnulus.Beta178 q
def Prop5C : Prop := ∀ (q : ℕ) [Fact q.Prime], ArtinGalois.AinfAnnulus.AnnulusCocycleDeRhamCriterion q
end ArtinGalois.PadicHodgeTateDualityStatements
