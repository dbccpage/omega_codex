import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.FrobeniusAnnulus.IwasawaTwist
set_option autoImplicit false
open ArtinSoluble.P PadicHodge
open scoped TensorProduct
namespace ArtinGalois.BdRPlusMapByLevels
open ArtinGalois.AinfAnnulus ArtinGalois.AnnulusLayerDeRhamMap
noncomputable section
variable (p : ℕ) [Fact p.Prime]

abbrev padicIntAlgebraBdRPlus : Algebra ℤ_[p] (BdRPlus p) := ((algebraMap (AinfP p) (BdRPlus p)).comp (algebraMap ℤ_[p] (AinfP p))).toAlgebra
attribute [local instance] padicIntAlgebraBdRPlus

def ainfToBdRPlus (a : Ainf p) : BdRPlus p := algebraMap (AinfP p) (BdRPlus p) (algebraMap (Ainf p) (AinfP p) a)

def ThetaKernelPower (k : ℕ) : Ideal (BdRPlus p) := ((kerP p).map (algebraMap (AinfP p) (BdRPlus p))) ^ k

abbrev BdRPlusTruncation (k : ℕ) : Type := BdRPlus p ⧸ ThetaKernelPower p k

abbrev AinfTruncation (k : ℕ) : Type := Ainf p ⧸ Ideal.span {xi p ^ k}

def CoeffTensorSubmodule (E : IntermediateField ℚ_[p] (Qp p)) (M : Type) [AddCommGroup M] [Module ℤ_[p] M] :
    Submodule ℤ_[p] (Qp p ⊗[ℤ_[p]] M) :=
  Submodule.span ℤ_[p] {x | ∃ e ∈ E, ∃ m : M, x = e ⊗ₜ[ℤ_[p]] m}

def Lat178 : Prop := ∀ k : ℕ, IsAdicComplete (Ideal.span {(p : AinfTruncation p k)}) (AinfTruncation p k) ∧
  (∀ a : AinfTruncation p k, (p : AinfTruncation p k) * a = 0 → a = 0) ∧
  ∀ b : BdRPlus p, ∃ (m : ℕ) (a : Ainf p), (p : BdRPlus p) ^ m * b - ainfToBdRPlus p a ∈ ThetaKernelPower p k

def Eis178 : Prop :=
  7 ≤ p → ∀ (f n : ℕ) (zr : Roots p) (O : Type) [CommRing O] [Algebra (Polynomial ℤ_[p]) O]
    (ιO : O →+* Qp p), IsLayer p O f n zr ιO → 1 ≤ n →
    (∃ E : IntermediateField ℚ_[p] (Qp p), FiniteDimensional ℚ_[p] E ∧ ∀ o, ιO o ∈ E) →
    (∃ v : O, IsUnit v ∧ PolynomialVariableImage p O ^ ((p - 1) * p ^ (n - 1)) = (p : O) * v) ∧
    ∃ (d : ℕ) (b : Fin d → O), ∀ o : O, ∃! c : Fin d → ℤ_[p],
      o = ∑ i, algebraMap (Polynomial ℤ_[p]) O (Polynomial.C (c i)) * b i

def Lvl178 : Prop :=
  7 ≤ p → ∀ (f n : ℕ) (zr : Roots p) (O : Type) [CommRing O] [Algebra (Polynomial ℤ_[p]) O]
    (ιO : O →+* Qp p), IsLayer p O f n zr ιO → 1 ≤ n →
    ∀ E : IntermediateField ℚ_[p] (Qp p), FiniteDimensional ℚ_[p] E → (∀ o, ιO o ∈ E) →
    ∃ J : ∀ k : ℕ, AnnulusBaseChange p O →+* Qp p ⊗[ℤ_[p]] BdRPlusTruncation p k,
      (∀ k a, J k (sA p O ((⇑(φA (p := p)))^[n] a)) = 1 ⊗ₜ Ideal.Quotient.mk (ThetaKernelPower p k) (ainfToBdRPlus p a)) ∧
      (∀ k o, J k (ιQ p O o) = ιO o ⊗ₜ 1) ∧ (∀ k y, J k y ∈ CoeffTensorSubmodule p E (BdRPlusTruncation p k)) ∧
      (∀ k (r : BdRPlusTruncation p (k + 1) →ₐ[ℤ_[p]] BdRPlusTruncation p k), (∀ b, r (Ideal.Quotient.mk _ b) = Ideal.Quotient.mk _ b) →
        ∀ y, Algebra.TensorProduct.map (AlgHom.id (Qp p) (Qp p)) r (J (k + 1) y) = J k y) ∧
      ∀ k g (s : BdRPlusTruncation p k →ₐ[ℤ_[p]] BdRPlusTruncation p k),
        (∀ b, s (Ideal.Quotient.mk _ b) = Ideal.Quotient.mk _ (σDp g b)) →
        ∀ y, J k (annulusBaseChangeAction p O g y) = algClosureTensorMap s (J k y)

def Lim178 : Prop := ∀ (E : IntermediateField ℚ_[p] (Qp p)), FiniteDimensional ℚ_[p] E →
  (∀ x ∈ CoeffTensorSubmodule p E (BdRPlus p), (∀ k (r : BdRPlus p →ₐ[ℤ_[p]] BdRPlusTruncation p k), (∀ b, r b = Ideal.Quotient.mk _ b) →
    Algebra.TensorProduct.map (AlgHom.id (Qp p) (Qp p)) r x = 0) → x = 0) ∧
  ∀ (R : Type) [CommRing R] (J : ∀ k : ℕ, R →+* Qp p ⊗[ℤ_[p]] BdRPlusTruncation p k), (∀ k y, J k y ∈ CoeffTensorSubmodule p E (BdRPlusTruncation p k)) →
    (∀ k (r : BdRPlusTruncation p (k + 1) →ₐ[ℤ_[p]] BdRPlusTruncation p k), (∀ b, r (Ideal.Quotient.mk _ b) = Ideal.Quotient.mk _ b) →
      ∀ y, Algebra.TensorProduct.map (AlgHom.id (Qp p) (Qp p)) r (J (k + 1) y) = J k y) →
    ∃ J' : R →+* Qp p ⊗[ℤ_[p]] BdRPlus p, (∀ y, J' y ∈ CoeffTensorSubmodule p E (BdRPlus p)) ∧
      ∀ k (r : BdRPlus p →ₐ[ℤ_[p]] BdRPlusTruncation p k), (∀ b, r b = Ideal.Quotient.mk _ b) →
        ∀ y, Algebra.TensorProduct.map (AlgHom.id (Qp p) (Qp p)) r (J' y) = J k y
end
end ArtinGalois.BdRPlusMapByLevels
namespace ArtinGalois.PadicHodgeTateDualityStatements
def Lat178C : Prop := ∀ (q : ℕ) [Fact q.Prime], ArtinGalois.BdRPlusMapByLevels.Lat178 q
def Eis178C : Prop := ∀ (q : ℕ) [Fact q.Prime], ArtinGalois.BdRPlusMapByLevels.Eis178 q
def Lvl178C : Prop := ∀ (q : ℕ) [Fact q.Prime], ArtinGalois.BdRPlusMapByLevels.Lvl178 q
def Lim178C : Prop := ∀ (q : ℕ) [Fact q.Prime], ArtinGalois.BdRPlusMapByLevels.Lim178 q
def AnnulusLayerToBdRPlusOfLevelsLimit : Prop := Lvl178C → Lim178C → AnnulusLayerToBdRPlusAllPrimes
end ArtinGalois.PadicHodgeTateDualityStatements
