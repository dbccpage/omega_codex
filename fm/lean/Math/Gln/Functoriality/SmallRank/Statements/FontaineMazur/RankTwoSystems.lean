import Gln.Functoriality.SmallRank.Statements.FontaineMazur.LargeResidualImage

open scoped NumberField Polynomial Matrix
open Polynomial NumberField IsDedekindDomain DworkFamily.St AutomorphyLifting.LiftingStatements

noncomputable section
namespace RankTwoAutomorphy

def padicIntRepBaseChange {l : ℕ} [Fact l.Prime] (r : AbsGaloisRat → GL (Fin 2) ℤ_[l]) : Rep l 2 := fun g =>
  Matrix.GeneralLinearGroup.map ((algebraMap ℚ_[l] (Ql l)).comp PadicInt.Coe.ringHom) (r g)

def frobPoly (F : Fld) (u : ℕ) (P : Ideal Zb) (c : ℂ) : ℂ[X] :=
  X ^ 2 - C c * X + C ((qN F P : ℂ) ^ u)

def Pure2 {M : Fld} (F : Fld) (u : ℕ) (B : Finset ℕ) (a : Ideal Zb → 𝓞 M) : Prop :=
  ∀ P : Ideal Zb, P.IsMaximal → Off B P → ∀ σ : M →+* ℂ,
    ∀ z ∈ (frobPoly F u P (σ (a P : M))).roots, ‖z‖ = Real.sqrt (qN F P) ^ u

def CMType {M : Fld} (F : Fld) (a : Ideal Zb → 𝓞 M) : Prop :=
  ∃ K : Fld, F ≤ K ∧ Module.finrank ℚ K = 2 * Module.finrank ℚ F ∧
    ∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → ¬ (DecompositionGroupAt P ⊓ Gal F ≤ Gal K) → a P = 0

structure Realises {l : ℕ} [Fact l.Prime] {M : Fld} (F : Fld) (u : ℕ) (B : Finset ℕ) (a : Ideal Zb → 𝓞 M)
    (lam : M →+* ℚ_[l]) (r : AbsGaloisRat → GL (Fin 2) ℤ_[l]) : Prop where
  rep : IsRep F (padicIntRepBaseChange r)
  det : ∀ g ∈ Gal F, (padicIntRepBaseChange r g).val.det * eps l g ^ u = 1
  unr : ∀ P : Ideal Zb, P.IsMaximal → Off B P → (l : Zb) ∉ P → ∀ g ∈ Ine P ⊓ Gal F, r g = 1
  tr : ∀ P : Ideal Zb, P.IsMaximal → Off B P → (l : Zb) ∉ P → ∀ s, IsFrob F P s →
    (padicIntRepBaseChange r s⁻¹).val.trace = algebraMap ℚ_[l] (Ql l) (lam (a P : M))
  ine : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → (r '' (Ine P ⊓ Gal F : Subgroup AbsGaloisRat)).Finite
  crys : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∀ j, Ind j P →
    IsCrystallineRep (localGaloisSubgroup j F P) (pullbackToLocalGalois j (padicIntRepBaseChange r)) ∧
      HasHodgeTateWeightMultiset (localGaloisSubgroup j F P) (pullbackToLocalGalois j (padicIntRepBaseChange r)) 1 ({0, (u : ℤ)} : Multiset ℤ)

def AutomorphyRankTwoSystem : Prop := ∀ (F M N : Fld) [NumberField F] [IsTotallyReal F] [NumberField M] [NumberField N]
  (u : ℕ) (B : Finset ℕ) (a : Ideal Zb → 𝓞 M), Odd u → Pure2 F u B a → ¬ CMType F a →
  (∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime], C < l → (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → DecompositionGroupAt P ≤ Gal N) →
    ∀ lam : M →+* ℚ_[l], ∃ r : AbsGaloisRat → GL (Fin 2) ℤ_[l], Realises F u B a lam r) →
  ∀ σ : M →+* ℂ, ∃ φ : RamanujanSelberg.G F 2 → ℂ, RamanujanSelberg.IsCuspForm φ ∧
    (∀ τ : F →+* ℂ, RamanujanSelberg.HasInfinitesimalCharacter τ φ ({(u : ℂ) / 2, -((u : ℂ) / 2)} : Multiset ℂ)) ∧
    ∃ B' : Finset ℕ, ∀ (P : Ideal Zb) (v : HeightOneSpectrum (𝓞 F)), P.IsMaximal → Off B' P →
      v.asIdeal = P.under (𝓞 F) → ∃ z : Multiset ℂ, RamanujanSelberg.Sat v φ z ∧
        satakeHeckePolynomialNat u v z = frobPoly F u P (σ (a P : M))

end RankTwoAutomorphy
