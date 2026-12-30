import Gln.Functoriality.SmallRank.Statements.FontaineMazur.LargeResidualImage
import Gln.Functoriality.SmallRank.Statements.AutomorphyLifting.RegularWeightMonodromy

open scoped NumberField Polynomial Matrix
open Polynomial NumberField IsDedekindDomain DworkFamily.St AutomorphyLifting.LiftingStatements

noncomputable section
namespace RankTwoAutomorphy

def modPCyclotomicCharacter (p : ℕ) [Fact p.Prime] (g : AbsGaloisRat) : ZMod p :=
  PadicInt.toZMod ((cyclotomicCharacter Qb p g.toRingEquiv : ℤ_[p]ˣ) : ℤ_[p])

def cyclotomicDetResidualKernel {p : ℕ} [Fact p.Prime] (F : Fld) (r : AbsGaloisRat → GL (Fin 2) (LadicAlgClValuationRing p)) : Set AbsGaloisRat :=
  {g | g ∈ Gal F ∧ ((modPCyclotomicCharacter p g).val : ladicResidueField p) * (red r g).val.det = 1}

def satakeHeckePolynomialInt {F : Fld} [NumberField F] (w : ℤ) (v : HeightOneSpectrum (𝓞 F)) (a : Multiset ℂ) : ℂ[X] :=
  (a.map fun z => X - C ((Real.sqrt (RamanujanSelberg.q v) : ℂ) ^ w * z)).prod

structure RegularWeightOddHypotheses {p : ℕ} [Fact p.Prime] (F : Fld) (w : ℤ) (μ : (Qb →+* Ql p) → Multiset ℤ)
    (r : AbsGaloisRat → GL (Fin 2) (LadicAlgClValuationRing p)) : Prop where
  rep : IsRep F (gen r)
  unr : ∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → ∀ g ∈ Ine P ⊓ Gal F, r g = 1
  odd : ∀ (ψ : Qb →+* ℂ) (c : AbsGaloisRat), (∀ x, ψ (c x) = starRingEnd ℂ (ψ x)) → (gen r c).val.det = -1
  det : ∃ N : ℕ, 0 < N ∧ ∀ g ∈ Gal F, ((gen r g).val.det * eps p g ^ w) ^ N = 1
  crys : IsPotentiallyCrystallineOfWeights F μ (gen r)
  sum : ∀ j, (μ j).sum = w
  big : HasBigResidualImage F r

def IsAutomorphicRegularWeight {p : ℕ} [Fact p.Prime] (F : Fld) [NumberField F] (ι : Ql p ≃+* ℂ) (w : ℤ)
    (μ : (Qb →+* Ql p) → Multiset ℤ) (r : AbsGaloisRat → GL (Fin 2) (LadicAlgClValuationRing p)) : Prop :=
  ∃ φ : RamanujanSelberg.G F 2 → ℂ, RamanujanSelberg.IsCuspForm φ ∧
    (∀ j : Qb →+* Ql p, RamanujanSelberg.HasInfinitesimalCharacter (ι.toRingHom.comp (j.comp (algebraMap F Qb))) φ
      ((μ j).map fun x : ℤ => (w : ℂ) / 2 - x)) ∧
    ∃ B : Finset ℕ, ∀ (P : Ideal Zb) (v : HeightOneSpectrum (𝓞 F)), P.IsMaximal → Off B P →
      v.asIdeal = P.under (𝓞 F) → ∃ a : Multiset ℂ, RamanujanSelberg.Sat v φ a ∧ ∀ s, IsFrob F P s →
        (gen r s⁻¹).val.charpoly.map ι.toRingHom = satakeHeckePolynomialInt w v a

def AutomorphyRegularFiniteInertia : Prop := ∀ (p : ℕ) [Fact p.Prime] (F : Fld) [NumberField F] [IsTotallyReal F] (ι : Ql p ≃+* ℂ) (w : ℤ)
  (μ : (Qb →+* Ql p) → Multiset ℤ) (r : AbsGaloisRat → GL (Fin 2) (LadicAlgClValuationRing p)), 7 ≤ p → RegularWeightOddHypotheses F w μ r →
  (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → (r '' (Ine P ⊓ Gal F : Subgroup AbsGaloisRat)).Finite) →
  IsAutomorphicRegularWeight F ι w μ r

def AutomorphyRegularLargePrime : Prop := ∃ C : ℕ, ∀ (p : ℕ) [Fact p.Prime] (F : Fld) [NumberField F] [IsTotallyReal F] (ι : Ql p ≃+* ℂ)
  (w : ℤ) (μ : (Qb →+* Ql p) → Multiset ℤ) (r : AbsGaloisRat → GL (Fin 2) (LadicAlgClValuationRing p)), C < p → RegularWeightOddHypotheses F w μ r →
  4 < (modPCyclotomicCharacter p '' cyclotomicDetResidualKernel F r).ncard →
  IsAutomorphicRegularWeight F ι w μ r

end RankTwoAutomorphy
