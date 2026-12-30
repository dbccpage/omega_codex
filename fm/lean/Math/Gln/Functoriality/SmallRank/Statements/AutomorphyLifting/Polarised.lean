import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.Statement
import Gln.Functoriality.SmallRank.Statements.GaloisRepresentations.ConjugateSelfDual

open scoped NumberField Polynomial Matrix
open Polynomial NumberField IsDedekindDomain DworkFamily.St

noncomputable section
namespace AutomorphyLifting.LiftingStatements
abbrev LadicAlgClValuationRing (l : ℕ) [Fact l.Prime] : ValuationSubring (Ql l) := (Valued.v : Valuation (Ql l) NNReal).valuationSubring
abbrev ladicResidueField (l : ℕ) [Fact l.Prime] : Type := IsLocalRing.ResidueField (LadicAlgClValuationRing l)
variable {l n : ℕ} [Fact l.Prime]
def gen (r : AbsGaloisRat → GL (Fin n) (LadicAlgClValuationRing l)) : Rep l n := fun g => Matrix.GeneralLinearGroup.map (LadicAlgClValuationRing l).subtype (r g)
def red (r : AbsGaloisRat → GL (Fin n) (LadicAlgClValuationRing l)) : AbsGaloisRat → GL (Fin n) (ladicResidueField l) :=
  fun g => Matrix.GeneralLinearGroup.map (IsLocalRing.residue (LadicAlgClValuationRing l)) (r g)
structure Adequate (S : Set (GL (Fin n) (ladicResidueField l))) : Prop where
  h1 : ∀ c : GL (Fin n) (ladicResidueField l) → ladicResidueField l, (∀ g ∈ S, ∀ h ∈ S, c (g * h) = c g + c h) → ∀ g ∈ S, c g = 0
  h1_adjoint : ∀ c : GL (Fin n) (ladicResidueField l) → Matrix (Fin n) (Fin n) (ladicResidueField l),
    (∀ g ∈ S, ∀ h ∈ S, ∃ a : ladicResidueField l, c (g * h) = c g + g.val * c h * g⁻¹.val + a • 1) →
    ∃ X, ∀ g ∈ S, ∃ a : ladicResidueField l, c g = g.val * X * g⁻¹.val - X + a • 1
  span : Submodule.span (ladicResidueField l) {x | ∃ g ∈ S, ¬ l ∣ orderOf g ∧ x = g.val} = ⊤
def normalisedHeckePolynomial {F : Fld} [NumberField F] (n : ℕ) (v : HeightOneSpectrum (𝓞 F)) (a : Multiset ℂ) : ℂ[X] :=
  (a.map fun z => X - C ((Real.sqrt (RamanujanSelberg.q v) : ℂ) ^ (n - 1) * z)).prod
def Match {F : Fld} [NumberField F] (ι : Ql l ≃+* ℂ) (φ : RamanujanSelberg.G F n → ℂ) (ρ : Rep l n)
    (Rel : (Ql l)[X] → (Ql l)[X] → Prop) : Prop :=
  ∃ B : Finset ℕ, ∀ (P : Ideal Zb) (v : HeightOneSpectrum (𝓞 F)), P.IsMaximal → Off B P →
    v.asIdeal = P.under (𝓞 F) → ∃ a : Multiset ℂ, RamanujanSelberg.Sat v φ a ∧ ∀ s, IsFrob F P s →
      Rel (ρ s⁻¹).val.charpoly ((normalisedHeckePolynomial n v a).map ι.symm.toRingHom)
structure Hyp (F : Fld) [NumberField F] [IsCMField F] (ι : Ql l ≃+* ℂ) (f : RamanujanSelberg.Form F)
    (r : AbsGaloisRat → GL (Fin f.n) (LadicAlgClValuationRing l)) : Prop where
  reg : UnitaryTraceFormula.RegAlg f
  conjSelfDual₂ : UnitaryTraceFormula.ConjSelfDual f
  rep : IsRep F (gen r)
  pol : ∀ s : AbsGaloisRat, (∀ x : F, s (x : Qb) = ((IsCMField.complexConj F x : F) : Qb)) → ∃ X : GL (Fin f.n) (Ql l),
    ∀ g ∈ Gal F, (gen r (s * g * s⁻¹)).val = (eps l g)⁻¹ ^ (f.n - 1) • (X.val * (gen r g)⁻¹.val.transpose * X⁻¹.val)
  unr : ∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → ∀ g ∈ Ine P ⊓ Gal F, r g = 1
  cong : Match ι f.φ (gen r) fun p q => ∀ i, ‖p.coeff i - q.coeff i‖ < 1
  adequate₂ : Adequate (red r '' (Gal F ⊓ Gal (cyc l) : Subgroup AbsGaloisRat))
def Aut (F : Fld) [NumberField F] [IsCMField F] (ι : Ql l ≃+* ℂ) (u : ℕ) (ρ : Rep l n) : Prop :=
  ∃ (hn : 0 < n) (φ : RamanujanSelberg.G F n → ℂ) (h : RamanujanSelberg.IsCuspForm φ), UnitaryTraceFormula.ConjSelfDual ⟨n, hn, φ, h⟩ ∧
    (∀ τ : F →+* ℂ, RamanujanSelberg.HasInfinitesimalCharacter τ φ ((Multiset.range n).map fun k : ℕ => (u : ℂ) * (((n : ℂ) - 1) / 2 - k))) ∧
    Match ι φ ρ Eq

def AutomorphyLiftingFiniteInertia : Prop := ∀ (l u : ℕ) (a : ℤ) [Fact l.Prime] (F : Fld) [NumberField F] [IsCMField F] (ι : Ql l ≃+* ℂ)
  (f : RamanujanSelberg.Form F) (r : AbsGaloisRat → GL (Fin f.n) (LadicAlgClValuationRing l)), 1 < f.n → Odd u → ¬ l ∣ f.n * u →
  2 * a = ((f.n : ℤ) - 1) * (1 - u) → (l = 2 → ∀ z : Qb, z ^ 2 = -1 → z ∈ F) → Hyp F ι f r →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → (r '' (Ine P ⊓ Gal F : Subgroup AbsGaloisRat)).Finite) →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P →
    (∃ F' : Fld, F ≤ F' ∧ FiniteDimensional ℚ F' ∧ ∀ j, Ind j P → IsCrystallineRep (localGaloisSubgroup j F' P) (pullbackToLocalGalois j (gen r))) ∧
    ∀ j, Ind j P → IsDeRhamLocalRep (localGaloisSubgroup j F P) (pullbackToLocalGalois j (gen r)) ∧
      HasHodgeTateWeightMultiset (localGaloisSubgroup j F P) (pullbackToLocalGalois j (gen r)) 1 ((Multiset.range f.n).map fun k : ℕ => a + u * k)) →
  Aut F ι u (gen r)

def AutomorphyLiftingWeightZeroSplit : Prop := ∀ n : ℕ, ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (F : Fld) [NumberField F] [IsCMField F]
  (ι : Ql l ≃+* ℂ) (f : RamanujanSelberg.Form F) (r : AbsGaloisRat → GL (Fin f.n) (LadicAlgClValuationRing l)), f.n = n → 1 < n → C < l →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → DecompositionGroupAt P ≤ Gal F) → Hyp F ι f r →
  (∀ τ : F →+* ℂ, RamanujanSelberg.HasInfinitesimalCharacter τ f.φ ((Multiset.range n).map fun k : ℕ => ((n : ℂ) - 1) / 2 - k)) →
  (∀ v : HeightOneSpectrum (𝓞 F), (l : 𝓞 F) ∈ v.asIdeal → ∃ a, RamanujanSelberg.Sat v f.φ a) →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∀ j, Ind j P → IsCrystallineRep (localGaloisSubgroup j F P) (pullbackToLocalGalois j (gen r)) ∧
    IsDeRhamLocalRep (localGaloisSubgroup j F P) (pullbackToLocalGalois j (gen r)) ∧
    ∃ M : Multiset ℤ, HasHodgeTateWeightMultiset (localGaloisSubgroup j F P) (pullbackToLocalGalois j (gen r)) 1 M ∧ ∀ x ∈ M, 0 ≤ x ∧ x ≤ (n : ℤ) - 1) →
  Aut F ι 1 (gen r)

def Lift : Prop := AutomorphyLiftingFiniteInertia ∧ AutomorphyLiftingWeightZeroSplit
end AutomorphyLifting.LiftingStatements
