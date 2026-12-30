import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.GeneralLinearGroup
import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.Pseudocharacters
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.LocalFactorsOnClasses
open NumberField IsDedekindDomain Polynomial
open scoped Classical
noncomputable section
namespace UnitarySimilitudeShimura
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement
structure Adm (k E₀ : Fld) [NumberField k] [IsCMField k] {N : ℕ} (π : Cusp k (Fin N)) (l : ℕ) : Prop where
  base : Base k E₀
  unr : AutomorphicTensorProduct.IsUnramifiedCMField k
  odd : Odd N
  one : 1 < N
  ra : π.IsRegularAlgebraicConjSelfDual
  sph : ∀ w, AutomorphicTensorProduct.Split w ∨ (π.loc w).Sph
  sc : ∃ s, ScAt π l s
  wt : π.Wt 0 ∨ ∀ w : AutomorphicTensorProduct.Pl k, (l : 𝓞 k) ∈ w.asIdeal → AutomorphicTensorProduct.Split w
def GaloisRepAtSplitPlaces₂ : Prop := ∀ (k E₀ : Fld) [NumberField k] [IsCMField k] (N : ℕ) (π : Cusp k (Fin N)) (l : ℕ)
  [Fact l.Prime] (ι : Ql l ≃+* ℂ), Adm k E₀ π l →
  ∃ r : Rep N (Ol l), IsRep (Gal k) r ∧ IsSemisimpleOn₂ (Gal k) (gen r) ∧ IsConjugateSelfDual k r ∧ ∀ P hP, ExistsPlaceOverOtherPrime π l P →
    SplitE (k := k) E₀ (ptP k inferInstance P hP).v → (π.loc (ptP k inferInstance P hP).v).Sph →
    ((l : Zb) ∉ P → HasFrobeniusCharpoly ι k P r ((AutomorphicTensorProduct.sat (π.loc (ptP k inferInstance P hP).v)).map fun a =>
      X - C ((SymplecticTransfer.qv (ptP k inferInstance P hP).v : ℂ) ^ ((N - 1) / 2) * a)).prod) ∧
    ((l : Zb) ∈ P → π.Wt 0 → CrisBox (N - 1) k P r)
def StQ : Prop := ∀ (k E₀ : Fld) [NumberField k] [IsCMField k] (R : Finset ℕ), Base k E₀ → AutomorphicTensorProduct.IsUnramifiedCMField k →
  (∀ p ∈ R, p.Prime) → ∃ (E₁ k' : Fld) (_ : NumberField k') (_ : IsCMField k') (s σ η : _)
    (c : CycExt k k' 2 s σ η), Base k' E₁ ∧ AutomorphicTensorProduct.IsUnramifiedCMField k' ∧ ∀ p ∈ R,
      (∀ w : AutomorphicTensorProduct.Pl k, (p : 𝓞 k) ∈ w.asIdeal → AutomorphicTensorProduct.SplitIn c.le w) ∧
      (∀ w : AutomorphicTensorProduct.Pl k', (p : 𝓞 k') ∈ w.asIdeal → SplitE E₁ w) ∧
      ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → loc k P ≤ Gal k'
def BaseChangePreservesAdmissible : Prop := ∀ (k E₀ : Fld) [NumberField k] [IsCMField k] (N : ℕ) (π : Cusp k (Fin N)) (l : ℕ)
  (h : Adm k E₀ π l), π.Unitary ∧ {s | ScAt π l s}.Finite ∧
  ∀ (k' E₁ : Fld) [NumberField k'] [IsCMField k'] (d : ℕ) t σ η (c : CycExt k k' d t σ η), d.Prime →
    Base k' E₁ → AutomorphicTensorProduct.IsUnramifiedCMField k' → (∃ s, ScAt π l s ∧ AutomorphicTensorProduct.SplitIn c.le s) →
    ∃ π' : Cusp k' (Fin N), Adm k' E₁ π' l ∧ (π.Wt 0 → π'.Wt 0) ∧
      AutomorphicTensorProduct.WBC c.le {AutomorphicTensorProduct.cf π (lt_trans one_pos h.one)} {AutomorphicTensorProduct.cf π' (lt_trans one_pos h.one)} ∧
      ∀ s', ScAt π l (AutomorphicTensorProduct.und c.le s') → AutomorphicTensorProduct.SplitIn c.le (AutomorphicTensorProduct.und c.le s') → ScAt π' l s'
end UnitarySimilitudeShimura
