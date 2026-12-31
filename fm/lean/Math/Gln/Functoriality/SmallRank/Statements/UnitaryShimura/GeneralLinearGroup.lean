import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.HeckePolynomials
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.Basic
open NumberField IsDedekindDomain Polynomial
open scoped Classical
noncomputable section
namespace UnitarySimilitudeShimura
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp)
def ScAt {k : Fld} [NumberField k] [IsCMField k] {N : ℕ} (π : Cusp k (Fin N)) (l : ℕ) (s : AutomorphicTensorProduct.Pl k) : Prop :=
  AutomorphicTensorProduct.Split s ∧ AutomorphicRepresentationsGL.SC (π.loc s) ∧ (l : 𝓞 k) ∉ s.asIdeal
def ExistsPlaceOverOtherPrime {k : Fld} [NumberField k] [IsCMField k] {N : ℕ} (π : Cusp k (Fin N)) (l : ℕ) (P : Ideal Zb) : Prop :=
  ∃ s, ScAt π l s ∧ ∀ p : ℕ, p.Prime → (p : Zb) ∈ P → (p : 𝓞 k) ∉ s.asIdeal
structure LocalGaloisConditions {k : Fld} [NumberField k] {N : ℕ} (π : Cusp k (Fin N)) {l : ℕ} [Fact l.Prime]
    (ι : Ql l ≃+* ℂ) (r : Rep N (Ol l)) (P : Ideal Zb) (hP : P.IsMaximal) : Prop where
  u : (l : Zb) ∉ P → (π.loc (ptP k inferInstance P hP).v).Sph → HasFrobeniusCharpoly ι k P r
    ((AutomorphicTensorProduct.sat (π.loc (ptP k inferInstance P hP).v)).map fun a =>
      X - C ((SymplecticTransfer.qv (ptP k inferInstance P hP).v : ℂ) ^ ((N - 1) / 2) * a)).prod
  ps : (l : Zb) ∉ P → ∀ ξ : Fin N → BaseChangeAndInduction.Chr (ptP k inferInstance P hP), (∀ i, Continuous (ξ i)) →
    supp (cl (x := ptP k inferInstance P hP) (π.loc (ptP k inferInstance P hP).v)) =
      Finset.univ.val.map (fun i => BaseChangeAndInduction.ch (ξ i)) → (∀ i j, ξ i ≠ ξ j * BaseChangeAndInduction.nu _ 1) →
    (∃ e, 0 < e ∧ ∀ g ∈ Ine P ⊓ Gal k, r g ^ e = 1) ∧ ∀ g : (ptP k inferInstance P hP).W,
      ι (gen r g).val.trace = ∑ i, chQ (ptP k inferInstance P hP) (ξ i * BaseChangeAndInduction.nu _ ((1 - (N : ℂ)) / 2)) g
  cr : (l : Zb) ∈ P → π.Wt 0 → (π.loc (ptP k inferInstance P hP).v).Sph → CrisBox (N - 1) k P r
def GaloisRepOfCuspidalGL : Prop := ∀ (k E₀ : Fld) [NumberField k] [IsCMField k] (N : ℕ) (π : Cusp k (Fin N)) (l : ℕ)
  [Fact l.Prime] (ι : Ql l ≃+* ℂ), Base k E₀ → AutomorphicTensorProduct.IsUnramifiedCMField k → Odd N → 1 < N → π.IsRegularAlgebraicConjSelfDual →
  (∀ w, AutomorphicTensorProduct.Split w ∨ (π.loc w).Sph) → (∃ s, ScAt π l s) →
  (π.Wt 0 ∨ ∀ w : AutomorphicTensorProduct.Pl k, (l : 𝓞 k) ∈ w.asIdeal → AutomorphicTensorProduct.Split w) →
  ∃ r : Rep N (Ol l), IsRep (Gal k) r ∧ IsSemisimpleOn₂ (Gal k) (gen r) ∧ IsConjugateSelfDual k r ∧ ∀ P hP, ExistsPlaceOverOtherPrime π l P → LocalGaloisConditions π ι r P hP
end UnitarySimilitudeShimura
