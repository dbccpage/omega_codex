import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDefinitions.ConjugatePlace
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingRings.LocalStatements
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.Defs
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
noncomputable section
namespace Crystallinity
def WeightZeroCongruence : Prop := AllL fun k _ _ p _ ι => ∀ n (l : AlgebraicWeight₂ (A0 k n)) (D : DefiniteUnitaryForms₂ l) Y (S : Finset (Pl k)) lam w₀, l.a = 0 →
  UnitaryLift.Unr k → w₀ ∈ ovP k p → cP w₀ ≠ w₀ → w₀ ∈ S → (∀ w ∈ S, cP w ∈ S) → IsIrreducibleSubrepresentation D.M Y → IsSphericalAtInertPlaces D.q D.M Y →
  D.Off Y S lam → ∃ a : Ix (n + 1) S → Ol p, IsEv ι lam a ∧
    ∀ m : ℕ, ∃ (J : Type) (_ : Fintype J) (Y' : J → Submodule ℂ D.M.Y) (lam' : J → Pl k → Multiset ℂ) (b : J → Ix (n + 1) S → Ol p),
      (∀ j, IsIrreducibleSubrepresentation D.M (Y' j) ∧ IsSphericalAtInertPlaces D.q D.M (Y' j) ∧ (∃ ρ, IsSplitLocalComponent D.q D.M (Y' j) w₀ ρ ∧ AutomorphicRepresentationsGL.SC ρ) ∧ D.Off (Y' j) S (lam' j) ∧
        IsEv ι (lam' j) (b j)) ∧ ∀ Q, (∀ j, MvPolynomial.eval (b j) Q = 0) → (p : Ol p) ^ m ∣ MvPolynomial.eval a Q
def WeightZeroCongruenceReduction : Prop := LocalInputs₃ → HeckePreservesSpherical → LocalTraceProperties → UnitarySpectralExpansion → SupercuspidalForcingCharacters → WeightZeroCongruence
def CrystallineOfSupercuspidalPlace : Prop := AllL fun k _ _ p _ ι => ∀ (E₀ : Fld) (n : ℕ) (P : Cusp k (Fin (n + 1))) (s : Pl k), UnitarySimilitudeShimura.Base k E₀ → UnitaryLift.Unr k →
  Even n → 0 < n → Coh 0 P → SphIn P → cP s ≠ s → AutomorphicRepresentationsGL.SC (P.loc s) →
  ∃ r : Rep (n + 1) (Ol p), AtS ι E₀ (ovP k p ∪ {w | ¬ (P.loc w).Sph}) (fun w => AutomorphicTensorProduct.sat (P.loc w)) r ∧
    ∀ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w), w ∈ ovP k p → UnitarySimilitudeShimura.SplitE E₀ w → (P.loc w).Sph → UnitarySimilitudeShimura.CrisBox n k v.P r
def CrD : Prop := AllL fun k _ _ p _ ι => ∀ (E₀ : Fld) n (l : AlgebraicWeight₂ (A0 k n)) (D : DefiniteUnitaryForms₂ l) Y (S S' : Set (Pl k)) lam
  (r : Rep (n + 1) (Ol p)), UnitarySimilitudeShimura.Base k E₀ → IsLargeCMField k (n + 1) → l.a = 0 → Even n → 0 < n → IsIrreducibleSubrepresentation D.M Y → IsSphericalAtInertPlaces D.q D.M Y →
  S.Finite → S'.Finite → D.Off Y S lam → AtS ι E₀ S' lam r → Irr (Gal k) (red r) →
  ∀ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w), w ∈ ovP k p → w ∉ S → UnitarySimilitudeShimura.SplitE E₀ w → (∃ w₀ ∈ ovP k p, w₀ ≠ w ∧ w₀ ≠ cP w) →
    UnitarySimilitudeShimura.CrisBox n k v.P r
def CrC : Prop := AllL fun k _ _ p _ ι => ∀ (n : ℕ) (P : Cusp k (Fin (n + 1))) (r : Rep (n + 1) (Ol p)), Even n → 0 < n →
  P.IsRegularAlgebraicConjSelfDual → P.Wt 0 → IsRep (Gal k) r → Irr (Gal k) (red r) →
  (∀ᶠ w in cofinite, ∀ v : UnitarySimilitudeShimura.Over k w, UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P r (NormalizedHeckePolynomial (n + 1) w (AutomorphicTensorProduct.sat (P.loc w)))) →
  ∀ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w), w ∈ ovP k p → (P.loc w).Sph → UnitarySimilitudeShimura.CrisBox n k v.P r
def CrystallineReductionToSupercuspidal : Prop := SpectralInputs → Up → ConjugatePlaceComponent → WeightZeroCongruence → CrystallineOfSupercuspidalPlace → CrD
def CrystallineCMReduction : Prop := SpectralInputs → Down → QuadraticStepExistence → RamifiedCuspidalBaseChange → PlaceSplittingProperties → ConjugateSelfDualPolarisation → CrD → CrC
end Crystallinity
end
end
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
noncomputable section
namespace Crystallinity
def IsArithmeticProgressionAt {E : Type} [Field E] {N : ℕ} (k₀ : ℕ) (l : Wt E N) (i : AutomorphicRepresentationsGL.CP E) : Prop :=
  ∃ (c : ℤ) (k : ℕ), k₀ ≤ k ∧ ∀ j : Fin N, l i j = c - ((k : ℤ) - 1) * j
def EvenRankOnePlaceProgression : Prop := ∀ n, Even (n + 1) → ∃ k₀, 1 ≤ k₀ ∧ AllK fun E _ _ => IsLargeCMField E (n + 1 + 1) → ∀ (l : AlgebraicWeight₂ (A0 E n)) (l₁ : AlgebraicWeight₂ (A0 E 0))
  (L : AlgebraicWeight₂ (A0 E (n + 1))) (D : DefiniteUnitaryForms₂ L) (i₀ : AutomorphicRepresentationsGL.CP E), IsArithmeticProgressionAt k₀ (wt L) i₀ → (∀ i j, wt L i j.succ = wt l i j) →
  (∀ i, wt l₁ i 0 = wt L i 0 + (n + 1)) →
  ∀ (P : Cusp E (Fin (n + 1))) (P₁ : Cusp E (Fin (0 + 1))), Coh l.a P → SphIn P → Coh l₁.a P₁ → SphIn P₁ →
  ∀ μ R, IsSplittingCharacter μ → UnrOff μ R → ∀ u, cP u ≠ u → u ∉ R → cP u ∉ R → (P.loc u).Sph → (P₁.loc u).Sph →
  ∃ Y, IsIrreducibleSubrepresentation D.M Y ∧ IsSphericalAtInertPlaces D.q D.M Y ∧ ∀ w, cP w ≠ w → w ∉ R → cP w ∉ R → w ≠ u → w ≠ cP u → (P.loc w).Sph → (P₁.loc w).Sph →
    ∃ ρ, IsSplitLocalComponent D.q D.M Y w ρ ∧ ρ.Sph ∧ AutomorphicTensorProduct.sat ρ = twistedParameterSum μ (n + 1) 1 w (AutomorphicTensorProduct.sat (P.loc w)) (AutomorphicTensorProduct.sat (P₁.loc w))
def EvenRankOnePlaceProgressionReduction : Prop := SpectralInputs → Key → Up → Down → ConjugatePlaceComponent → EvenRankOnePlaceProgression
def IsPlaceOfEmbedding {k : Fld} [NumberField k] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (i : AutomorphicRepresentationsGL.CP k) (w : Pl k) : Prop :=
  ∀ x : 𝓞 k, x ∈ w.asIdeal ↔ ‖ι.symm (AutomorphicRepresentationsGL.coE i (x : k))‖ < 1
def PlaceOfEmbeddingExists : Prop := AllL fun k _ _ p _ ι => ∀ w ∈ ovP k p, ∃ i, IsPlaceOfEmbedding ι i w ∨ IsPlaceOfEmbedding ι i (cP w)
def FsK : Prop := AllL fun k _ _ p _ ι => ∀ n (l l' : AlgebraicWeight₂ (A0 k n)) (D : DefiniteUnitaryForms₂ l) (D' : DefiniteUnitaryForms₂ l') Y (S : Finset (Pl k)) lam w₀,
  UnitaryLift.Unr k → (∀ w ∈ ovP k p, cP w ≠ w) → w₀ ∈ ovP k p → w₀ ∈ S → (∀ w ∈ S, cP w ∈ S) →
  (∀ i, (wt l i = 0 ∧ wt l' i = 0) ∨ ∀ w, IsPlaceOfEmbedding ι i w → w ∈ S) → IsIrreducibleSubrepresentation D.M Y → IsSphericalAtInertPlaces D.q D.M Y →
  D.Off Y S lam → ∃ a : Ix (n + 1) S → Ol p, IsEv ι lam a ∧
    ∀ m : ℕ, ∃ (J : Type) (_ : Fintype J) (Y' : J → Submodule ℂ D'.M.Y) (lam' : J → Pl k → Multiset ℂ) (b : J → Ix (n + 1) S → Ol p),
      (∀ j, IsIrreducibleSubrepresentation D'.M (Y' j) ∧ IsSphericalAtInertPlaces D'.q D'.M (Y' j) ∧ (∃ ρ, IsSplitLocalComponent D'.q D'.M (Y' j) w₀ ρ ∧ AutomorphicRepresentationsGL.SC ρ) ∧ D'.Off (Y' j) S (lam' j) ∧
        IsEv ι (lam' j) (b j)) ∧ ∀ Q, (∀ j, MvPolynomial.eval (b j) Q = 0) → (p : Ol p) ^ m ∣ MvPolynomial.eval a Q
def SpectralExpansionReductionWeightZero : Prop := LocalInputs₃ → HeckePreservesSpherical → LocalTraceProperties → UnitarySpectralExpansion → SupercuspidalForcingCharacters → FsK
def CrystallineLimitOfResiduallyIrreducible : Prop := ∀ (l : ℕ) [Fact l.Prime] (N b : ℕ) (k : Fld) [NumberField k] (P : Ideal Zb) (r : Rep N (Ol l)),
  P.IsMaximal → (l : Zb) ∈ P → 0 < N → IsRep (Gal k) r → Irr (Gal k) (red r) →
  (∀ m : ℕ, ∃ (J : Type) (_ : Fintype J) (ρ : J → Rep N (Ol l)) (D : Set G), D ⊆ Gal k ∧ (Gal k : Set G) ⊆ closure D ∧
    (∀ j, IsRep (Gal k) (ρ j) ∧ (Irr (Gal k) (red (ρ j)) → TameTaylorWilesSystems.Box N b k P (ρ j))) ∧ ∀ Q : MvPolynomial D (Ol l),
      (∀ j, MvPolynomial.eval (fun g : D => (ρ j g).val.trace) Q = 0) →
      (l : Ol l) ^ m ∣ MvPolynomial.eval (fun g : D => (r g).val.trace) Q) → TameTaylorWilesSystems.Box N b k P r
def CrystallineLimitWithCharacter : Prop := ∀ (l : ℕ) [Fact l.Prime] (N b : ℕ) (k : Fld) [NumberField k] (P : Ideal Zb) (r : Rep N (Ol l))
  (c : Rep 1 (Ol l)), P.IsMaximal → (l : Zb) ∈ P → 2 ≤ N → IsRep (Gal k) r → IsRep (Gal k) c → Irr (Gal k) (red r) →
  (∀ m : ℕ, ∃ (J : Type) (_ : Fintype J) (ρ : J → Rep (N + 1) (Ol l)) (D : Set G), D ⊆ Gal k ∧ (Gal k : Set G) ⊆ closure D ∧
    (∀ j, IsRep (Gal k) (ρ j) ∧ TameTaylorWilesSystems.Box (N + 1) b k P (ρ j)) ∧ ∀ Q : MvPolynomial D (Ol l),
      (∀ j, MvPolynomial.eval (fun g : D => (ρ j g).val.trace) Q = 0) →
      (l : Ol l) ^ m ∣ MvPolynomial.eval (fun g : D => (r g).val.trace + (c g).val.trace) Q) → TameTaylorWilesSystems.Box N b k P r
def IsTw {l N : ℕ} [Fact l.Prime] (H : Subgroup G) (ν : G → (Ol l)ˣ) (r r' : Rep N (Ol l)) : Prop :=
  ∀ g ∈ H, (r' g).val = (ν g : Ol l) • (r g).val
def TwBox : Prop := ∀ (l : ℕ) [Fact l.Prime] (N : ℕ) (k : Fld) [NumberField k] (P : Ideal Zb) (r r' s s' : Rep N (Ol l))
  (ν : G → (Ol l)ˣ), P.IsMaximal → (l : Zb) ∈ P → 0 < N → IsRep (Gal k) r → PadicHodge.cris 1 l k P (r1 ν) →
  IsTw (Gal k) ν r r' → IsTw (Gal k) ν s s' →
  (∀ g ∈ Gal k, eps l g ^ (N - 1) • (gen s g).val = ((gen r g)⁻¹).valᵀ) →
  TameTaylorWilesSystems.Box N N k P r' → TameTaylorWilesSystems.Box N N k P s' → TameTaylorWilesSystems.Box N (N - 1) k P r
def CrT : Prop := AllL fun k _ _ p _ ι => ∀ (E₀ : Fld) (n : ℕ) (P : Cusp k (Fin (n + 1))) (S : Set (Pl k)) (r r' : Rep (n + 1) (Ol p))
  (μ : AutomorphicRepresentationsGL.Hecke k) (R : Finset (Pl k)) (ν : G → (Ol p)ˣ), Odd n → IsLargeBaseField k E₀ (n + 1) p → Coh 0 P → SphIn P → S.Finite →
  AtS ι E₀ S (fun w => AutomorphicTensorProduct.sat (P.loc w)) r → Irr (Gal k) (red r) → IsSplittingCharacter μ → UnrOff μ R →
  AtS ι E₀ S (fun w => {(SymplecticTransfer.qv w : ℂ) ^ (1 / 2 : ℂ) * ((μ.loc w (SymplecticTransfer.unif w) : ℂ))⁻¹}) (r1 ν) → IsTw (Gal k) ν r r' →
  ∀ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w), w ∈ ovP k p → w ∉ R → cP w ∉ R → (P.loc w).Sph → UnitarySimilitudeShimura.SplitE E₀ w →
    (∃ w₀ ∈ ovP k p, w₀ ≠ w ∧ w₀ ≠ cP w) → TameTaylorWilesSystems.Box (n + 1) (n + 1) k v.P r'
def WeightZeroCrystallinityReduction : Prop := SpectralInputs → Up → Down → ConjugatePlaceComponent → GaloisRepresentationsOfCuspForms → GaloisAlgebraicCharacter → ExistsHeckeCharacter → EvenRankOnePlaceProgression → FsK → PlaceOfEmbeddingExists → CrystallineOfSupercuspidalPlace → CrystallineLimitOfResiduallyIrreducible → CrystallineLimitWithCharacter → CrT
def CrB : Prop := AllL fun k _ _ p _ ι => ∀ (E₀ : Fld) (n : ℕ) (P : Cusp k (Fin (n + 1))) (S : Set (Pl k)) (r : Rep (n + 1) (Ol p)),
  Odd n → IsLargeBaseField k E₀ (n + 1) p → Coh 0 P → SphIn P → S.Finite → AtS ι E₀ S (fun w => AutomorphicTensorProduct.sat (P.loc w)) r →
  Irr (Gal k) (red r) → ∀ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w), w ∈ ovP k p → (P.loc w).Sph → UnitarySimilitudeShimura.SplitE E₀ w →
    (∃ w₀ ∈ ovP k p, w₀ ≠ w ∧ w₀ ≠ cP w) → UnitarySimilitudeShimura.CrisBox n k v.P r
def CrystallineBoxReduction : Prop := SpectralInputs → CharactersUnramifiedAtPlaces → TwBox → CrT → CrB
def CrystallineEvenRankCM : Prop := AllL fun k _ _ p _ ι => ∀ (n : ℕ) (P : Cusp k (Fin (n + 1))) (r : Rep (n + 1) (Ol p)), Odd n →
  P.IsRegularAlgebraicConjSelfDual → P.Wt 0 → IsRep (Gal k) r → Irr (Gal k) (red r) →
  (∀ᶠ w in cofinite, ∀ v : UnitarySimilitudeShimura.Over k w, UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P r (NormalizedHeckePolynomial (n + 1) w (AutomorphicTensorProduct.sat (P.loc w)))) →
  ∀ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w), w ∈ ovP k p → (P.loc w).Sph → UnitarySimilitudeShimura.CrisBox n k v.P r
def TOW : Prop := QuadraticStepExistence → PlaceSplittingProperties → ConjugateSelfDualPolarisation → CrB → CrystallineEvenRankCM
end Crystallinity
end
end
