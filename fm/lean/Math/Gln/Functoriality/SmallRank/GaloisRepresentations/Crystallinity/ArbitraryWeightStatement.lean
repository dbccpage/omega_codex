import Gln.Functoriality.SmallRank.GaloisRepresentations.Crystallinity.WeightZeroStatement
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
def IsResiduallyMultiplicityFree {l N : ℕ} [Fact l.Prime] (H : Subgroup G) (r : Rep N (Ol l)) : Prop := ∃ y : G →₀ kl l,
  (∀ g ∈ y.support, g ∈ H) ∧ (y.sum fun g c => c • (red r g).val).charpoly.Separable
def Rmf : Prop := ∀ (l N : ℕ) [Fact l.Prime] (H : Subgroup G) (r : Rep N (Ol l)), IsHom H r →
  (Irr H (red r) → IsResiduallyMultiplicityFree H r) ∧
  (∀ (ν : G → (Ol l)ˣ) (r' : Rep N (Ol l)), IsTw H ν r r' → (IsResiduallyMultiplicityFree H r ↔ IsResiduallyMultiplicityFree H r')) ∧
  (∀ H' ≤ H, (∀ g ∈ H, ∃ g' ∈ H', red r g' = red r g) → IsResiduallyMultiplicityFree H r → IsResiduallyMultiplicityFree H' r) ∧
  ∀ c : Fin (N + 1) → Rep 1 (Ol l), (∀ i, IsHom H (c i)) → (∀ i j, i ≠ j → ∃ g ∈ H, red (c i) g ≠ red (c j) g) → IsResiduallyMultiplicityFree H r →
    ∃ i, ∀ R : Rep (N + 1) (Ol l), (∀ g ∈ H, (R g).val =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks (r g).val 0 0 (c i g).val)) → IsResiduallyMultiplicityFree H R
def CrystallineLimitMultFree : Prop := ∀ (l : ℕ) [Fact l.Prime] (N b : ℕ) (k : Fld) [NumberField k] (P : Ideal Zb) (r : Rep N (Ol l)),
  P.IsMaximal → (l : Zb) ∈ P → 0 < N → IsRep (Gal k) r → AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) (gen r) → IsResiduallyMultiplicityFree (Gal k) r →
  (∀ m : ℕ, ∃ (J : Type) (_ : Fintype J) (ρ : J → Rep N (Ol l)) (D : Set G), D ⊆ Gal k ∧ (Gal k : Set G) ⊆ closure D ∧
    (∀ j, IsRep (Gal k) (ρ j) ∧ (IsResiduallyMultiplicityFree (Gal k) (ρ j) → TameTaylorWilesSystems.Box N b k P (ρ j))) ∧ ∀ Q : MvPolynomial D (Ol l),
      (∀ j, MvPolynomial.eval (fun g : D => (ρ j g).val.trace) Q = 0) →
      (l : Ol l) ^ m ∣ MvPolynomial.eval (fun g : D => (r g).val.trace) Q) → TameTaylorWilesSystems.Box N b k P r
def FsE : Prop := AllL fun k _ _ p _ ι => ∀ n (l l' : AlgebraicWeight₂ (A0 k n)) (D : DefiniteUnitaryForms₂ l) (D' : DefiniteUnitaryForms₂ l') Y (S T : Finset (Pl k)) lam w₀,
  UnitaryLift.Unr k → (∀ w ∈ ovP k p, cP w ≠ w ∧ w ∈ S) → w₀ ∈ ovP k p → w₀ ∉ T → (∀ w ∈ S, cP w ∈ S) →
  (∀ w ∈ T, w ∈ ovP k p ∧ cP w ∈ T) → (∀ i w, IsPlaceOfEmbedding ι i w → w ∈ T → wt l i = wt l' i) → IsIrreducibleSubrepresentation D.M Y → IsSphericalAtInertPlaces D.q D.M Y →
  D.Off Y S lam → (∀ w ∈ T, ∃ ρ, IsSplitLocalComponent D.q D.M Y w ρ ∧ ρ.Sph) → ∃ a : Ix (n + 1) S → Ol p, IsEv ι lam a ∧
    ∀ m : ℕ, ∃ (J : Type) (_ : Fintype J) (Y' : J → Submodule ℂ D'.M.Y) (lam' : J → Pl k → Multiset ℂ) (b : J → Ix (n + 1) S → Ol p),
      (∀ j, IsIrreducibleSubrepresentation D'.M (Y' j) ∧ IsSphericalAtInertPlaces D'.q D'.M (Y' j) ∧ (∃ ρ, IsSplitLocalComponent D'.q D'.M (Y' j) w₀ ρ ∧ AutomorphicRepresentationsGL.SC ρ) ∧ D'.Off (Y' j) S (lam' j) ∧
        (∀ w ∈ T, ∃ ρ, IsSplitLocalComponent D'.q D'.M (Y' j) w ρ ∧ ρ.Sph) ∧ IsEv ι (lam' j) (b j)) ∧
      ∀ Q, (∀ j, MvPolynomial.eval (b j) Q = 0) → (p : Ol p) ^ m ∣ MvPolynomial.eval a Q
def CrystallineFamilyArbitraryWeight : Prop := LocalInputs₃ → HeckePreservesSpherical → LocalTraceProperties → UnitarySpectralExpansion → SupercuspidalForcingCharacters → FsE
def EvG : Prop := ∀ n, 0 < n → ∃ k₀, 1 ≤ k₀ ∧ AllK fun E _ _ => IsLargeCMField E (n + 1 + 1) → 3 ≤ Fintype.card (AutomorphicRepresentationsGL.CP E) →
  ∀ (l : AlgebraicWeight₂ (A0 E n)) (l₁ : AlgebraicWeight₂ (A0 E 0)) (L : AlgebraicWeight₂ (A0 E (n + 1))) (D : DefiniteUnitaryForms₂ L) (i₀ i₁ : AutomorphicRepresentationsGL.CP E)
    (pos : AutomorphicRepresentationsGL.CP E → Fin (n + 1 + 1)) (W : UnitaryTraceComparison.Half E), i₀ ≠ i₁ → IsArithmeticProgressionAt k₀ (wt L) i₀ → IsArithmeticProgressionAt k₀ (wt L) i₁ →
  (∀ i, wt l i = sub (wt L i) {pos i}ᶜ (n + 1)) → (∀ i, wt l₁ i = sub (wt L i) {pos i} 1) →
  ∀ (P : Cusp E (Fin (n + 1))) (P₁ : Cusp E (Fin (0 + 1))), Coh l.a P → SphIn P → Coh l₁.a P₁ → SphIn P₁ →
  ∀ μ R, IsSplittingCharacter μ → UnrOff μ R → centralSignProduct W μ (n + 1) 1 * ∏ i, (-1 : ℂ) ^ (pos i : ℕ) = 1 →
  ∀ u, cP u ≠ u → u ∉ R → cP u ∉ R → (P.loc u).Sph → (P₁.loc u).Sph →
  ∃ Y, IsIrreducibleSubrepresentation D.M Y ∧ IsSphericalAtInertPlaces D.q D.M Y ∧ ∀ w, cP w ≠ w → w ∉ R → cP w ∉ R → w ≠ u → w ≠ cP u → (P.loc w).Sph → (P₁.loc w).Sph →
    ∃ ρ, IsSplitLocalComponent D.q D.M Y w ρ ∧ ρ.Sph ∧ AutomorphicTensorProduct.sat ρ = twistedParameterSum μ (n + 1) 1 w (AutomorphicTensorProduct.sat (P.loc w)) (AutomorphicTensorProduct.sat (P₁.loc w))
def EvenRankReduction : Prop := SpectralInputs → Key → Up → Down → ConjugatePlaceComponent → EvG
def ExistsCharactersOfWeight : Prop := AllK fun E _ _ => UnitaryLift.Unr E → ∀ (T : Finset (Pl E)) (a : (E →+* ℂ) → Fin 1 → ℤ) (m : ℕ),
  (∀ τ i, a (ComplexEmbedding.conjugate τ) i = -a τ i) → ∃ (χ κ : AutomorphicRepresentationsGL.Hecke E) (q : ℕ), q.Prime ∧ m < q ∧
    (∀ x, κ.χ x ^ q = 1) ∧ (∃ x, κ.χ x ≠ 1) ∧ ∀ i : ℕ, Coh a (χ.mul (κ.pow i)).cusp ∧ SphIn (χ.mul (κ.pow i)).cusp ∧
      ∀ w ∈ T, ((χ.mul (κ.pow i)).cusp.loc w).Sph
def Free {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (w : Pl k) : Prop :=
  ∃ i₀ i₁ : AutomorphicRepresentationsGL.CP k, i₀ ≠ i₁ ∧ ∀ w', IsPlaceOfEmbedding ι i₀ w' ∨ IsPlaceOfEmbedding ι i₁ w' → w' ≠ w ∧ w' ≠ cP w
def CrI : Prop := AllL fun k _ _ p _ ι => ∀ (E₀ : Fld) (M n : ℕ) (P : Cusp k (Fin (n + 1))) (l : AlgebraicWeight₂ (A0 k n)) (S : Set (Pl k))
  (r r' : Rep (n + 1) (Ol p)) (μ : AutomorphicRepresentationsGL.Hecke k) (R : Finset (Pl k)) (ν : G → (Ol p)ˣ), Even M → 0 < n → n ≤ M →
  IsLargeBaseField k E₀ (M + 1) p → Coh l.a P → SphIn P → S.Finite → AtS ι E₀ S (fun w => AutomorphicTensorProduct.sat (P.loc w)) r → IsResiduallyMultiplicityFree (Gal k) r → IsSplittingCharacter μ →
  UnrOff μ R → AtS ι E₀ S (fun w => {(SymplecticTransfer.qv w : ℂ) ^ (1 / 2 : ℂ) * ((μ.loc w (SymplecticTransfer.unif w) : ℂ))⁻¹}) (r1 ν) →
  IsTw (Gal k) (ν ^ (M - n)) r r' → ∀ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w), w ∈ ovP k p → w ∉ R → cP w ∉ R → (P.loc w).Sph →
    UnitarySimilitudeShimura.SplitE E₀ w → Free ι w →
    (∀ i, IsPlaceOfEmbedding ι i w ∨ IsPlaceOfEmbedding ι i (cP w) → 0 ≤ wt l i (Fin.last n) ∧ wt l i 0 + n ≤ M) → TameTaylorWilesSystems.Box (n + 1) M k v.P r'
def ArbitraryWeightCrystallinityReduction : Prop := SpectralInputs → Up → Down → ConjugatePlaceComponent → GaloisRepresentationsOfCuspForms → GaloisAlgebraicCharacter → ExistsCharactersOfWeight → EvG → FsK → FsE → CrystallineOfSupercuspidalPlace → Rmf → CrystallineLimitMultFree → CrI
def IsCrystallineInWeightRange {k : Fld} {p n : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (a : (k →+* ℂ) → Fin (n + 1) → ℤ) (P : Ideal Zb)
    (r : Rep (n + 1) (Ol p)) : Prop := PadicHodge.D.cris (n + 1) p k P r ∧ ∃ M : LocalLiftingRing.HodgeTateWeightFamily p, PadicHodge.D.dR (n + 1) p k P r M ∧
  ∀ j, LocalLiftingRing.Induces j P → ∀ h ∈ M j, a (ι.toRingHom.comp (j.comp (algebraMap k Qb))) (Fin.last n) ≤ h ∧
    h ≤ a (ι.toRingHom.comp (j.comp (algebraMap k Qb))) 0 + n
def CrystallineOverBaseField : Prop := AllL fun k _ _ p _ ι => ∀ (E₀ : Fld) (M n : ℕ) (P : Cusp k (Fin (n + 1))) a (S : Set (Pl k))
  (r : Rep (n + 1) (Ol p)), Even M → 0 < n → IsLargeBaseField k E₀ (M + 1) p → Coh a P → (∀ τ, a τ 0 - a τ (Fin.last n) + n ≤ M) → SphIn P →
  S.Finite → AtS ι E₀ S (fun w => AutomorphicTensorProduct.sat (P.loc w)) r → IsResiduallyMultiplicityFree (Gal k) r → ∀ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w), w ∈ ovP k p →
    (P.loc w).Sph → UnitarySimilitudeShimura.SplitE E₀ w → Free ι w → IsCrystallineInWeightRange ι a v.P r
def CrystallineOverBaseFieldOf : Prop := SpectralInputs → CharactersUnramifiedAtPlaces → ExistsHeckeCharacter → Rmf → CrI → CrystallineOverBaseField
def CrW : Prop := AllL fun k _ _ p _ ι => ∀ (n : ℕ) (P : Cusp k (Fin (n + 1))) a (r : Rep (n + 1) (Ol p)), 0 < n →
  P.IsRegularAlgebraicConjSelfDual → P.Wt a → IsRep (Gal k) r → AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) (gen r) → IsResiduallyMultiplicityFree (Gal k) r →
  (∀ᶠ w in cofinite, ∀ v : UnitarySimilitudeShimura.Over k w, UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P r (NormalizedHeckePolynomial (n + 1) w (AutomorphicTensorProduct.sat (P.loc w)))) →
  ∀ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w), w ∈ ovP k p → (P.loc w).Sph → IsCrystallineInWeightRange ι a v.P r
def CrystallinityFromBaseField₂ : Prop := QuadraticStepExistence → PlaceSplittingProperties → ConjugateSelfDualPolarisation → PlaceOfEmbeddingExists → Rmf → CrystallineOverBaseField → CrW
end Crystallinity
