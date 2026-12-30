import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDefinitions.AscentDescent
import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.Congruences
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula TR
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula
def AnisotropicFrameExistence : Prop := LocalInputs₃ → ForallCMFields fun E _ _ _ => UnitaryLift.Unr E → 2 ≤ Fintype.card (AutomorphicRepresentationsGL.CP E) → ∀ b, Even b → 0 < b →
  ∃ (𝔅 : Type) (_ : Ring 𝔅) (_ : Algebra E 𝔅) (_ : StarRing 𝔅) (_ : StarModule E 𝔅) (_ : FiniteDimensional E 𝔅)
    (A : Arc (E := E) 𝔅 (b + 1)) (q : HermitianMatrixFrame A), Emb A ∧ ∃ i₀, A.p i₀ = 1 ∧ (∃ i, i ≠ i₀) ∧ ∀ i ≠ i₀, ∀ p, A.sg i p = 1
def AnisotropicCocompactness : Prop := LocalInputs₃ → ForallUnitaryMatrixModels fun E _ _ _ N 𝔅 _ _ _ _ _ A q => (∃ i, ∀ p, A.sg i p = 1) →
  ∃ Q : Set (A.ArchimedeanUnitaryProduct × UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅), IsCompact Q ∧ ∀ x : A.ArchimedeanUnitaryProduct × UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅, ∃ (b : UnitarySubgroupOfUnits 𝔅) (y : A.ArchimedeanUnitaryProduct × UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅), y ∈ Q ∧
    (∀ i, (x.1 i).1 = A.gl i b.1 * (y.1 i).1) ∧ x.2 = rationalUnitaryInclusion b * y.2
def AnisotropicLatticeDatum₂ : Prop := LocalInputs₃ → AnisotropicCocompactness → FiniteLevelHarmonicStatement → ForallUnitaryMatrixModels fun E _ _ _ N 𝔅 _ _ _ _ _ A q => (∃ i, ∀ p, A.sg i p = 1) → ∀ (l : AlgebraicWeight₂ A)
  [LG A.ArchimedeanUnitaryProduct] [LG (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅)] (ι κ δ : Type) [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] [Fintype δ] [DecidableEq δ]
  (S : Sym A.ArchimedeanUnitaryProduct (A.I → Matrix (Fin N) (Fin N) ℂ) ι κ) (w : S.CoefficientSystem δ), UnitarySymmetricSpaceAlgebraic A.sg l.ξ S w → (∀ x i, S.r x i = (x i).1.val) →
  ∃ g : Glob A.ArchimedeanUnitaryProduct (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅), UnitarySetting A g S w (fun i x => (l.ξ i x).trace) ∧ g.SmoothedCuspFormsBounded₃ S ∧ g.𝒩 = ∅ ∧ (∀ x, g.θ x = x) ∧
    (∀ Zs, g.π.IrrSub Zs → ∃ X : SymplecticTransfer.URep A.ArchimedeanUnitaryProduct, IsIrreducibleUnitaryRep X ∧ IsArchComponent g X Zs ∧ ∀ j, ∃ Y : SymplecticTransfer.URep (UnitaryWhittaker.UC (A.S j)), IsIrreducibleUnitaryRep Y ∧
      (⨆ T ∈ BoundedIntertwiners Y ((ur X).comp (MonoidHom.mulSingle (fun i => UnitaryWhittaker.UC (A.S i)) j)
        (continuous_mulSingle (A := fun i => UnitaryWhittaker.UC (A.S i)) j)) (MonoidHom.id _),
        LinearMap.range T.toLinearMap).topologicalClosure = ⊤) ∧
    ∀ M i I, IsHarm g w 1 M i I → ∀ Zs X, g.π.IrrSub Zs → IsIrreducibleUnitaryRep X → IsArchComponent g X Zs → ∀ D : ℕ,
      (∀ c, IsHarmonicInvariantCochain w (ur X) c → ∀ p, p.1.card ≠ D → c p = 0) → ∀ y, (∀ p, i y p ∈ Zs) → ∀ p, p.1.card ≠ D → i y p = 0
def IsArithmeticProgressionWeight {E : Type} [Field E] {N : ℕ} (k₀ : ℕ) (l : Wt E N) : Prop :=
  ∀ i, ∃ (c : ℤ) (k : ℕ), k₀ ≤ k ∧ ∀ j : Fin N, l i j = c - ((k : ℤ) - 1) * j
def EulerPoincareTraceIsTrace₂ : Prop := ∀ b, Even b → ∃ k₀, 1 ≤ k₀ ∧ ForallCMAlgebraFrames fun E _ _ N 𝔅 _ _ _ _ _ A q => N = b + 1 → Emb A →
  (∃ i₀, A.p i₀ = 1 ∧ (∃ i, i ≠ i₀) ∧ ∀ i ≠ i₀, ∀ p, A.sg i p = 1) → ∀ l : AlgebraicWeight₂ A, IsArithmeticProgressionWeight k₀ (wt l) → ∃ M, TrU M l
def AnisotropicExpansionOfInputs : Prop := LocalInputs₃ → AnisotropicLatticeDatum₂ → AnisotropicCocompactness → EulerPoincareTraceIsTrace₂
def CharactersUnramifiedAtPlaces : Prop := ForallCMFields fun E _ _ _ => UnitaryLift.Unr E → ∀ T : Finset (Pl E), ∃ (μ : AutomorphicRepresentationsGL.Hecke E) (R : Finset (Pl E)), IsSplittingCharacter μ ∧
  UnrOff μ R ∧ Disjoint R T
def ExistsHeckeCharacter : Prop := AllK fun E _ _ => UnitaryLift.Unr E → ∀ (T : Finset (Pl E)) (a : (E →+* ℂ) → Fin 1 → ℤ),
  (∀ τ i, a (ComplexEmbedding.conjugate τ) i = -a τ i) → ∃ P P' : Cusp E (Fin 1), P ≠ P' ∧ Coh a P ∧ Coh a P' ∧ SphIn P ∧
    SphIn P' ∧ ∀ w ∈ T, (P.loc w).Sph ∧ (P'.loc w).Sph
def EvenRankOccurrence : Prop := ∀ n, Even (n + 1) → ∃ k₀, 1 ≤ k₀ ∧ AllK fun E _ _ => IsLargeCMField E (n + 1 + 1) → ∀ (l : AlgebraicWeight₂ (A0 E n)) (l₁ : AlgebraicWeight₂ (A0 E 0))
  (L : AlgebraicWeight₂ (A0 E (n + 1))) (D : DefiniteUnitaryForms₂ L), IsArithmeticProgressionWeight k₀ (wt L) → (∀ i j, wt L i j.succ = wt l i j) → (∀ i, wt l₁ i 0 = wt L i 0 + (n + 1)) →
  ∀ (P : Cusp E (Fin (n + 1))) (P₁ : Cusp E (Fin (0 + 1))), Coh l.a P → SphIn P → Coh l₁.a P₁ → SphIn P₁ →
  ∀ μ R, IsSplittingCharacter μ → UnrOff μ R → ∀ u, cP u ≠ u → u ∉ R → cP u ∉ R → (P.loc u).Sph → (P₁.loc u).Sph →
  ∃ Y, IsIrreducibleSubrepresentation D.M Y ∧ IsSphericalAtInertPlaces D.q D.M Y ∧ ∀ w, cP w ≠ w → w ∉ R → cP w ∉ R → w ≠ u → w ≠ cP u → (P.loc w).Sph → (P₁.loc w).Sph →
    ∃ ρ, IsSplitLocalComponent D.q D.M Y w ρ ∧ ρ.Sph ∧ AutomorphicTensorProduct.sat ρ = twistedParameterSum μ (n + 1) 1 w (AutomorphicTensorProduct.sat (P.loc w)) (AutomorphicTensorProduct.sat (P₁.loc w))
def EvenRankOccurrenceOfInputs : Prop := SpectralInputs → Key → Up → Down → AnisotropicFrameExistence → EulerPoincareTraceIsTrace₂ → EvenRankOccurrence
def SupercuspidalForcingCharacters : Prop := LocalOrbitalIntegralBasics → ForallNumberFieldPlaces fun E _ _ w => ∀ (N p k₀ : ℕ), 0 < N → p.Prime → (p : 𝓞 E) ∈ w.asIdeal →
  ∃ (U : Subgroup (GLv (Fin N) w)) (k : ℕ) (χ : U →* Multiplicative (ZMod (p ^ k))), k₀ ≤ k ∧ U ≤ PrincipalCongruenceSubgroup₆ w N k₀ ∧
    IsOpen (U : Set (GLv (Fin N) w)) ∧ IsOpen (χ.ker.map U.subtype : Set (GLv (Fin N) w)) ∧
    (∀ u ∈ U, IsOfFinOrder u → u = 1) ∧ ∀ ψ : Multiplicative (ZMod (p ^ k)) →* ℂˣ, ψ ≠ 1 → ∀ ρ : Rp (GLv (Fin N) w), ρ.Good →
      (∃ y, y ≠ 0 ∧ ∀ u : U, ρ.π u y = (ψ (χ u) : ℂ) • y) → AutomorphicRepresentationsGL.SC ρ
section gal
variable {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ)
def NormalizedHeckePolynomial (N : ℕ) (w : Pl k) (s : Multiset ℂ) : ℂ[X] := (s.map fun α => X - C ((SymplecticTransfer.qv w : ℂ) ^ (((N : ℂ) - 1) / 2) * α)).prod
abbrev Ix (N : ℕ) (S : Finset (Pl k)) : Type := {w : Pl k // w ∉ S ∧ cP w ≠ w} × Fin (N + 1)
def IsEv {N : ℕ} {S : Finset (Pl k)} (lam : Pl k → Multiset ℂ) (a : Ix N S → Ol p) : Prop :=
  ∀ x, (lam x.1.1).card = N ∧ ι (a x) = ev x.1.1 N x.2 (lam x.1.1)
def AtS {N : ℕ} (E₀ : Fld) (S : Set (Pl k)) (lam : Pl k → Multiset ℂ) (r : Rep N (Ol p)) : Prop := IsRep (Gal k) r ∧
  AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) (gen r) ∧ ∀ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w), w ∉ S → UnitarySimilitudeShimura.SplitE E₀ w → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P r (NormalizedHeckePolynomial N w (lam w))
def ovP (k : Fld) [NumberField k] (p : ℕ) : Set (Pl k) := {w | (p : 𝓞 k) ∈ w.asIdeal}
variable {n : ℕ} {l : AlgebraicWeight₂ (A0 k n)} (D : DefiniteUnitaryForms₂ l)
def DefiniteUnitaryForms₂.Off (Y : Submodule ℂ D.M.Y) (S : Set (Pl k)) (lam : Pl k → Multiset ℂ) : Prop :=
  ∀ w ∉ S, cP w ≠ w → ∃ ρ, IsSplitLocalComponent D.q D.M Y w ρ ∧ ρ.Sph ∧ AutomorphicTensorProduct.sat ρ = lam w
end gal
def AllL (P : ∀ (k : Fld) [NumberField k] [IsCMField k] (p : ℕ) [Fact p.Prime], (Ql p ≃+* ℂ) → Prop) : Prop :=
  ∀ (k : Fld) [NumberField k] [IsCMField k] (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ), P k p ι
def SupercuspidalCongruences : Prop := AllL fun k _ _ p _ ι => ∀ n (l l' : AlgebraicWeight₂ (A0 k n)) (D : DefiniteUnitaryForms₂ l) (D' : DefiniteUnitaryForms₂ l') Y (S : Finset (Pl k)) lam w₀,
  UnitaryLift.Unr k → (∀ w ∈ ovP k p, cP w ≠ w ∧ w ∈ S) → w₀ ∈ ovP k p → (∀ w ∈ S, cP w ∈ S) → IsIrreducibleSubrepresentation D.M Y → IsSphericalAtInertPlaces D.q D.M Y →
  D.Off Y S lam → ∃ a : Ix (n + 1) S → Ol p, IsEv ι lam a ∧
    (∃ E' : IntermediateField ℚ_[p] (Ql p), FiniteDimensional ℚ_[p] E' ∧ ∀ x, (a x : Ql p) ∈ E') ∧
    ∀ m : ℕ, ∃ (J : Type) (_ : Fintype J) (Y' : J → Submodule ℂ D'.M.Y) (lam' : J → Pl k → Multiset ℂ) (b : J → Ix (n + 1) S → Ol p),
      (∀ j, IsIrreducibleSubrepresentation D'.M (Y' j) ∧ IsSphericalAtInertPlaces D'.q D'.M (Y' j) ∧ (∃ ρ, IsSplitLocalComponent D'.q D'.M (Y' j) w₀ ρ ∧ AutomorphicRepresentationsGL.SC ρ) ∧ D'.Off (Y' j) S (lam' j) ∧
        IsEv ι (lam' j) (b j)) ∧ ∀ Q, (∀ j, MvPolynomial.eval (b j) Q = 0) → (p : Ol p) ^ m ∣ MvPolynomial.eval a Q
def SupercuspidalCongruencesOfInputs : Prop := LocalInputs₃ → HeckePreservesSpherical → LocalTraceProperties → UnitarySpectralExpansion → SupercuspidalForcingCharacters → SupercuspidalCongruences
def GaloisLimitsAndTwists : Prop := AllL fun k _ _ p _ ι => ∀ (E₀ : Fld) (N : ℕ), UnitarySimilitudeShimura.Base k E₀ →
  (∀ (S : Finset (Pl k)) lam (a : Ix N S → Ol p), ovP k p ⊆ S → IsEv ι lam a →
    (∃ E' : IntermediateField ℚ_[p] (Ql p), FiniteDimensional ℚ_[p] E' ∧ ∀ x, (a x : Ql p) ∈ E') →
    (∀ m : ℕ, ∃ (J : Type) (_ : Fintype J) (lam' : J → Pl k → Multiset ℂ) (b : J → Ix N S → Ol p),
      (∀ j, IsEv ι (lam' j) (b j) ∧ ∃ r : Rep N (Ol p), AtS ι E₀ S (lam' j) r) ∧
      ∀ Q, (∀ j, MvPolynomial.eval (b j) Q = 0) → (p : Ol p) ^ m ∣ MvPolynomial.eval a Q) → ∃ r : Rep N (Ol p), AtS ι E₀ S lam r) ∧
  (∀ (S S' : Set (Pl k)) lam (r r' : Rep N (Ol p)), S.Finite → S'.Finite → AtS ι E₀ S lam r → AtS ι E₀ S' lam r' →
    AtS ι E₀ (S ∩ S') lam r) ∧
  (∀ (S : Set (Pl k)) lam (r : Rep N (Ol p)), S.Finite → AtS ι E₀ S lam r →
    (∀ᶠ w in cofinite, cP w ≠ w → 0 ∉ lam w ∧ lam (cP w) = (lam w).map (·⁻¹)) → UnitarySimilitudeShimura.IsConjugateSelfDual k r) ∧
  ∀ (S : Set (Pl k)) (lam : Pl k → Multiset ℂ) (x x' t : Pl k → ℂ) (R R' : Rep (N + 1) (Ol p)) (c c' d : Rep 1 (Ol p)), S.Finite →
    AtS ι E₀ S (fun w => (lam w).map (· * t w) + {x w}) R → AtS ι E₀ S (fun w => (lam w).map (· * t w) + {x' w}) R' →
    AtS ι E₀ S (fun w => {(SymplecticTransfer.qv w : ℂ) ^ ((N : ℂ) / 2) * x w}) c → AtS ι E₀ S (fun w => {(SymplecticTransfer.qv w : ℂ) ^ ((N : ℂ) / 2) * x' w}) c' →
    AtS ι E₀ S (fun w => {(SymplecticTransfer.qv w : ℂ) ^ (1 / 2 : ℂ) * t w}) d → (¬ ∀ᶠ w in cofinite, UnitarySimilitudeShimura.SplitE E₀ w → x w = x' w) →
    ∃ r : Rep N (Ol p), AtS ι E₀ S lam r
def GaloisOddRankSupercuspidal : Prop := AllL fun k _ _ p _ ι => ∀ (E₀ : Fld) (N : ℕ) (P : Cusp k (Fin N)) (s : Pl k), UnitarySimilitudeShimura.Base k E₀ → UnitaryLift.Unr k → Odd N →
  1 < N → Coh 0 P → SphIn P → cP s ≠ s → AutomorphicRepresentationsGL.SC (P.loc s) → s ∈ ovP k p →
  ∃ r : Rep N (Ol p), AtS ι E₀ (ovP k p ∪ {w | ¬ (P.loc w).Sph}) (fun w => AutomorphicTensorProduct.sat (P.loc w)) r
def GaloisAlgebraicCharacter : Prop := AllL fun k _ _ p _ ι => ∀ (χ : AutomorphicRepresentationsGL.Hecke k) (m m' : AutomorphicRepresentationsGL.CP k → ℤ),
  (∀ (i : AutomorphicRepresentationsGL.CP k) (z : ℂˣ), (χ.χ ((1, Pi.mulSingle i z), 1) : ℂ) = z.val ^ m i * star z.val ^ m' i) →
  ∃ r : Rep 1 (Ol p), IsRep (Gal k) r ∧ ∀ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w), w ∉ ovP k p →
    (∀ x : (Fv k w)ˣ, ‖x.val‖ = 1 → χ.loc w x = 1) → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P r (X - C (χ.loc w (SymplecticTransfer.unif w) : ℂ))
def IsLargeBaseField (k E₀ : Fld) [NumberField k] [IsCMField k] (N p : ℕ) : Prop := UnitarySimilitudeShimura.Base k E₀ ∧ IsLargeCMField k (N + 1) ∧ ∀ w ∈ ovP k p, cP (E := k) w ≠ w
def GaloisRepresentationsOfDefiniteForms : Prop := AllL fun k _ _ p _ ι => ∀ (E₀ : Fld) n (l : AlgebraicWeight₂ (A0 k n)) (D : DefiniteUnitaryForms₂ l) Y (S : Set (Pl k)) lam, IsLargeBaseField k E₀ (n + 1) p →
  IsIrreducibleSubrepresentation D.M Y → IsSphericalAtInertPlaces D.q D.M Y → D.Off Y S lam → ∃ r : Rep (n + 1) (Ol p), AtS ι E₀ (ovP k p ∪ S) lam r ∧ (S.Finite → UnitarySimilitudeShimura.IsConjugateSelfDual k r)
def GaloisRepresentationsOfCuspForms : Prop := AllL fun k _ _ p _ ι => ∀ (E₀ : Fld) (N : ℕ) (P : Cusp k (Fin N)), 0 < N → IsLargeBaseField k E₀ N p → P.IsRegularAlgebraicConjSelfDual → SphIn P →
  ∃ r : Rep N (Ol p), AtS ι E₀ (ovP k p ∪ {w | ¬ (P.loc w).Sph}) (fun w => AutomorphicTensorProduct.sat (P.loc w)) r ∧ UnitarySimilitudeShimura.IsConjugateSelfDual k r
def GaloisDefiniteReduction : Prop := SpectralInputs → Up → Down → EvenRankOccurrence → SupercuspidalCongruences → GaloisLimitsAndTwists → GaloisOddRankSupercuspidal → GaloisAlgebraicCharacter → CharactersUnramifiedAtPlaces → ExistsHeckeCharacter → GaloisRepresentationsOfDefiniteForms ∧ GaloisRepresentationsOfCuspForms
def UpIrr : Prop := AllL fun k _ _ p _ ι => ∀ (E₀ : Fld) n (l : AlgebraicWeight₂ (A0 k n)) (D : DefiniteUnitaryForms₂ l) Y (S : Set (Pl k)) lam (r : Rep (n + 1) (Ol p)),
  IsLargeBaseField k E₀ (n + 1) p → IsIrreducibleSubrepresentation D.M Y → IsSphericalAtInertPlaces D.q D.M Y → S.Finite → D.Off Y S lam → AtS ι E₀ S lam r →
  (∀ U : Submodule (Ql p) (Fin (n + 1) → Ql p), (∀ g ∈ Gal k, ∀ y ∈ U, (gen r g).val *ᵥ y ∈ U) → U = ⊥ ∨ U = ⊤) → ∃ P, D.IsUnitaryBaseChange₃ Y P
def WeakGaloisRepresentationsOfCuspForms : Prop := AllL fun k _ _ p _ ι => ∀ (N : ℕ) (P : Cusp k (Fin N)), 0 < N → P.IsRegularAlgebraicConjSelfDual →
  ∃ r : Rep N (Ol p), IsRep (Gal k) r ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) (gen r) ∧ UnitarySimilitudeShimura.IsConjugateSelfDual k r ∧ ∀ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w), w ∉ ovP k p →
    (P.loc w).Sph → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P r (NormalizedHeckePolynomial N w (AutomorphicTensorProduct.sat (P.loc w)))
def AscentIrreducibleReduction : Prop := SpectralInputs → Up → Mem → WeakGaloisRepresentationsOfCuspForms → GaloisAlgebraicCharacter → GaloisLimitsAndTwists → UpIrr
end UnitaryTraceFormula
