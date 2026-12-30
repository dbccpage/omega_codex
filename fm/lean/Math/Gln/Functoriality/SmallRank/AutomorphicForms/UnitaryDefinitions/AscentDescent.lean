import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDefinitions.SpectralExpansions
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.Statement
import Gln.Functoriality.SmallRank.PadicGroups.Characters.ConvolutionOperators
import Gln.Functoriality.SmallRank.PadicGroups.Characters.GeneralLinearGroup
import Gln.Functoriality.SmallRank.TraceFormula.TwistedClasses.SimultaneousDiagonalisation
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.GeometricSums
import Gln.Functoriality.SmallRank.AutomorphicForms.CocompactLattices.UnitaryLattice
section
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula
def LocalTraceProperties : Prop := LocalOrbitalIntegralBasics → HeckePreservesSpherical → ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] (N : ℕ) (w : Pl E), 0 < N → ∀ ρ : Rp (GLv (Fin N) w), ρ.Good →
  SymplecticTransfer.Admis ρ.π ∧ (∀ f f' (c : ℂ), IsLocallyConstantCompactSupport₂ f → IsLocallyConstantCompactSupport₂ f' → trK ρ (c • f + f') = c * trK ρ f + trK ρ f') ∧
  (∀ ρ', AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ' → (∀ f, IsLocallyConstantCompactSupport₂ f → trK ρ' f = trK ρ f) ∧ (ρ'.Sph ↔ ρ.Sph) ∧ (ρ.Sph → AutomorphicTensorProduct.sat ρ' = AutomorphicTensorProduct.sat ρ)) ∧
  (∀ m f, IsLocallyConstantCompactSupport₂ f → BiInv (PrincipalCongruenceSubgroup₆ w N m) f → trK ρ f ≠ 0 → AutomorphicRepresentationsGL.Fixes ρ (PrincipalCongruenceSubgroup₆ w N m)) ∧
  (∀ m, ∃ r : ℝ, 0 ≤ r ∧ trK ρ (fun g => if g ∈ PrincipalCongruenceSubgroup₆ w N m then 1 else 0) = r ∧ (AutomorphicRepresentationsGL.Fixes ρ (PrincipalCongruenceSubgroup₆ w N m) → 0 < r)) ∧
  (∃ m, AutomorphicRepresentationsGL.Fixes ρ (PrincipalCongruenceSubgroup₆ w N m)) ∧
  (∀ f, IsLocallyConstantCompactSupport₂ f → ∃ f', IsCompactConjugationInvariant f' ∧ (SupportedOnRegularSemisimple f → SupportedOnRegularSemisimple f') ∧ (CuspLoc f → CuspLoc f') ∧ (∀ m, BiInv (PrincipalCongruenceSubgroup₆ w N m) f → BiInv (PrincipalCongruenceSubgroup₆ w N m) f') ∧
    ∀ ρ' : Rp (GLv (Fin N) w), SymplecticTransfer.Admis ρ'.π → trK ρ' f' = trK ρ' f) ∧
  (ρ.Sph → (AutomorphicTensorProduct.sat ρ).card = N ∧ 0 ∉ AutomorphicTensorProduct.sat ρ ∧ trK ρ (one w N) = 1 ∧ (∀ f, IsLocallyConstantCompactSupport₂ f → BiInv (Kw w N) f → ∀ k ≤ N,
    trK ρ (hL (tk w N k) f) = ev w N k (AutomorphicTensorProduct.sat ρ) * trK ρ f ∧
    trK ρ (hL (tk w N k)⁻¹ f) = ev w N k ((AutomorphicTensorProduct.sat ρ).map (·⁻¹)) * trK ρ f) ∧
    (∀ y ∈ fx ρ (Kw w N), ∀ k ≤ N, hk ρ (Kw w N) (tk w N k) y = ev w N k (AutomorphicTensorProduct.sat ρ) • y) ∧
    ∀ ρ' : Rp (GLv (Fin N) w), ρ'.Good → ρ'.Sph → AutomorphicTensorProduct.sat ρ' = AutomorphicTensorProduct.sat ρ → AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ')
def CharacterIndependencePositivity : Prop := LocalOrbitalIntegralBasics → LocalTraceProperties → ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] (N : ℕ), 0 < N →
  (∀ (S : Finset (Pl E)) (ι : Type) [Fintype ι] (z : ι → ℂ) (σ : ι → ∀ w : Pl E, Rp (GLv (Fin N) w)),
    (∀ i, ∀ w ∈ S, (σ i w).Good) → (∀ f : ∀ w : Pl E, GLv (Fin N) w → ℂ, (∀ w, IsCompactConjugationInvariant (f w)) → ∑ i, z i * ∏ w ∈ S, trK (σ i w) (f w) = 0) →
    ∀ i₀, ∑ i with ∀ w ∈ S, AutomorphicRepresentationsGL.IsIsomorphicRep (σ i w) (σ i₀ w), z i = 0) ∧
  ∀ u : Pl E, ∃ f : ℕ → GLv (Fin N) u → ℂ, (∀ k, IsCompactConjugationInvariant (f k) ∧ SupportedOnRegularSemisimple (f k) ∧ BiInv (PrincipalCongruenceSubgroup₆ u N 1) (f k)) ∧
    (∀ ρ : Rp (GLv (Fin N) u), ρ.Good → ∃ Z : Multiset ℂ, 0 ∉ Z ∧ (ρ.Sph → Z ≠ 0) ∧
      ∀ k, trK ρ (f k) = (Z.map (· ^ (k + 1))).sum) ∧
    ∀ (a b : ℕ) (h : N = a + b) (μ : AutomorphicRepresentationsGL.Hecke E), 0 < a → 0 < b → (∀ x : (Fv E u)ˣ, ‖x.val‖ = 1 → μ.loc u x = 1) →
      ∀ (ρ : Rp (GLv (Fin a) u)) (ρ' : Rp (GLv (Fin b) u)), ρ.Good → ρ'.Good → ∃ Z : Multiset ℂ, 0 ∉ Z ∧
        (ρ.Sph → ρ'.Sph → Z ≠ 0) ∧ ∀ k, trK ρ (fun x => trK ρ' fun y => leviTransfer μ (h ▸ f k) x y) = (Z.map (· ^ (k + 1))).sum
def TransferPositivity : Prop := LocalOrbitalIntegralBasics → TestFunctionTransfer → LocalTraceProperties → (∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] (w : Pl E) (a b : ℕ) (μ : AutomorphicRepresentationsGL.Hecke E), 0 < a → 0 < b →
  ∃ m₀, ∀ m ≥ m₀, ∀ (ρ : Rp (GLv (Fin a) w)) (ρ' : Rp (GLv (Fin b) w)), ρ.Good → ρ'.Good → ∃ r : ℝ, 0 ≤ r ∧
    trK ρ (fun x => trK ρ' fun y => leviTransfer μ (fun g => if g ∈ PrincipalCongruenceSubgroup₆ w (a + b) m then 1 else 0) x y) = r ∧
    (AutomorphicRepresentationsGL.Fixes ρ (PrincipalCongruenceSubgroup₆ w a m) → AutomorphicRepresentationsGL.Fixes ρ' (PrincipalCongruenceSubgroup₆ w b m) → 0 < r)) ∧
  ∀ (ι : Type) (s : Finset ι) (r : ι → ℝ) (Z : ι → Multiset ℂ), (∀ i ∈ s, 0 ≤ r i ∧ 0 ∉ Z i) →
    (∀ k : ℕ, ∑ i ∈ s, (r i : ℂ) * ((Z i).map (· ^ (k + 1))).sum = 0) → ∀ i ∈ s, r i = 0 ∨ Z i = 0
def StandardFrameExistence : Prop := (ForallCMFields fun E _ _ _ => ∀ n, Emb (A0 E n) ∧ ∃ q : HermitianMatrixFrame (A0 E n), q.e = e0 E (n + 1) ∧ q.α = AlgEquiv.refl ∧
    q.D = 1 ∧ q.x₀ = 1) ∧
  ForAllArchimedeanData fun E _ _ _ _ _ _ _ _ _ N A => ∀ l : Wt E N, (∀ i, Antitone (l i)) → ∃ l' : AlgebraicWeight₂ A, wt l' = l
def UnitarySpectralExpansion : Prop := LocalInputs₃ → HeckePreservesSpherical → LocalTraceProperties → ForallCMAlgebraFrames fun E _ _ N 𝔅 _ _ _ _ _ A q => ∀ M, IsSmoothAdmissibleUnitarisable M → ∀ W, ∃ ι c Y σ, UnitaryTraceExpansion q M W ι c Y σ
def DefiniteGroupStatement : Prop := LocalInputs₃ → ForallCMAlgebraFrames fun E _ _ N 𝔅 _ _ _ _ _ A q => (∀ i p, A.sg i p = 1) → ∀ l : AlgebraicWeight₂ A, ∃ M i, IsAlgebraicAutomorphicForms M l i ∧ TrU M l
structure TwistedSidePackage {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} (l : AlgebraicWeight₂ (A0 E n)) (μ : Measure (FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1))))
    (M : Rp (FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)))) (I : Module.End ℂ M.Y) (W : UnitaryTraceComparison.Half E) (c : Cusp E (Fin (n + 1)) → ℂ) : Prop where
  hm : IsSmoothAdmissibleUnitarisable M
  haar : μ.IsHaarMeasure ∧ μ.IsMulRightInvariant
  int : ∀ x, I * M.π x = M.π (star x)⁻¹ * I
  ok : (hex c).Ok W ∅
  coh : ∀ Pi, c Pi ≠ 0 → Coh l.a Pi ∧ SphIn Pi
  all : ∀ Pi Pi', c Pi' ≠ 0 → Coh l.a Pi → SphIn Pi → c Pi ≠ 0
  tr : ∀ τ, IsLocallyConstantCompactSupport₂ (fH W τ) ∧ finiteRankTrace₃ (I * opR μ M fun x => fH W τ (e0 E _ x)) = μ.real {x | e0 E _ x ∈ EverywhereIntegralSet E (n + 1)} * (hex c).val W τ
  cusp : ∀ τ : ProductTestFunction₅ E (n + 1), (∃ u ∈ W.W, SupportedOnRegularSemisimple (τ.f u)) → (∃ w ∈ W.W, CuspLoc (τ.f w)) → DD l μ M I (fH W τ) = 0
def IsLargeCMField (E : Type) [Field E] [NumberField E] [IsCMField E] (N : ℕ) : Prop :=
  Big E N ∧ N / 2 + 1 ≤ Fintype.card (AutomorphicRepresentationsGL.CP E) ∧ 2 ≤ Fintype.card (AutomorphicRepresentationsGL.CP E)
def HpAll : Prop := AllK fun E _ _ => ∀ n, IsLargeCMField E (n + 1) → ∀ l : AlgebraicWeight₂ (A0 E n), ∃ μ M I, SpecAt l μ M I ∧ ∀ W, ∃ c, TwistedSidePackage l μ M I W c
def TwistedExpansionOfInputs : Prop := LocalInputs₃ → HeckePreservesSpherical → LocalTraceProperties → BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne → BaseChangeAndInduction.Glob → RankinSelbergTheory.ArchimedeanComponentProperty → RankinSelbergTheory.H2 → TwistedSpectralExpansion → HpAll
def Sys : Prop := AllK fun E _ _ => ∀ n, IsLargeCMField E (n + 1) → ∀ (l : AlgebraicWeight₂ (A0 E n)) μ M I W c, SpecAt l μ M I → TwistedSidePackage l μ M I W c →
  ∀ (X : SpectralExpansionFamily E (n + 1)) R, X.Ok W R → X.Rep W (St W (wt l)) → ∀ S u lam τ, R ⊆ S → u ∈ S → u ∈ W.W → IsRegularUnitOutside W S u τ →
  (¬ IsNoncuspidalSystem W (wt l) lam → 2 ^ ((n + 1) * Fintype.card (AutomorphicRepresentationsGL.CP E) + 1) * X.part W S lam τ = (hex c).part W S lam τ) ∧
  ((∃ w ∈ S, w ∈ W.W ∧ CuspLoc (τ.f w)) →
    2 ^ ((n + 1) * Fintype.card (AutomorphicRepresentationsGL.CP E) + 1) * X.part W S lam τ = (hex c).part W S lam τ)
def SatakeSystemsOfInputs : Prop := LocalInputs₃ → HeckePreservesSpherical → SatakeSystemSeparation → TwistedEllipticCount₂ → Sys
def StrongMultiplicityOneSplit : Prop := AllK fun E _ _ => ∀ A B : AutomorphicTensorProduct.Isob E, (∀ π ∈ A, π.f.Unitary ∧ ∃ φ, CyclicBaseChange.Cong 1 (CyclicBaseChange.exI φ π)) →
  (∀ᶠ w in cofinite, cP w ≠ w → AutomorphicTensorProduct.satI A w = AutomorphicTensorProduct.satI B w) → A = B
def CuspFormTwists₂ : Prop := AllK fun E _ _ => ∀ W : UnitaryTraceComparison.Half E,
  (∀ (N : ℕ) (hN : 0 < N) (l : Wt E N) a (Pi : Cusp E (Fin N)), (∀ i, a (AutomorphicRepresentationsGL.coE i) = l i) →
    (∀ τ i, a (ComplexEmbedding.conjugate τ) i = -a τ i.rev) → Coh a Pi →
    IsIsobaricOfWeightAndSatakeSystem W l (fun w => AutomorphicTensorProduct.sat (Pi.loc w)) {AutomorphicTensorProduct.cf Pi hN} ∧ (∃ φ, CyclicBaseChange.Cong 1 (CyclicBaseChange.exI φ (AutomorphicTensorProduct.cf Pi hN))) ∧
    ∀ w, (Pi.loc w).Sph → (Pi.loc (cP w)).Sph ∧ AutomorphicTensorProduct.sat (Pi.loc (cP w)) = (AutomorphicTensorProduct.sat (Pi.loc w)).map (·⁻¹)) ∧
  ∀ (a b : ℕ) (μ : AutomorphicRepresentationsGL.Hecke E) (l : Wt E (a + b)) (S : AutomorphicRepresentationsGL.CP E → Finset (Fin (a + b))) lA lB lam A B, IsSplittingCharacter μ →
    (∀ i, (S i).card = a) → IsIsobaricOfWeightAndSatakeSystem W (fun i => sub (l i) (S i) a) lA A → IsIsobaricOfWeightAndSatakeSystem W (fun i => sub (l i) (S i)ᶜ b) lB B →
    (∀ᶠ w in cofinite, w ∈ W.W → lam w = twistedParameterSum μ a b w (lA w) (lB w)) →
    ∃ χ χ' : AutomorphicRepresentationsGL.Hecke E, (∀ x, χ.χ x = (μ.χ x ^ b)⁻¹ ∧ χ'.χ x = (μ.χ x ^ a)⁻¹) ∧ IsIsobaricOfWeightAndSatakeSystem W l lam (AutomorphicTensorProduct.twI χ A + AutomorphicTensorProduct.twI χ' B)
def Mem : Prop := AllK fun E _ _ => ∀ (W : UnitaryTraceComparison.Half E) (N : ℕ) (l : Wt E N) lam B μ, IsSplittingCharacter μ → (∀ i, Antitone (l i)) → IsIsobaricOfWeightAndSatakeSystem W l lam B →
  (∀ᶠ w in cofinite, w ∈ W.W → (lam w).map (starRingEnd ℂ) = (lam w).map (·⁻¹)) → ∀ π ∈ B,
  ∃ (Pi : Cusp E (Fin π.rk)) (a : (E →+* ℂ) → Fin π.rk → ℤ) (e : ℤ), Coh a Pi ∧
    (∀ τ i, a (ComplexEmbedding.conjugate τ) i = -a τ i.rev) ∧ ∀ᶠ w in cofinite, AutomorphicTensorProduct.sat (π.f.loc w) =
      (AutomorphicTensorProduct.sat (Pi.loc w)).map fun z => z * (μ.loc w (SymplecticTransfer.unif w) : ℂ) ^ (((N : ℤ) - π.rk + e) % 2) * (SymplecticTransfer.qv w : ℂ) ^ ((e : ℂ) / 2)
section std
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ}
structure DefiniteUnitaryForms₂ (l : AlgebraicWeight₂ (A0 E n)) where
  q : HermitianMatrixFrame (A0 E n)
  qe : q.e = e0 E (n + 1)
  M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E (StandardMatrixAlgebra E (n + 1)))
  i : M.Y →ₗ[ℂ] (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E (StandardMatrixAlgebra E (n + 1)) → (∀ i, Fin (l.d i)) → ℂ)
  af : IsAlgebraicAutomorphicForms M l i
  tr : TrU M l
variable {l : AlgebraicWeight₂ (A0 E n)} (D : DefiniteUnitaryForms₂ l)
def DefiniteUnitaryForms₂.IsUnitaryBaseChange₃ (Y : Submodule ℂ D.M.Y) (Pi : Cusp E (Fin (n + 1))) : Prop :=
  Coh l.a Pi ∧ SphIn Pi ∧ ∀ w, cP w ≠ w → IsSplitLocalComponent D.q D.M Y w (Pi.loc w)
def DefiniteUnitaryForms₂.Sat (W : UnitaryTraceComparison.Half E) (Y : Submodule ℂ D.M.Y) (lam : Pl E → Multiset ℂ) : Prop :=
  ∀ᶠ w in cofinite, w ∈ W.W → ∃ ρ, IsSplitLocalComponent D.q D.M Y w ρ ∧ ρ.Sph ∧ AutomorphicTensorProduct.sat ρ = lam w
end std
def ForallDefiniteUnitaryForms (P : ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ) (l : AlgebraicWeight₂ (A0 E n)), DefiniteUnitaryForms₂ l → Prop) : Prop :=
  AllK fun E _ _ => ∀ n, IsLargeCMField E (n + 1) → ∀ l D, P E n l D
def Key : Prop := AllK fun E _ _ => ∀ W μ R, IsSplittingCharacter μ → UnrOff μ R → ∀ n, IsLargeCMField E (n + 1) → ∀ (l : AlgebraicWeight₂ (A0 E n)) (D : DefiniteUnitaryForms₂ l) ι c Y σ,
  UnitaryTraceExpansion D.q D.M W ι c Y σ → ∃ X : SpectralExpansionFamily E (n + 1), X.Ok W R ∧ X.Rep W (St W (wt l)) ∧
  ∀ S u lam τ, R ⊆ S → u ∈ S → u ∈ W.W → IsRegularUnitOutside W S u τ → (X.part W S lam τ ≠ 0 → ∃ B, IsIsobaricOfWeightAndSatakeSystem W (wt l) lam B) ∧
    ((¬ IsNoncuspidalSystem W (wt l) lam ∨ ∃ w ∈ S, w ∈ W.W ∧ CuspLoc (τ.f w)) →
      (auxiliaryDatum ι (fun i => c i) σ).part W S lam τ = 2 * X.part W S lam τ)
def SpectralInputs : Prop := LocalInputs₃ ∧ HeckePreservesSpherical ∧ TestFunctionTransfer ∧ SatakeSystemSeparation ∧ BoxProductProperties ∧ HeckeConstantTerms ∧ OrbitalEulerProduct₂ ∧ LocalTraceProperties ∧ CharacterIndependencePositivity ∧ TransferPositivity ∧ StandardFrameExistence ∧ UnitarySpectralExpansion ∧ DefiniteGroupStatement ∧ SplittingCharacterExists₂ ∧ UnitaryEllipticCount₂ ∧ Trans ∧ HpAll ∧ Sys ∧
  StrongMultiplicityOneSplit ∧ CuspFormTwists₂ ∧ BaseChangeAndInduction.Glob ∧ SimpleTraceFormula.SupercuspidalCoefficients
def KeyOfSpectralInputs : Prop := SpectralInputs → Key
def Seed : Prop := ForallDefiniteUnitaryForms fun E _ _ n l D => ∀ w, cP w ≠ w → ∃ Y ρ, IsIrreducibleSubrepresentation D.M Y ∧ IsSphericalAtInertPlaces D.q D.M Y ∧ IsSplitLocalComponent D.q D.M Y w ρ ∧ AutomorphicRepresentationsGL.SC ρ
def Up : Prop := ForallDefiniteUnitaryForms fun E _ _ n l D => ∀ Y, IsIrreducibleSubrepresentation D.M Y → IsSphericalAtInertPlaces D.q D.M Y →
  (∀ W, (∃ Pi, D.IsUnitaryBaseChange₃ Y Pi) ∨ ∃ lam, D.Sat W Y lam ∧ IsNoncuspidalSystem W (wt l) lam) ∧
  ((∃ w ρ, cP w ≠ w ∧ IsSplitLocalComponent D.q D.M Y w ρ ∧ AutomorphicRepresentationsGL.SC ρ) → ∃ Pi, D.IsUnitaryBaseChange₃ Y Pi)
def Down : Prop := ForallDefiniteUnitaryForms fun E _ _ n l D => ∀ Pi, Coh l.a Pi → SphIn Pi → ∃ Y, IsIrreducibleSubrepresentation D.M Y ∧ IsSphericalAtInertPlaces D.q D.M Y ∧ D.IsUnitaryBaseChange₃ Y Pi
def AscentOfInputs : Prop := SpectralInputs → Key → Up
def DescentOfInputs₂ : Prop := SpectralInputs → Key → Up → Seed → Down
end UnitaryTraceFormula
end
end
section
open scoped Topology Classical
open MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂ BiInv opR trR finiteRankTrace₃)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.LocalRepresentationTraces
section ftr
variable {V : Type} [AddCommGroup V] [Module ℂ V]
theorem rangeTrace_zero : finiteRankTrace₃ (0 : Module.End ℂ V) = 0 := by
  have : (0 : Module.End ℂ V).restrict (p := LinearMap.range (0 : Module.End ℂ V))
      (q := LinearMap.range (0 : Module.End ℂ V)) (fun x _ => ⟨x, rfl⟩) = 0 := by
    ext ⟨x, hx⟩; rfl
  rw [finiteRankTrace₃, this, map_zero]
theorem rangeTrace_conj (e : V ≃ₗ[ℂ] V) (A : Module.End ℂ V) :
    finiteRankTrace₃ ((e : Module.End ℂ V) * A * (e.symm : Module.End ℂ V)) = finiteRankTrace₃ A := by
  set B : Module.End ℂ V := (e : Module.End ℂ V) * A * (e.symm : Module.End ℂ V) with hB
  have hr : LinearMap.range B = (LinearMap.range A).map (e : V →ₗ[ℂ] V) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨A (e.symm x), ⟨_, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨e x, by simp [hB]⟩
  let d : LinearMap.range A ≃ₗ[ℂ] LinearMap.range B :=
    (e.submoduleMap (LinearMap.range A)).trans (LinearEquiv.ofEq _ _ hr.symm)
  have hd : ∀ x, ((d x : LinearMap.range B) : V) = e x := fun x => rfl
  have : B.restrict (p := LinearMap.range B) (q := LinearMap.range B) (fun x _ => ⟨x, rfl⟩) =
      d.conj (A.restrict (p := LinearMap.range A) (q := LinearMap.range A) (fun x _ => ⟨x, rfl⟩)) := by
    ext ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := (e.surjective y)
    simp only [LinearEquiv.conj_apply, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearMap.coe_restrict_apply]
    have e1 : d.symm ⟨e x, hy⟩ = ⟨x, by
        have : e x ∈ (LinearMap.range A).map (e : V →ₗ[ℂ] V) := hr ▸ hy
        obtain ⟨u, hu, h⟩ := this
        rw [← e.injective h]; exact hu⟩ := by
      apply d.injective; simp only [LinearEquiv.apply_symm_apply]; rfl
    rw [e1, hd]
    simp [hB]
    rfl
  rw [finiteRankTrace₃, this, LinearMap.trace_conj']
  rfl
end ftr
variable {E : Type} [Field E] [NumberField E] {N : ℕ} {w : Pl E}
abbrev mu (w : Pl E) (N : ℕ) : Measure (GLv (Fin N) w) := SymplecticTransfer.normalizedHaar _ (Kw w N)
instance : BorelSpace (GLv (Fin N) w) := ⟨rfl⟩
instance lgI : SimpleTraceFormula.LG (GLv (Fin N) w) := SimpleTraceFormula.locallyCompactGroup_generalLinear
theorem mu_spec : (mu w N).IsHaarMeasure ∧ mu w N (Kw w N) = 1 :=
  SymplecticTransfer.normalizedHaar_spec_of_isCompact_isOpen SymplecticTransfer.integralGLSubgroup_compact SymplecticTransfer.integralGLSubgroup_open ⟨1, one_mem _⟩
instance : (mu w N).IsHaarMeasure := mu_spec.1
instance uhI : SimpleTraceFormula.IsTwoSidedHaarMeasure (mu w N) := SimpleTraceFormula.isTwoSidedHaarMeasure_generalLinear _
section lcc
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
theorem locallyConstantCompactSupport_zero : IsLocallyConstantCompactSupport₂ (0 : G → ℂ) := ⟨IsLocallyConstant.const 0, HasCompactSupport.zero⟩
theorem locallyConstantCompactSupport_add₂ {f g : G → ℂ} (hf : IsLocallyConstantCompactSupport₂ f) (hg : IsLocallyConstantCompactSupport₂ g) : IsLocallyConstantCompactSupport₂ (f + g) := ⟨hf.1.add hg.1, hf.2.add hg.2⟩
theorem locallyConstantCompactSupport_smul {f : G → ℂ} (c : ℂ) (hf : IsLocallyConstantCompactSupport₂ f) : IsLocallyConstantCompactSupport₂ (c • f) :=
  ⟨hf.1.comp (c • ·), hf.2.mono fun x hx h => hx (by simp [h])⟩
theorem locallyConstantCompactSupport_sum₂ {ι : Type} (S : Finset ι) {F : ι → G → ℂ} (h : ∀ i ∈ S, IsLocallyConstantCompactSupport₂ (F i)) :
    IsLocallyConstantCompactSupport₂ (fun x => ∑ i ∈ S, F i x) := by
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact locallyConstantCompactSupport_zero
  | insert a S ha ih =>
    have := locallyConstantCompactSupport_add₂ (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    convert this using 1
    funext x
    simp [Finset.sum_insert ha]
theorem locallyConstantCompactSupport_comp_homeomorph (h : G ≃ₜ G) {f : G → ℂ} (hf : IsLocallyConstantCompactSupport₂ f) : IsLocallyConstantCompactSupport₂ (fun x => f (h x)) :=
  ⟨hf.1.comp_continuous h.continuous, hf.2.comp_homeomorph h⟩
theorem locallyConstantCompact_mul_left (g : G) {f : G → ℂ} (hf : IsLocallyConstantCompactSupport₂ f) : IsLocallyConstantCompactSupport₂ (fun x => f (g * x)) := locallyConstantCompactSupport_comp_homeomorph (Homeomorph.mulLeft g) hf
theorem locallyConstantCompact_mul_right (g : G) {f : G → ℂ} (hf : IsLocallyConstantCompactSupport₂ f) : IsLocallyConstantCompactSupport₂ (fun x => f (x * g)) := locallyConstantCompactSupport_comp_homeomorph (Homeomorph.mulRight g) hf
theorem locallyConstantCompactSupport_indicator_subgroup (H : Subgroup G) (ho : IsOpen (H : Set G)) (hc : IsCompact (H : Set G)) :
    IsLocallyConstantCompactSupport₂ (fun g : G => if g ∈ H then (1 : ℂ) else 0) := by
  refine ⟨(IsLocallyConstant.iff_exists_open _).2 fun x => ?_, HasCompactSupport.intro hc fun x hx => if_neg hx⟩
  by_cases h : x ∈ H
  · exact ⟨H, ho, h, fun y hy => by
      have hy' : y ∈ H := hy
      simp [h, hy']⟩
  · exact ⟨(H : Set G)ᶜ, (H.isClosed_of_isOpen ho).isOpen_compl, h, fun y hy => by
      have hy' : y ∉ H := hy
      simp [h, hy']⟩
theorem doubleCosetIndicator_one₃ (H : Subgroup G) : SimpleTraceFormula.doubleCosetIndicator₄ H 1 = fun g : G => if g ∈ H then (1 : ℂ) else 0 := by
  funext g
  have : (∃ a ∈ H, ∃ b ∈ H, g = a * 1 * b) ↔ g ∈ H :=
    ⟨fun ⟨a, ha, b, hb, e⟩ => by rw [e, mul_one]; exact mul_mem ha hb,
     fun h => ⟨1, one_mem _, g, h, by simp⟩⟩
  exact if_congr this rfl rfl
theorem reps (K U : Subgroup G) (hK : IsCompact (K : Set G)) (hU : IsOpen (U : Set G)) (hUK : U ≤ K)
    (hn : ∀ k ∈ K, ∀ g ∈ U, k * g * k⁻¹ ∈ U) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (a : ι → G), (∀ i, a i ∈ K) ∧
      ∀ f : G → ℂ, BiInv U f → ∀ k ∈ K, ∀ x, ∑ i, f (a i * (k * x * k⁻¹) * (a i)⁻¹) = ∑ i, f (a i * x * (a i)⁻¹) := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let U' : Subgroup K := U.subgroupOf K
  have hU' : IsOpen (U' : Set K) := hU.preimage continuous_subtype_val
  have nU : U'.Normal := ⟨fun n hn' g => by
    simpa [U', Subgroup.mem_subgroupOf] using hn g.1 g.2 n.1 (by simpa [U', Subgroup.mem_subgroupOf] using hn')⟩
  have : Finite (K ⧸ U') := Subgroup.quotient_finite_of_isOpen U' hU'
  let _ : Fintype (K ⧸ U') := Fintype.ofFinite _
  refine ⟨K ⧸ U', inferInstance, ⟨1⟩, fun c => (c.out : K).1, fun c => c.out.2, fun f hf k hk x => ?_⟩
  have key : ∀ u v : K, (u : K ⧸ U') = v → ∀ x, f (u.1 * x * u.1⁻¹) = f (v.1 * x * v.1⁻¹) := fun u v e x => by
    have h1 : u⁻¹ * v ∈ U' := QuotientGroup.eq.1 e
    have h2 : (u⁻¹ * v).1 ∈ U := h1
    set n : G := (u⁻¹ * v).1 with hnn
    have hv : v.1 = u.1 * n := by simp [hnn]
    have p : u.1 * n * u.1⁻¹ ∈ U := hn _ u.2 _ h2
    have p' : u.1 * n⁻¹ * u.1⁻¹ ∈ U := hn _ u.2 _ (inv_mem h2)
    rw [hv, show u.1 * n * x * (u.1 * n)⁻¹ = (u.1 * n * u.1⁻¹) * (u.1 * x * u.1⁻¹) * (u.1 * n⁻¹ * u.1⁻¹) by group,
      (hf _ p' _).2, (hf _ p _).1]
  let kk : K := ⟨k, hk⟩
  refine Fintype.sum_equiv (Equiv.mulRight (kk : K ⧸ U')) _ _ fun c => ?_
  have e : ((c.out * kk : K) : K ⧸ U') = ((c * (kk : K ⧸ U')).out : K) := by
    rw [QuotientGroup.out_eq', QuotientGroup.mk_mul, QuotientGroup.out_eq']
  simp only [Equiv.coe_mulRight]
  rw [← key _ _ e x]
  congr 1
  simp [kk]
  group
end lcc
section cc
variable {ρ : Rp (GLv (Fin N) w)}
theorem op_lin (hS : SymplecticTransfer.Smooth ρ.π) {f f' : GLv (Fin N) w → ℂ} (c : ℂ) (hf : IsLocallyConstantCompactSupport₂ f) (hf' : IsLocallyConstantCompactSupport₂ f') :
    opR (mu w N) ρ (c • f + f') = c • opR (mu w N) ρ f + opR (mu w N) ρ f' :=
  (((SimpleTraceFormula.operatorDatum (GLv (Fin N) w) (mu w N) SimpleTraceFormula.lGrp_GLv).2 ρ hS).2.2.1 f f' c hf hf').1
theorem op_tr (hS : SymplecticTransfer.Smooth ρ.π) {f : GLv (Fin N) w → ℂ} (g : GLv (Fin N) w) (hf : IsLocallyConstantCompactSupport₂ f) :
    opR (mu w N) ρ (fun x => f (g⁻¹ * x)) = ρ.π g * opR (mu w N) ρ f ∧
      opR (mu w N) ρ (fun x => f (x * g⁻¹)) = opR (mu w N) ρ f * ρ.π g :=
  ((SimpleTraceFormula.operatorDatum (GLv (Fin N) w) (mu w N) SimpleTraceFormula.lGrp_GLv).2 ρ hS).2.2.2.1 f g hf
theorem op_is (hS : SymplecticTransfer.Smooth ρ.π) {f : GLv (Fin N) w → ℂ} (hf : IsLocallyConstantCompactSupport₂ f) :
    SimpleTraceFormula.IsOp (mu w N) ρ f (opR (mu w N) ρ f) :=
  ((SimpleTraceFormula.operatorDatum (GLv (Fin N) w) (mu w N) SimpleTraceFormula.lGrp_GLv).2 ρ hS).1 f hf
theorem tr_iso (hS : SymplecticTransfer.Smooth ρ.π) {ρ' : Rp (GLv (Fin N) w)} (e : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ') {f} (hf : IsLocallyConstantCompactSupport₂ f) :
    trR (mu w N) ρ f = trR (mu w N) ρ' f :=
  ((SimpleTraceFormula.operatorDatum (GLv (Fin N) w) (mu w N) SimpleTraceFormula.lGrp_GLv).2 ρ hS).2.2.2.2.1 ρ' e f hf
theorem tr_lin (ha : SymplecticTransfer.Admis ρ.π) {f f' : GLv (Fin N) w → ℂ} (c : ℂ) (hf : IsLocallyConstantCompactSupport₂ f) (hf' : IsLocallyConstantCompactSupport₂ f') :
    trR (mu w N) ρ (c • f + f') = c * trR (mu w N) ρ f + trR (mu w N) ρ f' :=
  (((SimpleTraceFormula.operatorDatum (GLv (Fin N) w) (mu w N) SimpleTraceFormula.lGrp_GLv).2 ρ ha.1).2.2.2.2.2 ha).2.1 f f' c hf hf'
theorem trace_indicator_eq_measure_mul_finrank_invariants (ha : SymplecticTransfer.Admis ρ.π) (J : Subgroup (GLv (Fin N) w)) (ho : IsOpen (J : Set (GLv (Fin N) w)))
    (hc : IsCompact (J : Set (GLv (Fin N) w))) : trR (mu w N) ρ (fun g => if g ∈ J then 1 else 0) =
      (mu w N).real J * Module.finrank ℂ (Representation.invariants (ρ.π.comp J.subtype)) := by
  rw [← doubleCosetIndicator_one₃]
  exact (((SimpleTraceFormula.operatorDatum (GLv (Fin N) w) (mu w N) SimpleTraceFormula.lGrp_GLv).2 ρ ha.1).2.2.2.2.2 ha).2.2 J ho hc
theorem op_zero (hS : SymplecticTransfer.Smooth ρ.π) : opR (mu w N) ρ (0 : GLv (Fin N) w → ℂ) = 0 := by
  have := op_lin hS (-1) (locallyConstantCompactSupport_zero (G := GLv (Fin N) w)) locallyConstantCompactSupport_zero
  simpa using this
theorem tr_zero (hS : SymplecticTransfer.Smooth ρ.π) : trR (mu w N) ρ (0 : GLv (Fin N) w → ℂ) = 0 := by
  rw [trR, op_zero hS, rangeTrace_zero]
theorem op_sum (hS : SymplecticTransfer.Smooth ρ.π) {ι : Type} (S : Finset ι) {F : ι → GLv (Fin N) w → ℂ} (h : ∀ i ∈ S, IsLocallyConstantCompactSupport₂ (F i)) :
    opR (mu w N) ρ (fun x => ∑ i ∈ S, F i x) = ∑ i ∈ S, opR (mu w N) ρ (F i) := by
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact op_zero hS
  | insert a S ha ih =>
    have h1 := h a (Finset.mem_insert_self _ _)
    have h2 : ∀ i ∈ S, IsLocallyConstantCompactSupport₂ (F i) := fun i hi => h i (Finset.mem_insert_of_mem hi)
    have := op_lin hS 1 h1 (locallyConstantCompactSupport_sum₂ S h2)
    rw [Finset.sum_insert ha, ← ih h2, ← one_smul ℂ (opR (mu w N) ρ (F a)), ← this]
    congr 1
    funext x
    simp [Finset.sum_insert ha]
theorem tr_sum (ha' : SymplecticTransfer.Admis ρ.π) {ι : Type} (S : Finset ι) {F : ι → GLv (Fin N) w → ℂ} (h : ∀ i ∈ S, IsLocallyConstantCompactSupport₂ (F i)) :
    trR (mu w N) ρ (fun x => ∑ i ∈ S, F i x) = ∑ i ∈ S, trR (mu w N) ρ (F i) := by
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact tr_zero ha'.1
  | insert a S ha ih =>
    have h1 := h a (Finset.mem_insert_self _ _)
    have h2 : ∀ i ∈ S, IsLocallyConstantCompactSupport₂ (F i) := fun i hi => h i (Finset.mem_insert_of_mem hi)
    have := tr_lin ha' 1 h1 (locallyConstantCompactSupport_sum₂ S h2)
    rw [Finset.sum_insert ha, ← ih h2, ← one_mul (trR (mu w N) ρ (F a)), ← this]
    congr 1
    funext x
    simp [Finset.sum_insert ha]
def eq (ρ : Rp (GLv (Fin N) w)) (g : GLv (Fin N) w) : ρ.Y ≃ₗ[ℂ] ρ.Y :=
  LinearEquiv.ofLinearMap (ρ.π g) (ρ.π g⁻¹)
    (by ext y; show ρ.π g (ρ.π g⁻¹ y) = y; rw [← Module.End.mul_apply, ← map_mul]; simp)
    (by ext y; show ρ.π g⁻¹ (ρ.π g y) = y; rw [← Module.End.mul_apply, ← map_mul]; simp)
theorem tr_conj (hS : SymplecticTransfer.Smooth ρ.π) (a : GLv (Fin N) w) {f} (hf : IsLocallyConstantCompactSupport₂ f) :
    trR (mu w N) ρ (fun x => f (a * x * a⁻¹)) = trR (mu w N) ρ f := by
  have h1 := (op_tr hS a⁻¹ hf).1
  simp only [inv_inv] at h1
  have h2 := (op_tr hS a (locallyConstantCompact_mul_left a hf)).2
  simp only [← mul_assoc] at h2
  rw [trR, h2, h1]
  have h := rangeTrace_conj (eq ρ a⁻¹) (opR (mu w N) ρ f)
  have e1 : ((eq ρ a⁻¹ : ρ.Y ≃ₗ[ℂ] ρ.Y) : Module.End ℂ ρ.Y) = ρ.π a⁻¹ := rfl
  have e2 : (((eq ρ a⁻¹).symm : ρ.Y ≃ₗ[ℂ] ρ.Y) : Module.End ℂ ρ.Y) = ρ.π a := by
    ext y; show ρ.π a⁻¹⁻¹ y = _; rw [inv_inv]
  rw [e1, e2] at h
  exact h
theorem fixes_of (hS : SymplecticTransfer.Smooth ρ.π) (J : Subgroup (GLv (Fin N) w)) {f} (hf : IsLocallyConstantCompactSupport₂ f) (hb : BiInv J f)
    (h : trR (mu w N) ρ f ≠ 0) : AutomorphicRepresentationsGL.Fixes ρ J := by
  by_contra hn
  have hA : opR (mu w N) ρ f = 0 := by
    ext y
    by_contra hy
    refine hn ⟨opR (mu w N) ρ f y, hy, fun k hk => ?_⟩
    have e : (fun x => f (k⁻¹ * x)) = f := funext fun x => (hb _ (inv_mem hk) x).1
    have := (op_tr hS k hf).1
    rw [e] at this
    exact (LinearMap.congr_fun this y).symm
  exact h (by rw [trR, hA, rangeTrace_zero])
end cc
end UnitaryTraceFormula.LocalRepresentationTraces
end
end
section
open scoped Topology Classical
open MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂ BiInv opR trR finiteRankTrace₃ CuspLoc)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.LocalRepresentationTraces
variable {E : Type} [Field E] [NumberField E] {N : ℕ} {w : Pl E}
theorem principalCongruenceSubgroup_le_maximalCompact₂ (h : LocalOrbitalIntegralBasics) (m : ℕ) : PrincipalCongruenceSubgroup₆ w N m ≤ Kw w N := fun g hg =>
  (((h E w N).2.2.2.2.2.1 m).2.2.1 g).1 hg |>.1
theorem isOpen_principalCongruenceSubgroup₃ (h : LocalOrbitalIntegralBasics) (m : ℕ) : IsOpen (PrincipalCongruenceSubgroup₆ w N m : Set (GLv (Fin N) w)) := ((h E w N).2.2.2.2.2.1 m).1
theorem conj_mem_principalCongruenceSubgroup₂ (h : LocalOrbitalIntegralBasics) (m : ℕ) {k g} (hk : k ∈ Kw w N) (hg : g ∈ PrincipalCongruenceSubgroup₆ w N m) : k * g * k⁻¹ ∈ PrincipalCongruenceSubgroup₆ w N m :=
  ((h E w N).2.2.2.2.2.1 m).2.2.2 k hk g hg
theorem cpt_of {J : Subgroup (GLv (Fin N) w)} (ho : IsOpen (J : Set (GLv (Fin N) w))) (hJ : J ≤ Kw w N) :
    IsCompact (J : Set (GLv (Fin N) w)) :=
  SymplecticTransfer.integralGLSubgroup_compact.of_isClosed_subset (J.isClosed_of_isOpen ho) hJ
theorem isCompact_principalCongruenceSubgroup (h : LocalOrbitalIntegralBasics) (m : ℕ) : IsCompact (PrincipalCongruenceSubgroup₆ w N m : Set (GLv (Fin N) w)) := cpt_of (isOpen_principalCongruenceSubgroup₃ h m) (principalCongruenceSubgroup_le_maximalCompact₂ h m)
theorem vol_pos {J : Subgroup (GLv (Fin N) w)} (ho : IsOpen (J : Set (GLv (Fin N) w))) (hJ : J ≤ Kw w N) :
    0 < (mu w N).real J := by
  have h1 : (mu w N) J ≠ 0 := (ho.measure_pos _ ⟨1, one_mem _⟩).ne'
  have h2 : (mu w N) J ≠ ⊤ := ne_top_of_le_ne_top (by rw [mu_spec.2]; simp) (measure_mono hJ)
  exact ENNReal.toReal_pos h1 h2
theorem fixes_ex (h : LocalOrbitalIntegralBasics) {ρ : Rp (GLv (Fin N) w)} (hg : ρ.Good) : ∃ m, AutomorphicRepresentationsGL.Fixes ρ (PrincipalCongruenceSubgroup₆ w N m) := by
  obtain ⟨y, hy⟩ : ∃ y : ρ.Y, y ≠ 0 := by
    have := hg.2.1
    exact exists_ne 0
  let S : Subgroup (GLv (Fin N) w) :=
    { carrier := {g | ρ.π g y = y}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb => by
        have ha' : ρ.π a y = y := ha
        have hb' : ρ.π b y = y := hb
        show ρ.π (a * b) y = y
        rw [map_mul, Module.End.mul_apply, hb', ha']
      inv_mem' := fun {a} ha => by
        have ha' : ρ.π a y = y := ha
        show ρ.π a⁻¹ y = y
        conv_lhs => rw [← ha']
        rw [← Module.End.mul_apply, ← map_mul]; simp }
  have hS : IsOpen (S : Set (GLv (Fin N) w)) := hg.1 y
  let J : Subgroup (GLv (Fin N) w) := S ⊓ Kw w N
  have hJo : IsOpen (J : Set (GLv (Fin N) w)) := hS.inter SymplecticTransfer.integralGLSubgroup_open
  have hJ : J ≤ Kw w N := inf_le_right
  obtain ⟨m, hm⟩ := (h E w N).2.2.2.2.2.2.1 _ (locallyConstantCompactSupport_indicator_subgroup J hJo (cpt_of hJo hJ))
  refine ⟨m, y, hy, fun k hk => ?_⟩
  have h1 := (hm k hk 1).1
  simp only [mul_one, one_mem, if_true] at h1
  have : k ∈ J := by
    by_contra x
    simp [x] at h1
  exact this.1
theorem vol_clause (h : LocalOrbitalIntegralBasics) {ρ : Rp (GLv (Fin N) w)} (ha : SymplecticTransfer.Admis ρ.π) (m : ℕ) :
    ∃ r : ℝ, 0 ≤ r ∧ trK ρ (fun g => if g ∈ PrincipalCongruenceSubgroup₆ w N m then 1 else 0) = r ∧ (AutomorphicRepresentationsGL.Fixes ρ (PrincipalCongruenceSubgroup₆ w N m) → 0 < r) := by
  refine ⟨(mu w N).real (PrincipalCongruenceSubgroup₆ w N m) * Module.finrank ℂ (Representation.invariants (ρ.π.comp (PrincipalCongruenceSubgroup₆ w N m).subtype)),
    by positivity, ?_, fun hf => ?_⟩
  · have := trace_indicator_eq_measure_mul_finrank_invariants ha (PrincipalCongruenceSubgroup₆ w N m) (isOpen_principalCongruenceSubgroup₃ h m) (isCompact_principalCongruenceSubgroup h m)
    rw [trK, this]
    push_cast
    rfl
  · obtain ⟨y, y0, hy⟩ := hf
    obtain ⟨W, fW, hW⟩ := ha.2 _ (isOpen_principalCongruenceSubgroup₃ h m)
    have hle : Representation.invariants (ρ.π.comp (PrincipalCongruenceSubgroup₆ w N m).subtype) ≤ W := fun x hx =>
      hW x fun j hj => hx ⟨j, hj⟩
    have : FiniteDimensional ℂ (Representation.invariants (ρ.π.comp (PrincipalCongruenceSubgroup₆ w N m).subtype)) :=
      Submodule.finiteDimensional_of_le hle
    have hn : Nontrivial (Representation.invariants (ρ.π.comp (PrincipalCongruenceSubgroup₆ w N m).subtype)) :=
      ⟨⟨⟨y, fun j => hy j.1 j.2⟩, 0, fun e => y0 (congrArg Subtype.val e)⟩⟩
    have := Module.finrank_pos (R := ℂ) (M := Representation.invariants (ρ.π.comp (PrincipalCongruenceSubgroup₆ w N m).subtype))
    have h2 : 0 < (mu w N).real (PrincipalCongruenceSubgroup₆ w N m) := vol_pos (isOpen_principalCongruenceSubgroup₃ h m) (principalCongruenceSubgroup_le_maximalCompact₂ h m)
    positivity
theorem integ {f : GLv (Fin N) w → ℂ} (hf : IsLocallyConstantCompactSupport₂ f) (c : Fin N) [MeasurableSpace (SimpleTraceFormula.MaximalUnipotentRadical w c)] [BorelSpace (SimpleTraceFormula.MaximalUnipotentRadical w c)]
    (ν : Measure (SimpleTraceFormula.MaximalUnipotentRadical w c)) (hν : ν.IsHaarMeasure) (p q : GLv (Fin N) w) :
    Integrable (fun u : SimpleTraceFormula.MaximalUnipotentRadical w c => f (p * u.1 * q)) ν := by
  have hc : Continuous fun u : SimpleTraceFormula.MaximalUnipotentRadical w c => f (p * u.1 * q) :=
    hf.1.continuous.comp ((continuous_const.mul continuous_subtype_val).mul continuous_const)
  have t2 : T2Space (GLv (Fin N) w) := lgI.toT2Space
  have t3 : T2Space (SimpleTraceFormula.MaximalUnipotentRadical w c) := Topology.IsEmbedding.subtypeVal.t2Space
  have t4 : R1Space (SimpleTraceFormula.MaximalUnipotentRadical w c) := T2Space.r1Space
  refine hc.integrable_of_hasCompactSupport ?_
  have hD : IsCompact ((fun z => p⁻¹ * z * q⁻¹) '' tsupport f) :=
    hf.2.image ((continuous_const.mul continuous_id).mul continuous_const)
  refine HasCompactSupport.intro
    ((SymplecticTransfer.isClosed_unipotentRadicalGL _).isClosedEmbedding_subtypeVal.isCompact_preimage hD) fun u hu => ?_
  by_contra x
  exact hu ⟨p * u.1 * q, subset_tsupport _ x, by group⟩
theorem average (h : LocalOrbitalIntegralBasics) {f : GLv (Fin N) w → ℂ} (hf : IsLocallyConstantCompactSupport₂ f) : ∃ f', IsCompactConjugationInvariant f' ∧ (SupportedOnRegularSemisimple f → SupportedOnRegularSemisimple f') ∧
    (CuspLoc f → CuspLoc f') ∧ (∀ m, BiInv (PrincipalCongruenceSubgroup₆ w N m) f → BiInv (PrincipalCongruenceSubgroup₆ w N m) f') ∧
    ∀ ρ' : Rp (GLv (Fin N) w), SymplecticTransfer.Admis ρ'.π → trK ρ' f' = trK ρ' f := by
  obtain ⟨m0, hm0⟩ := (h E w N).2.2.2.2.2.2.1 f hf
  obtain ⟨ι, _, ne, a, haK, hsum⟩ := reps (Kw w N) (PrincipalCongruenceSubgroup₆ w N m0) SymplecticTransfer.integralGLSubgroup_compact (isOpen_principalCongruenceSubgroup₃ h m0) (principalCongruenceSubgroup_le_maximalCompact₂ h m0)
    fun k hk g hg => conj_mem_principalCongruenceSubgroup₂ h m0 hk hg
  have c0 : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  let F : ι → GLv (Fin N) w → ℂ := fun i x => f (a i * x * (a i)⁻¹)
  have hF : ∀ i, IsLocallyConstantCompactSupport₂ (F i) := fun i => by
    have := locallyConstantCompact_mul_right (a i)⁻¹ (locallyConstantCompact_mul_left (a i) hf)
    convert this using 2 with x
    simp [F, mul_assoc]
  let S : GLv (Fin N) w → ℂ := fun x => ∑ i ∈ Finset.univ, F i x
  have hS : IsLocallyConstantCompactSupport₂ S := locallyConstantCompactSupport_sum₂ _ fun i _ => hF i
  let f' : GLv (Fin N) w → ℂ := (Fintype.card ι : ℂ)⁻¹ • S
  have hf' : IsLocallyConstantCompactSupport₂ f' := locallyConstantCompactSupport_smul _ hS
  have val : ∀ x, f' x = (Fintype.card ι : ℂ)⁻¹ * ∑ i, f (a i * x * (a i)⁻¹) := fun x => rfl
  refine ⟨f', ⟨hf', fun k hk x => ?_⟩, fun hr x hx => ?_, fun hc c hb _ _ ν hν x y => ?_, fun m hb k hk x => ?_, fun ρ' ha => ?_⟩
  · rw [val, val, hsum f hm0 k hk x]
  · rw [val] at hx
    have : ∃ i, f (a i * x * (a i)⁻¹) ≠ 0 := by
      by_contra hn
      push Not at hn
      exact hx (by simp [hn])
    obtain ⟨i, hi⟩ := this
    have := hr _ hi
    have e : (a i * x * (a i)⁻¹).val = (a i).val * x.val * ((a i).val)⁻¹ := by
      rw [← Matrix.coe_units_inv]; rfl
    rwa [e, Matrix.charpoly_units_conj] at this
  · have e : ∀ u : SimpleTraceFormula.MaximalUnipotentRadical w c, f' (x * u.1 * y) =
        (Fintype.card ι : ℂ)⁻¹ * ∑ i, f ((a i * x) * u.1 * (y * (a i)⁻¹)) := fun u => by
      rw [val]; congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1; group
    simp only [e]
    rw [integral_const_mul, integral_finsetSum _ fun i _ => integ hf c ν hν _ _]
    simp [hc c hb ν hν]
  · have hj : ∀ i, ∀ k ∈ PrincipalCongruenceSubgroup₆ w N m, ∀ x, f (a i * (k * x) * (a i)⁻¹) = f (a i * x * (a i)⁻¹) ∧
        f (a i * (x * k) * (a i)⁻¹) = f (a i * x * (a i)⁻¹) := fun i k hk x => by
      have p := conj_mem_principalCongruenceSubgroup₂ h m (haK i) hk
      constructor
      · rw [show a i * (k * x) * (a i)⁻¹ = (a i * k * (a i)⁻¹) * (a i * x * (a i)⁻¹) by group]
        exact (hb _ p _).1
      · rw [show a i * (x * k) * (a i)⁻¹ = (a i * x * (a i)⁻¹) * (a i * k * (a i)⁻¹) by group]
        exact (hb _ p _).2
    constructor
    · rw [val, val]; simp only [(hj _ k hk x).1]
    · rw [val, val]; simp only [(hj _ k hk x).2]
  · show trR (mu w N) ρ' _ = trR (mu w N) ρ' _
    have e : f' = (Fintype.card ι : ℂ)⁻¹ • S + 0 := by simp [f']
    rw [e, tr_lin ha _ hS locallyConstantCompactSupport_zero, tr_zero ha.1, add_zero]
    show _ * trR (mu w N) ρ' (fun x => ∑ i ∈ Finset.univ, F i x) = _
    rw [tr_sum ha _ fun i _ => hF i]
    have : ∀ i, trR (mu w N) ρ' (F i) = trR (mu w N) ρ' f := fun i => tr_conj ha.1 (a i) hf
    simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
end UnitaryTraceFormula.LocalRepresentationTraces
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Polynomial Filter Matrix
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.TwistedDistributionEigensystem
variable {N : ℕ}

theorem eig (M : Matrix (Fin N) (Fin N) ℂ) (hs : M.charpoly.Separable) :
    ∃ (P : GL (Fin N) ℂ) (z : Fin N → ℂ), Function.Injective z ∧ (∀ j, M.charpoly.IsRoot (z j)) ∧
      M * P.val = P.val * diagonal z := by
  have hsp : M.charpoly.Splits := IsAlgClosed.splits _
  have hnd : M.charpoly.roots.Nodup := nodup_roots hs
  have hc : Multiset.card M.charpoly.roots = N := by
    rw [← hsp.natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hcard : M.charpoly.roots.toFinset.card = N := by
    rw [Multiset.toFinset_card_of_nodup hnd, hc]
  let e : Fin N ≃ M.charpoly.roots.toFinset := (Finset.equivFinOfCardEq hcard).symm
  let z : Fin N → ℂ := fun j => (e j).1
  have hz : Function.Injective z := fun a b h => e.injective (Subtype.ext h)
  have hr : ∀ j, M.charpoly.IsRoot (z j) := fun j =>
    (mem_roots'.1 (Multiset.mem_toFinset.1 (e j).2)).2
  have hv : ∀ j, ∃ v : Fin N → ℂ, v ≠ 0 ∧ M *ᵥ v = z j • v := fun j => by
    have h0 : (M.charpoly).eval (z j) = 0 := hr j
    have h1 : (Matrix.scalar (Fin N) (z j) - M).det = 0 := by
      rw [← Matrix.eval_charpoly]; exact h0
    obtain ⟨v, hv, hm⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h1
    refine ⟨v, hv, ?_⟩
    rw [Matrix.sub_mulVec, sub_eq_zero] at hm
    rw [← hm]; ext a; simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
  choose v hv0 hv using hv
  have hli : LinearIndependent ℂ v := by
    have := Module.End.eigenvectors_linearIndependent' (Matrix.toLin' M) z hz v fun j => by
      refine ⟨?_, hv0 j⟩
      rw [Module.End.mem_eigenspace_iff]
      simpa using hv j
    exact this
  let P : Matrix (Fin N) (Fin N) ℂ := (Matrix.of v)ᵀ
  have hu : IsUnit P := by
    rw [← Matrix.linearIndependent_cols_iff_isUnit]
    exact hli
  refine ⟨hu.unit, z, hz, hr, ?_⟩
  show M * P = P * diagonal z
  ext a j
  have := congrFun (hv j) a
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
  rw [Matrix.mul_diagonal, Matrix.mul_apply]
  simpa [P, mul_comm] using this

theorem arch_bd (M B : Matrix (Fin N) (Fin N) ℂ) (hB : IsUnit B) (hM : Bᴴ * M = B) (hs : M.charpoly.Separable)
    (he : ∀ z : ℂ, M.charpoly.IsRoot z → ‖z‖ = 1) :
    ∃ c : ℝ, ∀ C : Matrix (Fin N) (Fin N) ℂ, Cᴴ * B * C = B → C * M = M * C → ∀ a a', ‖C a a'‖ ≤ c := by
  obtain ⟨P, z, hz, hr, hP⟩ := eig M hs
  have hzn : ∀ j, ‖z j‖ = 1 := fun j => he _ (hr j)
  have Pi1 : P.val * (P⁻¹).val = 1 := Units.mul_inv P
  have Pi2 : (P⁻¹).val * P.val = 1 := Units.inv_mul P
  set Q := (P⁻¹).val with hQ
  have hD : Q * M * P.val = diagonal z := by
    rw [mul_assoc, hP, ← mul_assoc, Pi2, one_mul]
  have hMh : Mᴴ * B = Bᴴ := by
    have := congrArg conjTranspose hM
    rwa [conjTranspose_mul, conjTranspose_conjTranspose] at this
  have hpres : Mᴴ * B * M = B := by rw [hMh, hM]
  set B' := P.valᴴ * B * P.val with hB'
  have hdp : (diagonal z)ᴴ * B' * diagonal z = B' := by
    have h1 : (diagonal z)ᴴ = P.valᴴ * Mᴴ * Qᴴ := by
      rw [← hD, conjTranspose_mul, conjTranspose_mul, mul_assoc]
    have h2 : Qᴴ * P.valᴴ = 1 := by rw [← conjTranspose_mul, Pi1, conjTranspose_one]
    rw [h1, hB', ← hD]
    calc P.valᴴ * Mᴴ * Qᴴ * (P.valᴴ * B * P.val) * (Q * M * P.val)
        = P.valᴴ * Mᴴ * (Qᴴ * P.valᴴ) * B * (P.val * Q) * M * P.val := by simp only [mul_assoc]
      _ = P.valᴴ * (Mᴴ * B * M) * P.val := by rw [h2, Pi1]; simp only [mul_assoc, mul_one]
      _ = _ := by rw [hpres]
  have hoff : ∀ j k, j ≠ k → B' j k = 0 := fun j k hjk => by
    have e := congrFun (congrFun hdp j) k
    rw [diagonal_conjTranspose, mul_diagonal, diagonal_mul] at e
    have hne : star (z j) * z k ≠ 1 := fun h => by
      have hzj : star (z j) * z j = 1 := by
        rw [Complex.star_def, Complex.conj_mul', hzn j]; simp
      exact hjk (hz (mul_left_cancel₀ (a := star (z j)) (fun h0 => by simp [h0] at hzj) (hzj.trans h.symm)))
    by_contra h0
    apply hne
    have : (star (z j) * z k) * B' j k = 1 * B' j k := by
      simp only [Pi.star_apply] at e
      linear_combination e
    exact mul_right_cancel₀ h0 this
  have hB'u : IsUnit B' := by
    have hPu : IsUnit P.val := P.isUnit
    have hPh : IsUnit P.valᴴ := by
      refine (Matrix.isUnit_iff_isUnit_det _).2 ?_
      rw [Matrix.det_conjTranspose]
      exact ((Matrix.isUnit_iff_isUnit_det _).1 hPu).star
    exact (hPh.mul hB).mul hPu
  have hdiag : ∀ j, B' j j ≠ 0 := fun j h0 => by
    have hd : B' = diagonal fun j => B' j j := by
      ext a b
      by_cases e : a = b
      · subst e; simp
      · simp [diagonal_apply_ne _ e, hoff a b e]
    have := (Matrix.isUnit_iff_isUnit_det _).1 hB'u
    rw [hd, det_diagonal] at this
    exact (Finset.prod_ne_zero_iff.1 this.ne_zero) j (Finset.mem_univ j) h0
  refine ⟨∑ a, ∑ a', ∑ k, ‖P.val a k‖ * ‖Q k a'‖ + 0, fun C hC hCM a a' => ?_⟩
  set C' := Q * C * P.val with hC'
  have hCC : C = P.val * C' * Q := by
    rw [hC']
    calc C = (P.val * Q) * C * (P.val * Q) := by rw [Pi1]; simp
      _ = _ := by simp only [mul_assoc]
  have hcomm : C' * diagonal z = diagonal z * C' := by
    rw [← hD, hC']
    calc Q * C * P.val * (Q * M * P.val) = Q * C * (P.val * Q) * M * P.val := by simp only [mul_assoc]
      _ = Q * (C * M) * P.val := by rw [Pi1]; simp only [mul_assoc, mul_one]
      _ = Q * (M * C) * P.val := by rw [hCM]
      _ = Q * M * (P.val * Q) * C * P.val := by rw [Pi1]; simp only [mul_assoc, mul_one]
      _ = _ := by simp only [mul_assoc]
  have hCd : C' = diagonal C'.diag := by
    ext a b
    by_cases e : a = b
    · subst e; simp
    · rw [diagonal_apply_ne _ e]
      have e2 := congrFun (congrFun hcomm a) b
      rw [mul_diagonal, diagonal_mul] at e2
      have : (z b - z a) * C' a b = 0 := by rw [sub_mul, mul_comm (z b), e2]; ring
      exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 fun h => e (hz h).symm)
  have hiso : C'ᴴ * B' * C' = B' := by
    have h2 : Qᴴ * P.valᴴ = 1 := by rw [← conjTranspose_mul, Pi1, conjTranspose_one]
    rw [hC', hB', conjTranspose_mul, conjTranspose_mul]
    calc P.valᴴ * (Cᴴ * Qᴴ) * (P.valᴴ * B * P.val) * (Q * C * P.val)
        = P.valᴴ * Cᴴ * (Qᴴ * P.valᴴ) * B * (P.val * Q) * C * P.val := by simp only [mul_assoc]
      _ = P.valᴴ * (Cᴴ * B * C) * P.val := by rw [h2, Pi1]; simp only [mul_assoc, mul_one]
      _ = _ := by rw [hC]
  have hd1 : ∀ k, ‖C' k k‖ = 1 := fun k => by
    have e := congrFun (congrFun hiso k) k
    rw [hCd, diagonal_conjTranspose, mul_diagonal, diagonal_mul] at e
    simp only [Matrix.diag_apply, Pi.star_apply] at e
    have e' : (star (C' k k) * C' k k) * B' k k = 1 * B' k k := by
      linear_combination e
    have e3 := mul_right_cancel₀ (hdiag k) e'
    rw [Complex.star_def, Complex.conj_mul'] at e3
    have e4 : ‖C' k k‖ ^ 2 = 1 := by exact_mod_cast e3
    nlinarith [norm_nonneg (C' k k), sq_nonneg (‖C' k k‖ - 1), sq_nonneg (‖C' k k‖ + 1)]
  have hent : C a a' = ∑ k, P.val a k * C' k k * Q k a' := by
    conv_lhs => rw [hCC, hCd]
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_diagonal]; rfl
  have b1 : ‖C a a'‖ ≤ ∑ k, ‖P.val a k‖ * ‖Q k a'‖ := by
    rw [hent]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_mul, norm_mul, hd1, mul_one]
  rw [add_zero]
  refine b1.trans ?_
  have nn : ∀ a a', 0 ≤ ∑ k, ‖P.val a k‖ * ‖Q k a'‖ := fun a a' =>
    Finset.sum_nonneg fun k _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  exact (Finset.single_le_sum (f := fun a' => ∑ k, ‖P.val a k‖ * ‖Q k a'‖) (fun b _ => nn a b) (Finset.mem_univ a')).trans
    (Finset.single_le_sum (f := fun a => ∑ a', ∑ k, ‖P.val a k‖ * ‖Q k a'‖)
      (fun b _ => Finset.sum_nonneg fun c _ => nn b c) (Finset.mem_univ a))

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem sep_char {F : Type} [Field F] (γ : Matrix (Fin N) (Fin N) F) (φ : F →+* ℂ) (h1 : (minpoly F γ).Separable)
    (h2 : (minpoly F γ).natDegree = N) : (γ.map φ).charpoly.Separable := by
  have e1 : γ.charpoly = minpoly F γ := by
    refine Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (Matrix.isIntegral γ)) (Matrix.charpoly_monic _)
      (Matrix.minpoly_dvd_charpoly _) ?_
    rw [h2, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have e2 : (γ.map φ).charpoly = (γ.charpoly).map φ := Matrix.charpoly_map _ _
  rw [e2, e1]
  exact h1.map

theorem psi_star (i : (A0 E n).I) (x : StandardMatrixAlgebra E (n + 1)) : (A0 E n).ψ i (star x) = ((A0 E n).ψ i x)ᴴ := by
  have := (A0 E n).adj i x
  simpa [A0] using this

theorem commute_norm_of_star_mul_mul_eq {b c : (StandardMatrixAlgebra E (n + 1))ˣ} (h : star c * b * c = b) : c * twistedNorm₂ b = twistedNorm₂ b * c := by
  have h2 : star c * star b * c = star b := by
    have := congrArg star h
    simpa [star_mul, mul_assoc] using this
  have e : (star b)⁻¹ * b = c⁻¹ * ((star b)⁻¹ * b) * c := by
    calc _ = (star c * star b * c)⁻¹ * (star c * b * c) := by rw [h2, h]
      _ = _ := by group
  show c * ((star b)⁻¹ * b) = ((star b)⁻¹ * b) * c
  calc c * ((star b)⁻¹ * b) = c * (c⁻¹ * ((star b)⁻¹ * b) * c) := by rw [← e]
    _ = _ := by group

theorem dsc (S : UnitaryBaseChange.SoftAt (A0 E n)) (b : (StandardMatrixAlgebra E (n + 1))ˣ) (hr : IsRegularSemisimpleUnit (E := E) (n + 1) (twistedNorm₂ b))
    (he : (A0 E n).EllI (twistedNorm₂ b)) : UnitaryBaseChange.Ct.MeetsCompactsFinitely ((twC b).map (rat (E := E))) := fun Q hQ => by
  have key : ∀ i, ∃ c : ℝ, ∀ C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ, Cᴴ * (A0 E n).ψ i b.val * C = (A0 E n).ψ i b.val →
      C * (A0 E n).ψ i (twistedNorm₂ b).val = (A0 E n).ψ i (twistedNorm₂ b).val * C → ∀ a a', ‖C a a'‖ ≤ c := fun i => by
    refine arch_bd _ _ ?_ ?_ ?_ (he i)
    · exact (b.isUnit).map ((A0 E n).ψ i)
    · rw [← psi_star, ← map_mul]
      congr 1
      show star b.val * ((star b)⁻¹ * b).val = b.val
      rw [Units.val_mul, ← mul_assoc, ← Units.coe_star, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
    · exact sep_char _ (AutomorphicRepresentationsGL.coE i) hr.1 hr.2
  choose c hc using key
  obtain ⟨c0, hc0⟩ := Finite.exists_le c
  refine (((S.2.2.2.2.2.2.2.2.2 _ c0 (hQ.image Units.continuous_val)).preimage Units.val_injective.injOn).image
    rat).subset fun t ⟨h1, h2⟩ => ?_
  obtain ⟨y, hy, rfl⟩ := h2
  have hy' : star y * b * y = b := hy
  refine ⟨y, ⟨⟨_, h1, rfl⟩, fun i a a' => le_trans (hc i _ ?_ ?_ a a') (hc0 i)⟩, rfl⟩
  · rw [← psi_star, ← map_mul, ← map_mul]
    congr 1
    exact congrArg Units.val hy'
  · rw [← map_mul, ← map_mul]
    congr 1
    exact congrArg Units.val (commute_norm_of_star_mul_mul_eq hy')
end UnitaryTraceFormula.TwistedDistributionEigensystem
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Polynomial Filter
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
open UnitaryBaseChange.CocompactLatticeForms
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula
namespace SplitPlaceFrame
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E]
  {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ}
  {A : Arc (E := E) 𝔅 N}
theorem ex_hf (hs : ∀ i a, A.sg i a = 1) (l : AlgebraicWeight₂ A) : ∃ b, Hf l.ρ b := by
  choose P P' h1 h2 hu using fun i => Wt.ex_P (ξ := l.ξ i) (l.hw i).1
  refine ⟨bq (tm P), hf_of (Q' := tm P') ?_ ?_ fun γ => ?_⟩
  · rw [← piKronecker_mul₅, ← piKronecker_one₄]
    exact congrArg tm (funext h2)
  · rw [← piKronecker_mul₅, ← piKronecker_one₄]
    exact congrArg tm (funext h1)
  · have e : tm P * l.ρ γ * tm P' = tm fun i => P i * l.ξ i (A.gl i γ.1) * P' i := by
      rw [piKronecker_mul₅, piKronecker_mul₅]
      rfl
    rw [e, piKronecker_conjTranspose₂, ← piKronecker_mul₅, ← piKronecker_one₄]
    exact congrArg tm (funext fun i => hu i _ (arch_mem_unitary_of_definite A hs i γ))
theorem rho_tr (l : AlgebraicWeight₂ A) (γ : UnitarySubgroupOfUnits 𝔅) : (l.ρ γ).trace = ∏ i, (l.ξ i (A.gl i γ.1)).trace :=
  trace_tm_eq_prod_trace _
theorem isAlgebraicAutomorphicForms_formSpace (l : AlgebraicWeight₂ A) : IsAlgebraicAutomorphicForms (FmR (rationalUnitaryInclusion (E := E) (𝔅 := 𝔅)) l.ρ) l (EquivariantSmoothForms rationalUnitaryInclusion l.ρ).subtype :=
  ⟨Subtype.val_injective, fun F => ⟨fun ⟨y, e⟩ => e ▸ y.2, fun hF => ⟨⟨F, hF⟩, rfl⟩⟩, fun x y g => rfl⟩
end SplitPlaceFrame
open SplitPlaceFrame in
theorem gD : DefiniteGroupStatement := by
  intro h0 E _ _ N 𝔅 _ _ _ _ _ A q hN hs l
  have L := lat A hN hs
  have hG : LocalHarmonicAnalysis.HasCompactOpenSubgroupBasis (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅) := Sf.locallyProfinite_finAdelicUnitary
  obtain ⟨b, hb⟩ := ex_hf hs l
  refine ⟨FmR rationalUnitaryInclusion l.ρ, (EquivariantSmoothForms rationalUnitaryInclusion l.ρ).subtype, isAlgebraicAutomorphicForms_formSpace l, ⟨formsRep_smooth, formsRep_admissible L hG, formsRep_isUnitarizableSmooth L hG hb⟩, fun μ h1 => ?_⟩
  have h2 := L.unimod hG μ
  have := Sf.unimodular_haar_finAdelicUnitary μ h1 h2
  refine ⟨h2, fun f lcc hr => ?_⟩
  rw [tr_cls L hG l.ρ μ lcc, UnitaryEllipticSum]
  refine finsum_congr fun c => ?_
  split_ifs with hg
  · have e : l.χ (minpoly E (Quotient.out c).1.val) = (l.ρ (Quotient.out c)).trace := by
      rw [rho_tr, AlgebraicWeight₂.χ]
      exact UnitaryGeometricSide.chi_eq A hN _ (fun i x y => by rw [map_mul, map_mul, Matrix.trace_mul_comm]) _ hg.1.1 hg.1.2
    rw [e]
  · have hr' : ¬ IsRegularSemisimpleUnit (E := E) N (Quotient.out c).1 := fun h => hg ⟨h, ell_of A hs _⟩
    have z : (fun g : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅 => f (g⁻¹ * rationalUnitaryInclusion (Quotient.out c) * g).1) = fun _ => 0 := funext fun x => by
      by_contra n0
      exact hr' (hr _ x n0)
    have e0 : discreteQuotientIntegral ((Subgroup.centralizer {Quotient.out c}).map rationalUnitaryInclusion) μ
        (fun g : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅 => f (g⁻¹ * rationalUnitaryInclusion (Quotient.out c) * g).1) = 0 := by
      rw [z]; simp [discreteQuotientIntegral]
    exact mul_eq_zero_of_right _ e0
end UnitaryTraceFormula
end
end
