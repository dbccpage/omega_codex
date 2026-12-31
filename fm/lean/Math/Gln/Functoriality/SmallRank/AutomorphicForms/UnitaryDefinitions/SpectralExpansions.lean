import Gln.Functoriality.SmallRank.TraceFormula.ParabolicDescent.Resultant
import Gln.Functoriality.SmallRank.AutomorphicForms.LatticeDatum.SpectralComparison
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryLatticeDatum.TraceIdentity
import Gln.Functoriality.SmallRank.HeckeAlgebras.SphericalOperators.DoubleCosetSums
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
structure SpectralExpansionFamily (E : Type) [Field E] [NumberField E] (N : ℕ) : Type 1 where
  ι : Type
  c : ι → ℂ
  θ : ι → ∀ w : Pl E, (GLv (Fin N) w → ℂ) → ℂ
  s : ι → Pl E → Option (Multiset ℂ)
section ex
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N a b : ℕ} (X : SpectralExpansionFamily E N) (W : UnitaryTraceComparison.Half E)
def SpectralExpansionFamily.tm (i : X.ι) (τ : ProductTestFunction₅ E N) : ℂ := ∏ᶠ w ∈ W.W, X.θ i w (τ.f w)
def SpectralExpansionFamily.val (τ : ProductTestFunction₅ E N) : ℂ := ∑ᶠ i, X.c i * X.tm W i τ
def SpectralExpansionFamily.In (S : Finset (Pl E)) (lam : Pl E → Multiset ℂ) (i : X.ι) : Prop := ∀ w ∈ W.W, w ∉ S → X.s i w = some (lam w)
def SpectralExpansionFamily.part (S : Finset (Pl E)) (lam : Pl E → Multiset ℂ) (τ : ProductTestFunction₅ E N) : ℂ := ∑ᶠ i ∈ {i | X.In W S lam i}, X.c i * X.tm W i τ
structure SpectralExpansionFamily.Ok (R : Finset (Pl E)) : Prop where
  lin : ∀ i, ∀ w ∈ W.W, ∀ f f' (c : ℂ), IsCompactConjugationInvariant f → IsCompactConjugationInvariant f' → X.θ i w (c • f + f') = c * X.θ i w f + X.θ i w f'
  nsp : ∀ i, ∀ w ∈ W.W, w ∉ R → X.s i w = none → ∀ f, IsCompactConjugationInvariant f → BiInv (Kw w N) f → X.θ i w f = 0
  sph : ∀ i, ∀ w ∈ W.W, w ∉ R → ∀ α, X.s i w = some α → α.card = N ∧ 0 ∉ α ∧ X.θ i w (one w N) = 1 ∧
    ∀ f, IsCompactConjugationInvariant f → BiInv (Kw w N) f → ∀ k ≤ N, X.θ i w (hL (tk w N k) f) = ev w N k α * X.θ i w f ∧
      X.θ i w (hL (tk w N k)⁻¹ f) = ev w N k (α.map (·⁻¹)) * X.θ i w f
  ae : ∀ i, ∀ᶠ w in cofinite, w ∈ W.W → (X.s i w).isSome
  fin : ∀ m : Pl E → ℕ, (∀ᶠ w in cofinite, m w = 0) →
    {i | X.c i ≠ 0 ∧ ∀ w ∈ W.W, ∃ f, IsCompactConjugationInvariant f ∧ BiInv (PrincipalCongruenceSubgroup₆ w N (m w)) f ∧ X.θ i w f ≠ 0}.Finite
def IsRegularUnitOutside (S : Finset (Pl E)) (u : Pl E) (τ : ProductTestFunction₅ E N) : Prop := SupportedOnRegularSemisimple (τ.f u) ∧ ∀ w ∈ W.W, w ∉ S → τ.f w = one w N
def SpectralExpansionFamily.Rep (t : ProductTestFunction₅ E N → ℂ) : Prop := ∀ τ : ProductTestFunction₅ E N, (∃ u ∈ W.W, SupportedOnRegularSemisimple (τ.f u)) → t τ = X.val W τ
def SpectralExpansionFamily.sum {J : Type} (z : J → ℂ) (Y : J → SpectralExpansionFamily E N) : SpectralExpansionFamily E N :=
  ⟨Σ j, (Y j).ι, fun p => z p.1 * (Y p.1).c p.2, fun p => (Y p.1).θ p.2, fun p => (Y p.1).s p.2⟩
def twistedParameterSum (μ : AutomorphicRepresentationsGL.Hecke E) (a b : ℕ) (w : Pl E) (α β : Multiset ℂ) : Multiset ℂ :=
  α.map (fun z : ℂ => z * ((μ.loc w (SymplecticTransfer.unif w) : ℂ) ^ b)⁻¹) + β.map fun z : ℂ => z * ((μ.loc w (SymplecticTransfer.unif w) : ℂ) ^ a)⁻¹
def SpectralExpansionFamily.box (μ : AutomorphicRepresentationsGL.Hecke E) (X : SpectralExpansionFamily E a) (Y : SpectralExpansionFamily E b) : SpectralExpansionFamily E (a + b) := ⟨X.ι × Y.ι, fun p => X.c p.1 * Y.c p.2,
  fun p w f => X.θ p.1 w fun x => Y.θ p.2 w fun y => leviTransfer μ f x y,
  fun p w => (X.s p.1 w).bind fun α => (Y.s p.2 w).map fun β => twistedParameterSum μ a b w α β⟩
def UnrOff (μ : AutomorphicRepresentationsGL.Hecke E) (R : Finset (Pl E)) : Prop := ∀ w ∉ R, ∀ x : (Fv E w)ˣ, ‖x.val‖ = 1 → μ.loc w x = 1
end ex
def HeckeConstantTerms : Prop := LocalOrbitalIntegralBasics → ForallNumberFieldPlaces fun E _ _ w => ∀ (a b : ℕ) (f : GLv (Fin (a + b)) w → ℂ), IsLocallyConstantCompactSupport₂ f → BiInv (Kw w _) f → ∀ k ≤ a + b,
  ∀ x y, flat (hL (tk w _ k) f) x y = ∑ p ∈ Finset.range (a + 1) ×ˢ Finset.range (b + 1) with p.1 + p.2 = k,
      ((SymplecticTransfer.qv w : ℂ) ^ (p.1 * p.2))⁻¹ * hL (tk w a p.1) (fun x' => hL (tk w b p.2) (flat f x') y) x ∧
    flat (hL (tk w _ k)⁻¹ f) x y = ∑ p ∈ Finset.range (a + 1) ×ˢ Finset.range (b + 1) with p.1 + p.2 = k,
      (SymplecticTransfer.qv w : ℂ) ^ (p.1 * (b - p.2) + p.2 * a) * hL (tk w a p.1)⁻¹ (fun x' => hL (tk w b p.2)⁻¹ (flat f x') y) x
def HeckePreservesSpherical : Prop := LocalOrbitalIntegralBasics → ForallNumberFieldPlaces fun E _ _ w => ∀ (N : ℕ) (t : GLv (Fin N) w), (UnitaryTraceComparison.dc (Kw w N) t).Finite ∧
  ∀ f, IsLocallyConstantCompactSupport₂ f → BiInv (Kw w N) f → IsCompactConjugationInvariant f ∧ IsLocallyConstantCompactSupport₂ (hL t f) ∧ BiInv (Kw w N) (hL t f) ∧
    ∀ x, hL t f x = ∑ᶠ c ∈ UnitaryTraceComparison.dc (Kw w N) t, f (c.out⁻¹ * x)
def SatakeSystemSeparation : Prop := LocalOrbitalIntegralBasics → HeckePreservesSpherical → ForallCMFields fun E _ _ _ => ∀ (N : ℕ) (W : UnitaryTraceComparison.Half E) (R : Finset (Pl E)),
  (∀ (X : SpectralExpansionFamily E N) S (τ : ProductTestFunction₅ E N), X.Ok W R → R ⊆ S → (∀ w ∈ W.W, w ∉ S → τ.f w = one w N) →
    {i | X.c i * X.tm W i τ ≠ 0}.Finite ∧ (X.val W τ ≠ 0 → ∃ lam, X.part W S lam τ ≠ 0) ∧
    ((∀ τ' : ProductTestFunction₅ E N, (∀ w ∈ S, τ'.f w = τ.f w) → (∀ w ∈ W.W, w ∉ S → BiInv (Kw w N) (τ'.f w)) → X.val W τ' = 0) →
      ∀ lam, X.part W S lam τ = 0)) ∧
  ∀ (J : Type) [Fintype J] (z : J → ℂ) (Y : J → SpectralExpansionFamily E N), (∀ j, (Y j).Ok W R) → (SpectralExpansionFamily.sum z Y).Ok W R ∧
    ∀ τ, (SpectralExpansionFamily.sum z Y).val W τ = ∑ j, z j * (Y j).val W τ ∧
      ∀ S lam, (SpectralExpansionFamily.sum z Y).part W S lam τ = ∑ j, z j * (Y j).part W S lam τ
def BoxProductProperties : Prop := LocalInputs₃ → HeckePreservesSpherical → HeckeConstantTerms → TestFunctionTransfer → SatakeSystemSeparation → OrbitalEulerProduct₂ → ForallCMFields fun E _ _ _ => UnitaryLift.Unr E → ∀ (a b : ℕ) (W : UnitaryTraceComparison.Half E) R μ
  (X : SpectralExpansionFamily E a) (Y : SpectralExpansionFamily E b), UnrOff μ R → X.Ok W R → Y.Ok W R → (SpectralExpansionFamily.box μ X Y).Ok W R ∧
  (∀ l l', X.Rep W (St W l) → Y.Rep W (St W l') → (SpectralExpansionFamily.box μ X Y).Rep W (StableBoxProduct W μ l l')) ∧
  ∀ S u lam (τ : ProductTestFunction₅ E (a + b)), R ⊆ S → u ∈ S → IsRegularUnitOutside W S u τ →
    ((SpectralExpansionFamily.box μ X Y).part W S lam τ ≠ 0 → ∃ lA lB g h, IsRegularUnitOutside W S u g ∧ IsRegularUnitOutside W S u h ∧ X.part W S lA g ≠ 0 ∧ Y.part W S lB h ≠ 0 ∧
      ∀ w ∈ W.W, w ∉ S → lam w = twistedParameterSum μ a b w (lA w) (lB w)) ∧
    ∀ (X' : SpectralExpansionFamily E a) (Y' : SpectralExpansionFamily E b) lA lB, X'.Ok W R → Y'.Ok W R → (∀ w ∈ W.W, w ∉ S → lam w = twistedParameterSum μ a b w (lA w) (lB w)) →
      (∀ lA' lB' g h, IsRegularUnitOutside W S u g → IsRegularUnitOutside W S u h → X.part W S lA' g ≠ 0 → Y.part W S lB' h ≠ 0 →
        (∀ w ∈ W.W, w ∉ S → lam w = twistedParameterSum μ a b w (lA' w) (lB' w)) → ∀ w ∈ W.W, w ∉ S → lA' w = lA w ∧ lB' w = lB w) →
      (∀ g, IsRegularUnitOutside W S u g → X.part W S lA g = X'.part W S lA g) → (∀ h, IsRegularUnitOutside W S u h → Y.part W S lB h = Y'.part W S lB h) →
      (SpectralExpansionFamily.box μ X Y).part W S lam τ = ∑ᶠ p ∈ {p : X'.ι × Y'.ι | X'.In W S lA p.1 ∧ Y'.In W S lB p.2},
        X'.c p.1 * Y'.c p.2 * (SpectralExpansionFamily.box μ X' Y').tm W p τ
section rep
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {N : ℕ}
def auxiliaryDatum (ι : Type) (c : ι → ℂ) (σ : ι → ∀ w : Pl E, Rp (GLv (Fin N) w)) : SpectralExpansionFamily E N :=
  ⟨ι, c, fun i w => trK (σ i w), fun i w => if (σ i w).Sph then some (AutomorphicTensorProduct.sat (σ i w)) else none⟩
def hex (c : Cusp E (Fin N) → ℂ) : SpectralExpansionFamily E N := auxiliaryDatum _ c fun Pi w => Pi.loc w
def Coh (a : (E →+* ℂ) → Fin N → ℤ) (Pi : Cusp E (Fin N)) : Prop := Pi.Unitary ∧ IsConjugateSelfDual₂ Pi ∧ Pi.Wt a
def SphIn (Pi : Cusp E (Fin N)) : Prop := ∀ w, cP w = w → (Pi.loc w).Sph
def HasInfinitesimalCharacterOfWeight (B : AutomorphicTensorProduct.Isob E) (l : Wt E N) : Prop := ∀ i : AutomorphicRepresentationsGL.CP E,
  (B.bind fun π => π.f.inf (AutomorphicRepresentationsGL.coE i)) = AutomorphicRepresentationsGL.ms (fun j => -((l i j : ℂ) + AutomorphicRepresentationsGL.rhoB N j)) ∧
  (B.bind fun π => π.f.inf (ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i))) = AutomorphicRepresentationsGL.ms fun j => (l i j : ℂ) + AutomorphicRepresentationsGL.rhoB N j
def IsIsobaricOfWeightAndSatakeSystem (W : UnitaryTraceComparison.Half E) (l : Wt E N) (lam : Pl E → Multiset ℂ) (B : AutomorphicTensorProduct.Isob E) : Prop := AutomorphicTensorProduct.rank B = N ∧ HasInfinitesimalCharacterOfWeight B l ∧
  ∀ᶠ w in cofinite, w ∈ W.W → AutomorphicTensorProduct.satI B w = lam w ∧ AutomorphicTensorProduct.satI B (cP w) = (lam w).map (·⁻¹)
def IsNoncuspidalSystem (W : UnitaryTraceComparison.Half E) (l : Wt E N) (lam : Pl E → Multiset ℂ) : Prop := ∃ B, 2 ≤ B.card ∧ IsIsobaricOfWeightAndSatakeSystem W l lam B
variable {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅]
  {A : Arc (E := E) 𝔅 N} (q : HermitianMatrixFrame A) (M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅))
def IsSplitLocalComponent (Y : Submodule ℂ M.Y) (w : Pl E) (ρ : Rp (GLv (Fin N) w)) : Prop := ρ.Good ∧ ∃ j : ρ.Y →ₗ[ℂ] M.Y, j ≠ 0 ∧
  (∀ y, j y ∈ Y) ∧ ∀ g : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅, (∀ u, u ≠ w → u ≠ cP w → cp u (q.e g.1) = 1) → ∀ y, j (ρ.π (cp w (q.e g.1)) y) = M.π g (j y)
def IsSphericalAtInertPlaces (Y : Submodule ℂ M.Y) : Prop := ∃ y ∈ Y, y ≠ 0 ∧ ∀ g : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅,
  (∀ w, if cP w = w then cp w (q.e g.1) ∈ Kw w N else cp w (q.e g.1) = 1) → M.π g y = y
structure UnitaryTraceExpansion (W : UnitaryTraceComparison.Half E) (ι : Type) (c : ι → ℕ) (Y : ι → Submodule ℂ M.Y) (σ : ι → ∀ w : Pl E, Rp (GLv (Fin N) w)) :
    Prop where
  pos : ∀ i, 0 < c i
  irr : ∀ i, IsIrreducibleSubrepresentation M (Y i) ∧ IsSphericalAtInertPlaces q M (Y i) ∧ ∀ w ∈ W.W, IsSplitLocalComponent q M (Y i) w (σ i w) ∧ SymplecticTransfer.Admis (σ i w).π ∧ IsUnitarizableSmooth (σ i w).π
  all : ∀ Y', IsIrreducibleSubrepresentation M Y' → IsSphericalAtInertPlaces q M Y' → ∃ i, ∀ w ∈ W.W, IsSplitLocalComponent q M Y' w (σ i w)
  uniq : ∀ Y', IsIrreducibleSubrepresentation M Y' → ∀ w, cP w ≠ w → (∃ ρ, IsSplitLocalComponent q M Y' w ρ) ∧ ∀ ρ ρ', IsSplitLocalComponent q M Y' w ρ → IsSplitLocalComponent q M Y' w ρ' → AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ'
  ok : (auxiliaryDatum ι (fun i => c i) σ).Ok W ∅
  tr : ∀ μ : Measure (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅), μ.IsHaarMeasure → μ.IsMulRightInvariant → ∀ τ : ProductTestFunction₅ E N,
    IsLocallyConstantCompactSupport₂ (fun g : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅 => fG W τ (q.e g.1)) ∧
    trR μ M (fun g => fG W τ (q.e g.1)) = μ.real {g | q.e g.1 ∈ EverywhereIntegralSet E N} * (auxiliaryDatum ι (fun i => c i) σ).val W τ
def TrU (l : AlgebraicWeight₂ A) : Prop := IsSmoothAdmissibleUnitarisable M ∧ ∀ μ : Measure (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅), μ.IsHaarMeasure → μ.IsMulRightInvariant ∧
  ∀ f : FiniteAdelicUnits₃ E 𝔅 → ℂ, IsLocallyConstantCompactSupport₂ (fun x : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅 => f x.1) →
    (∀ (b : UnitarySubgroupOfUnits 𝔅) (x : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅), f (x⁻¹ * rationalUnitaryInclusion b * x).1 ≠ 0 → IsRegularSemisimpleUnit (E := E) N b.1) →
    trR μ M (fun g => f g.1) = UnitaryEllipticSum A μ l.χ f
def IsAlgebraicAutomorphicForms (l : AlgebraicWeight₂ A) (i : M.Y →ₗ[ℂ] (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅 → (∀ i, Fin (l.d i)) → ℂ)) : Prop := Function.Injective i ∧
  (∀ F, F ∈ LinearMap.range i ↔ (∀ γ g, F (rationalUnitaryInclusion γ * g) = l.ρ γ *ᵥ F g) ∧
    ∃ U : Subgroup (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅), IsOpen (U : Set (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅)) ∧ ∀ u ∈ U, ∀ g, F (g * u) = F g) ∧
  ∀ x y g, i (M.π x y) g = i y (g * x)
end rep
def AllK (P : ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E], Prop) : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E], P E
def ForallCMAlgebraFrames (P : ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (N : ℕ) (𝔅 : Type) [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
    [StarModule E 𝔅] [FiniteDimensional E 𝔅] (A : Arc (E := E) 𝔅 N), HermitianMatrixFrame A → Prop) : Prop :=
  ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (N : ℕ) (𝔅 : Type) [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
    [StarModule E 𝔅] [FiniteDimensional E 𝔅] (A : Arc (E := E) 𝔅 N) (q : HermitianMatrixFrame A), 0 < N → P E N 𝔅 A q
def Lev {E : Type} [Field E] [NumberField E] (N : ℕ) (m : Pl E → ℕ) : Subgroup (SimpleTraceFormula.GF E N) := ⨅ w, (PrincipalCongruenceSubgroup₆ w N (m w)).comap (cp w)
section spec
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} {A' ι κ δ : Type} [NormedRing A'] [NormedAlgebra ℝ A']
  [FiniteDimensional ℝ A'] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] [Fintype δ] [DecidableEq δ]
def DD (l : AlgebraicWeight₂ (A0 E n)) (μ : Measure (FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)))) (M : Rp (FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)))) (I : Module.End ℂ M.Y)
    (φ : SimpleTraceFormula.GF E (n + 1) → ℂ) : ℂ :=
  2 * TwistedEllipticSum (A0 E n) μ l.χ (fun x => φ (e0 E _ x)) - finiteRankTrace₃ (I * opR μ M fun x => φ (e0 E _ x))
def SpecAt (l : AlgebraicWeight₂ (A0 E n)) (μ : Measure (FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)))) (M : Rp (FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)))) (I : Module.End ℂ M.Y) :
    Prop := ∀ m : Pl E → ℕ, (∀ᶠ w in cofinite, m w = 0) → (∀ w, m (cP w) = m w) → (∀ w, cP w = w → m w = 0) →
  ∃ 𝒟 : Finset (AutomorphicTensorProduct.Isob E), (∀ B ∈ 𝒟, 2 ≤ B.card ∧ AutomorphicTensorProduct.rank B = n + 1 ∧ HasInfinitesimalCharacterOfWeight B (wt l) ∧ ∀ w, m w = 0 → AutomorphicTensorProduct.SphI B w) ∧
    ∀ (u : Pl E) (V : Finset (Pl E)) (φ : SimpleTraceFormula.GF E (n + 1) → ℂ) (P : MvPolynomial (V × Fin (n + 1)) ℂ), cP u ≠ u →
      (∀ w ∈ V, m w = 0 ∧ cP w ≠ w ∧ w ≠ u ∧ w ≠ cP u) → IsLocallyConstantCompactSupport₂ φ → BiInv (Lev (n + 1) m) φ →
      (∀ x, φ x ≠ 0 → (cp u (twistedNorm₂ x)).val.charpoly.Separable) → (∀ B ∈ 𝒟, evP V P (AutomorphicTensorProduct.satI B) = 0) →
      ∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ k : ℕ, ‖DD l μ M I (hP V (P ^ k) φ)‖ ≤ C * η ^ k
end spec
def TwistedSpectralExpansion : Prop := AllK fun E _ _ => ∀ n, UnitaryLift.Unr E → (n + 1) / 2 + 1 ≤ Fintype.card (AutomorphicRepresentationsGL.CP E) → ∀ l : AlgebraicWeight₂ (A0 E n),
  ∃ (A' ι κ δ : Type) (_ : NormedRing A') (_ : NormedAlgebra ℝ A') (_ : FiniteDimensional ℝ A') (_ : Fintype ι)
    (_ : LinearOrder ι) (_ : Fintype κ) (_ : DecidableEq κ) (_ : Fintype δ) (_ : DecidableEq δ)
    (S : Sym (A0 E n).ArchimedeanGLProduct A' ι κ) (w : S.CoefficientSystem δ), GeneralLinearSymmetricSpaceData l.ξ S w ∧ ArchimedeanWeightProperties (fun i => l.a ((A0 E n).φ i)) S w ∧
    ∀ d : LatticeDatumChoices E n, letI := d.lgH; letI := d.lgF
      ∀ M i I, IsHarm d.g w 1 M i I → SpecAt l d.μf M I
end UnitaryTraceFormula
end
end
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
namespace ExpansionSeparation

theorem multiset_eq_of_esymm_eq₄ {N : ℕ} {s t : Multiset ℂ} (hs : Multiset.card s = N) (ht : Multiset.card t = N)
    (h : ∀ k ≤ N, s.esymm k = t.esymm k) : s = t := by
  have e : (s.map fun r => (X : ℂ[X]) + C r).prod = (t.map fun r => (X : ℂ[X]) + C r).prod := by
    rw [Multiset.prod_X_add_C_eq_sum_esymm, Multiset.prod_X_add_C_eq_sum_esymm, hs, ht]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [h j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))]
  have key : ∀ u : Multiset ℂ, (u.map fun r => (X : ℂ[X]) + C r).prod.roots = u.map Neg.neg := by
    intro u
    have : (u.map fun r => (X : ℂ[X]) + C r) = ((u.map Neg.neg).map fun a => (X : ℂ[X]) - C a) := by
      rw [Multiset.map_map]
      refine Multiset.map_congr rfl fun x _ => ?_
      simp
    rw [this, roots_multiset_prod_X_sub_C]
  have e2 : s.map Neg.neg = t.map Neg.neg := by rw [← key, ← key, e]
  exact Multiset.map_injective neg_injective e2

theorem fp_step {α : Type} (W : Set α) (g g' : α → ℂ) (w0 : α) (x : ℂ) (hw : w0 ∈ W)
    (h1 : ∀ w ∈ W, w ≠ w0 → g' w = g w) (h2 : g' w0 = x * g w0)
    (hf : (Function.mulSupport (Set.mulIndicator W g)).Finite) :
    ∏ᶠ w ∈ W, g' w = x * ∏ᶠ w ∈ W, g w := by
  rw [finprod_mem_def, finprod_mem_def]
  have e : Set.mulIndicator W g' = fun w => (if w = w0 then x else 1) * Set.mulIndicator W g w := by
    funext w
    by_cases hw' : w ∈ W
    · by_cases h : w = w0
      · subst h; simp [Set.mulIndicator_of_mem hw', h2]
      · simp [Set.mulIndicator_of_mem hw', h, h1 w hw' h]
    · have : w ≠ w0 := fun h => hw' (h ▸ hw)
      simp [Set.mulIndicator_of_notMem hw', this]
  rw [e, finprod_mul_distrib _ hf, finprod_eq_single _ w0 (fun y hy => by simp [hy])]
  · simp
  · exact (Set.finite_singleton w0).subset fun y hy => by
      by_contra h
      exact hy (by simp [show y ≠ w0 from h])

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}

theorem one_bi (w : Pl E) : BiInv (Kw w N) (one w N) := fun k hk x =>
  ⟨by simp [one, Subgroup.mul_mem_cancel_left _ hk], by simp [one, Subgroup.mul_mem_cancel_right _ hk]⟩

theorem lev (h0 : LocalOrbitalIntegralBasics) (τ : ProductTestFunction₅ E N) : ∃ m : Pl E → ℕ, (∀ᶠ w in cofinite, m w = 0) ∧
    ∀ w, BiInv (PrincipalCongruenceSubgroup₆ w N (m w)) (τ.f w) := by
  have : ∀ w, ∃ m : ℕ, (τ.f w = one w N → m = 0) ∧ BiInv (PrincipalCongruenceSubgroup₆ w N m) (τ.f w) := by
    intro w
    by_cases h : τ.f w = one w N
    · refine ⟨0, fun _ => rfl, ?_⟩
      rw [(h0 E w N).2.2.2.2.1, h]; exact one_bi w
    · obtain ⟨m, hm⟩ := (h0 E w N).2.2.2.2.2.2.1 _ (τ.cj w).1
      exact ⟨m, fun h' => absurd h' h, hm⟩
  choose m h1 h2 using this
  exact ⟨m, τ.ae.mono fun w hw => h1 w hw, h2⟩

section ok
variable {X : SpectralExpansionFamily E N} {W : UnitaryTraceComparison.Half E} {R : Finset (Pl E)}

theorem fs (ok : X.Ok W R) (i : X.ι) (τ : ProductTestFunction₅ E N) :
    (Function.mulSupport (Set.mulIndicator W.W fun w => X.θ i w (τ.f w))).Finite := by
  have h : ∀ᶠ w in cofinite, Set.mulIndicator W.W (fun w => X.θ i w (τ.f w)) w = 1 := by
    have hR : ∀ᶠ w in cofinite, w ∉ R := R.finite_toSet.eventually_cofinite_notMem
    filter_upwards [τ.ae, ok.ae i, hR] with w h1 h2 h3
    by_cases hw : w ∈ W.W
    · rw [Set.mulIndicator_of_mem hw]
      obtain ⟨α, hα⟩ := Option.isSome_iff_exists.1 (h2 hw)
      rw [h1]; exact (ok.sph i w hw h3 α hα).2.2.1
    · exact Set.mulIndicator_of_notMem hw _
  exact Filter.eventually_cofinite.1 h

theorem expansionTerm_eq_zero_of_local_eq_zero (ok : X.Ok W R) (i : X.ι) (τ : ProductTestFunction₅ E N) (w : Pl E) (hw : w ∈ W.W)
    (h : X.θ i w (τ.f w) = 0) : X.tm W i τ = 0 := by
  unfold SpectralExpansionFamily.tm
  rw [finprod_mem_def]
  exact finprod_eq_zero _ w (by rw [Set.mulIndicator_of_mem hw, h]) (fs ok i τ)

theorem fin_supp (h0 : LocalOrbitalIntegralBasics) (ok : X.Ok W R) (τ : ProductTestFunction₅ E N) : {i | X.c i * X.tm W i τ ≠ 0}.Finite := by
  obtain ⟨m, hm, hb⟩ := lev h0 τ
  refine (ok.fin m hm).subset fun i hi => ⟨left_ne_zero_of_mul hi, fun w hw => ⟨τ.f w, τ.cj w, hb w, fun h => ?_⟩⟩
  exact right_ne_zero_of_mul hi (expansionTerm_eq_zero_of_local_eq_zero ok i τ w hw h)
end ok

def tf (l : List (Pl E × ℕ)) (w : Pl E) : GLv (Fin N) w → ℂ :=
  l.foldr (fun p g => if p.1 = w then hL (tk w N p.2) g else g) (one w N)

theorem tf_cons_apply_eq_ite (p : Pl E × ℕ) (l : List (Pl E × ℕ)) (w : Pl E) : (tf (p :: l) w : GLv (Fin N) w → ℂ) =
    if p.1 = w then hL (tk w N p.2) (tf l w) else tf l w := rfl

theorem tf_lcc_and_biInv (h0 : LocalOrbitalIntegralBasics) (h1 : HeckePreservesSpherical) (l : List (Pl E × ℕ)) (w : Pl E) :
    IsLocallyConstantCompactSupport₂ (tf l w : GLv (Fin N) w → ℂ) ∧ BiInv (Kw w N) (tf l w : GLv (Fin N) w → ℂ) := by
  induction l with
  | nil => exact ⟨(h0 E w N).2.2.2.1.1, one_bi w⟩
  | cons p l ih =>
    rw [tf_cons_apply_eq_ite]
    split_ifs
    · have := (h1 h0 E w N (tk w N p.2)).2 _ ih.1 ih.2
      exact ⟨this.2.1, this.2.2.1⟩
    · exact ih

theorem conjInvariant_heckeTestFunction (h0 : LocalOrbitalIntegralBasics) (h1 : HeckePreservesSpherical) (l : List (Pl E × ℕ)) (w : Pl E) : IsCompactConjugationInvariant (tf l w : GLv (Fin N) w → ℂ) :=
  ((h1 h0 E w N 1).2 _ (tf_lcc_and_biInv h0 h1 l w).1 (tf_lcc_and_biInv h0 h1 l w).2).1

theorem heckeTestFunction_eq_one_of_forall_ne (l : List (Pl E × ℕ)) (w : Pl E) (h : ∀ p ∈ l, p.1 ≠ w) : (tf l w : GLv (Fin N) w → ℂ) = one w N := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [tf_cons_apply_eq_ite, if_neg (h p (by simp))]
    exact ih fun q hq => h q (by simp [hq])

abbrev PlaceDegreeIndex (W : UnitaryTraceComparison.Half E) (S : Finset (Pl E)) (N : ℕ) := {p : Pl E × ℕ // p.1 ∈ W.W ∧ p.1 ∉ S ∧ p.2 ≤ N}

def testElement (h0 : LocalOrbitalIntegralBasics) (h1 : HeckePreservesSpherical) (W : UnitaryTraceComparison.Half E) (S : Finset (Pl E)) (τ : ProductTestFunction₅ E N) (l : List (PlaceDegreeIndex W S N)) : ProductTestFunction₅ E N where
  f w := if w ∈ W.W ∧ w ∉ S then tf (l.map Subtype.val) w else τ.f w
  cj w := by
    split_ifs
    · exact conjInvariant_heckeTestFunction h0 h1 _ w
    · exact τ.cj w
  ae := by
    have hl : ∀ᶠ w in cofinite, ∀ p ∈ l.map Subtype.val, p.1 ≠ w := by
      have : (((l.map Subtype.val).map Prod.fst).toFinset : Set (Pl E)).Finite := Finset.finite_toSet _
      filter_upwards [this.eventually_cofinite_notMem] with w hw p hp h
      refine hw ?_
      rw [Finset.mem_coe, List.mem_toFinset, List.mem_map]
      exact ⟨p, hp, h⟩
    filter_upwards [τ.ae, hl] with w h1' h2'
    split_ifs
    · exact heckeTestFunction_eq_one_of_forall_ne _ w h2'
    · exact h1'

end ExpansionSeparation
end UnitaryTraceFormula
end
end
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
namespace ExpansionSeparation

theorem indep {ι G : Type} [Monoid G] (F : Finset ι) (a : ι → ℂ) (ch : ι → G →* ℂ)
    (h : ∀ l, ∑ i ∈ F, ch i l * a i = 0) (i0 : ι) (h0 : i0 ∈ F) :
    ∑ i ∈ F with ch i = ch i0, a i = 0 := by
  refine linearIndependent_iff'.1 (linearIndependent_monoidHom G ℂ) (F.image ch)
    (fun φ => ∑ i ∈ F with ch i = φ, a i) ?_ (ch i0) (Finset.mem_image_of_mem _ h0)
  funext l
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Finset.sum_mul]
  rw [← h l, ← Finset.sum_fiberwise_of_maps_to (t := F.image ch) (g := ch) (fun i hi => Finset.mem_image_of_mem ch hi)]
  exact Finset.sum_congr rfl fun φ _ => Finset.sum_congr rfl fun i hi => by
    rw [(Finset.mem_filter.1 hi).2, mul_comm]

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}

def sg (X : SpectralExpansionFamily E N) (i : X.ι) (w : Pl E) : Multiset ℂ := (X.s i w).getD 0
def xc (X : SpectralExpansionFamily E N) (W : UnitaryTraceComparison.Half E) (S : Finset (Pl E)) (i : X.ι) (p : PlaceDegreeIndex W S N) : ℂ := ev p.1.1 N p.1.2 (sg X i p.1.1)
def ch (X : SpectralExpansionFamily E N) (W : UnitaryTraceComparison.Half E) (S : Finset (Pl E)) (i : X.ι) : FreeMonoid (PlaceDegreeIndex W S N) →* ℂ := FreeMonoid.lift (xc X W S i)
def Gd (X : SpectralExpansionFamily E N) (W : UnitaryTraceComparison.Half E) (S : Finset (Pl E)) (i : X.ι) : Prop := ∀ w ∈ W.W, w ∉ S → (X.s i w).isSome

section main
variable {X : SpectralExpansionFamily E N} {W : UnitaryTraceComparison.Half E} {R S : Finset (Pl E)} (h0 : LocalOrbitalIntegralBasics) (h1 : HeckePreservesSpherical) (ok : X.Ok W R) (hRS : R ⊆ S)
  (τ : ProductTestFunction₅ E N) (hτ : ∀ w ∈ W.W, w ∉ S → τ.f w = one w N)

include h0 h1 in
theorem tst_f_eq_tf_of_mem_of_not_mem {w : Pl E} (hw : w ∈ W.W) (hs : w ∉ S) (l : List (PlaceDegreeIndex W S N)) :
    (testElement h0 h1 W S τ l).f w = tf (l.map Subtype.val) w := if_pos ⟨hw, hs⟩

theorem s_eq_some_sg_of_isSome {i : X.ι} {w : Pl E} (h : (X.s i w).isSome) : X.s i w = some (sg X i w) := by
  obtain ⟨α, hα⟩ := Option.isSome_iff_exists.1 h
  simp [sg, hα]

include ok hRS in
theorem step {i : X.ι} (g : Gd X W S i) (p : PlaceDegreeIndex W S N) (l : List (PlaceDegreeIndex W S N)) :
    X.tm W i (testElement h0 h1 W S τ (p :: l)) = xc X W S i p * X.tm W i (testElement h0 h1 W S τ l) := by
  obtain ⟨⟨w0, k⟩, hw, hs, hk⟩ := p
  refine fp_step W.W _ _ w0 _ hw ?_ ?_ (fs ok i _)
  · intro w hwW hne
    by_cases hS : w ∈ S
    · have e : ∀ l' : List (PlaceDegreeIndex W S N), (testElement h0 h1 W S τ l').f w = τ.f w := fun l' => if_neg fun h => h.2 hS
      rw [e, e]
    · rw [tst_f_eq_tf_of_mem_of_not_mem h0 h1 τ hwW hS, tst_f_eq_tf_of_mem_of_not_mem h0 h1 τ hwW hS, List.map_cons, tf_cons_apply_eq_ite, if_neg (Ne.symm hne)]
  · have e := s_eq_some_sg_of_isSome (g w0 hw hs)
    have hR : w0 ∉ R := fun h => hs (hRS h)
    rw [tst_f_eq_tf_of_mem_of_not_mem h0 h1 τ hw hs, tst_f_eq_tf_of_mem_of_not_mem h0 h1 τ hw hs, List.map_cons, tf_cons_apply_eq_ite, if_pos rfl]
    exact (((ok.sph i w0 hw hR _ e).2.2.2 _ (conjInvariant_heckeTestFunction h0 h1 _ w0) (tf_lcc_and_biInv h0 h1 _ w0).2 k hk)).1

include hτ in
theorem tm_tst_nil (i : X.ι) : X.tm W i (testElement h0 h1 W S τ []) = X.tm W i τ := by
  have : (testElement h0 h1 W S τ []).f = τ.f := by
    funext w
    by_cases h : w ∈ W.W ∧ w ∉ S
    · rw [tst_f_eq_tf_of_mem_of_not_mem h0 h1 τ h.1 h.2, hτ w h.1 h.2]; rfl
    · exact if_neg h
  unfold SpectralExpansionFamily.tm
  rw [this]

include ok hRS hτ in
theorem tm_tst_word_eq_prod_mul {i : X.ι} (g : Gd X W S i) (l : List (PlaceDegreeIndex W S N)) :
    X.tm W i (testElement h0 h1 W S τ l) = (l.map (xc X W S i)).prod * X.tm W i τ := by
  induction l with
  | nil => simpa using tm_tst_nil h0 h1 τ hτ i
  | cons p l ih => rw [step h0 h1 ok hRS τ g, ih, List.map_cons, List.prod_cons, mul_assoc]

include ok hRS in
theorem tm_tst_eq_zero_of_not_Gd {i : X.ι} (g : ¬ Gd X W S i) (l : List (PlaceDegreeIndex W S N)) : X.tm W i (testElement h0 h1 W S τ l) = 0 := by
  simp only [Gd, not_forall] at g
  obtain ⟨w, hw, hs, hn⟩ := g
  refine expansionTerm_eq_zero_of_local_eq_zero ok i _ w hw (ok.nsp i w hw (fun h => hs (hRS h)) (Option.not_isSome_iff_eq_none.1 hn) _ ((testElement h0 h1 W S τ l).cj w) ?_)
  rw [tst_f_eq_tf_of_mem_of_not_mem h0 h1 τ hw hs]
  exact (tf_lcc_and_biInv h0 h1 _ w).2

include ok hRS hτ in
theorem term (i : X.ι) (l : List (PlaceDegreeIndex W S N)) : X.c i * X.tm W i (testElement h0 h1 W S τ l) =
    ch X W S i (FreeMonoid.ofList l) * (X.c i * X.tm W i τ) := by
  by_cases g : Gd X W S i
  · rw [tm_tst_word_eq_prod_mul h0 h1 ok hRS τ hτ g, ch, FreeMonoid.lift_ofList]; ring
  · have e := tm_tst_eq_zero_of_not_Gd h0 h1 ok hRS τ g []
    rw [tm_tst_nil h0 h1 τ hτ] at e
    rw [tm_tst_eq_zero_of_not_Gd h0 h1 ok hRS τ g, e]; simp

include h0 h1 ok hRS hτ in
theorem parametersDefinedOutside_of_ne_zero {i : X.ι} (h : X.c i * X.tm W i τ ≠ 0) : Gd X W S i := by
  by_contra g
  have e := tm_tst_eq_zero_of_not_Gd h0 h1 ok hRS τ g []
  rw [tm_tst_nil h0 h1 τ hτ] at e
  exact h (by rw [e, mul_zero])

include ok hRS in
theorem card_satakeMultiset_eq_rank {i : X.ι} (g : Gd X W S i) {w : Pl E} (hw : w ∈ W.W) (hs : w ∉ S) :
    Multiset.card (sg X i w) = N := (ok.sph i w hw (fun h => hs (hRS h)) _ (s_eq_some_sg_of_isSome (g w hw hs))).1

include ok hRS in
theorem in_iff {i i0 : X.ι} (g : Gd X W S i) (g0 : Gd X W S i0) (lam : Pl E → Multiset ℂ) (h : X.In W S lam i0) :
    X.In W S lam i ↔ ch X W S i = ch X W S i0 := by
  constructor
  · intro hin
    apply FreeMonoid.hom_eq
    rintro ⟨⟨w, k⟩, hw, hs, hk⟩
    simp only [ch, FreeMonoid.lift_eval_of, xc, sg]
    rw [hin w hw hs, h w hw hs]
  · intro he w hw hs
    have e : sg X i w = sg X i0 w := by
      refine multiset_eq_of_esymm_eq₄ (card_satakeMultiset_eq_rank ok hRS g hw hs) (card_satakeMultiset_eq_rank ok hRS g0 hw hs) fun k hk => ?_
      have := DFunLike.congr_fun he (FreeMonoid.of ⟨(w, k), hw, hs, hk⟩)
      simp only [ch, FreeMonoid.lift_eval_of, xc, ev] at this
      refine mul_left_cancel₀ ?_ this
      rw [Ne, Complex.cpow_eq_zero_iff]
      exact fun h' => (Complex.ofReal_ne_zero.2 (SymplecticTransfer.residueCard_pos₃ w).ne') h'.1
    rw [s_eq_some_sg_of_isSome (g w hw hs), e, sg, h w hw hs]; rfl

include h0 h1 ok hRS hτ in
theorem part_eq (F : Finset X.ι) (hF : ∀ i, X.c i * X.tm W i τ ≠ 0 ↔ i ∈ F) {i0 : X.ι} (hi : i0 ∈ F)
    (lam : Pl E → Multiset ℂ) (h : X.In W S lam i0) :
    X.part W S lam τ = ∑ i ∈ F with ch X W S i = ch X W S i0, X.c i * X.tm W i τ := by
  have g0 := parametersDefinedOutside_of_ne_zero h0 h1 ok hRS τ hτ ((hF i0).2 hi)
  unfold SpectralExpansionFamily.part
  rw [finsum_mem_def, finsum_eq_sum_of_support_subset (s := F), Finset.sum_filter]
  · refine Finset.sum_congr rfl fun i hi' => ?_
    have g := parametersDefinedOutside_of_ne_zero h0 h1 ok hRS τ hτ ((hF i).2 hi')
    by_cases e : ch X W S i = ch X W S i0
    · rw [if_pos e, Set.indicator_of_mem]
      exact (in_iff ok hRS g g0 lam h).2 e
    · rw [if_neg e, Set.indicator_of_notMem]
      exact fun h' => e ((in_iff ok hRS g g0 lam h).1 h')
  · intro i hi'
    have : X.c i * X.tm W i τ ≠ 0 := fun e => hi' (by simp [Set.indicator_apply, e])
    exact (hF i).1 this

include h0 h1 ok hRS hτ in
theorem expansion_part_eq_zero_of_val_eq_zero : {i | X.c i * X.tm W i τ ≠ 0}.Finite ∧ (X.val W τ ≠ 0 → ∃ lam, X.part W S lam τ ≠ 0) ∧
    ((∀ τ' : ProductTestFunction₅ E N, (∀ w ∈ S, τ'.f w = τ.f w) → (∀ w ∈ W.W, w ∉ S → BiInv (Kw w N) (τ'.f w)) → X.val W τ' = 0) →
      ∀ lam, X.part W S lam τ = 0) := by
  have hfin := fin_supp h0 ok τ
  set F := hfin.toFinset with hFd
  have hF : ∀ i, X.c i * X.tm W i τ ≠ 0 ↔ i ∈ F := fun i => by simp [hFd]
  refine ⟨hfin, fun hv => ?_, fun hz lam => ?_⟩
  · by_contra hno
    simp only [not_exists, not_not] at hno
    apply hv
    unfold SpectralExpansionFamily.val
    rw [finsum_eq_sum_of_support_subset (s := F) _ fun i hi => (hF i).1 hi,
      ← Finset.sum_fiberwise_of_maps_to (t := F.image (ch X W S)) (g := ch X W S) (fun i hi => Finset.mem_image_of_mem _ hi)]
    refine Finset.sum_eq_zero fun φ hφ => ?_
    obtain ⟨i0, hi0, rfl⟩ := Finset.mem_image.1 hφ
    have g0 := parametersDefinedOutside_of_ne_zero h0 h1 ok hRS τ hτ ((hF i0).2 hi0)
    rw [← part_eq h0 h1 ok hRS τ hτ F hF hi0 (sg X i0) fun w hw hs => s_eq_some_sg_of_isSome (g0 w hw hs)]
    exact hno _
  · by_cases hex : ∃ i0 ∈ F, X.In W S lam i0
    · obtain ⟨i0, hi0, hin⟩ := hex
      rw [part_eq h0 h1 ok hRS τ hτ F hF hi0 lam hin]
      refine indep F _ (ch X W S) (fun l => ?_) i0 hi0
      have e := hz (testElement h0 h1 W S τ (FreeMonoid.toList l)) (fun w hw => if_neg fun h => h.2 hw) (fun w hw hs => ?_)
      · unfold SpectralExpansionFamily.val at e
        simp_rw [term h0 h1 ok hRS τ hτ] at e
        rw [finsum_eq_sum_of_support_subset (s := F) _ fun i hi =>
          (hF i).1 (right_ne_zero_of_mul hi)] at e
        exact e
      · rw [tst_f_eq_tf_of_mem_of_not_mem h0 h1 τ hw hs]; exact (tf_lcc_and_biInv h0 h1 _ w).2
    · unfold SpectralExpansionFamily.part
      refine finsum_mem_of_eqOn_zero fun i hi => ?_
      by_contra h
      exact hex ⟨i, (hF i).1 h, hi⟩
end main

end ExpansionSeparation
end UnitaryTraceFormula
end
end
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
namespace ExpansionSeparation

theorem fsum {J : Type} [Fintype J] {ι : J → Type} (z : J → ℂ) (g : ∀ j, ι j → ℂ)
    (hg : ∀ j, (Function.support (g j)).Finite) :
    ∑ᶠ p : Σ j, ι j, z p.1 * g p.1 p.2 = ∑ j, z j * ∑ᶠ i, g j i := by
  rw [finsum_eq_sum_of_support_subset (s := Finset.univ.sigma fun j => (hg j).toFinset), Finset.sum_sigma]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [finsum_eq_sum_of_support_subset (s := (hg j).toFinset) _ (by simp), Finset.mul_sum]
  · rintro ⟨j, i⟩ hp
    have : g j i ≠ 0 := right_ne_zero_of_mul hp
    simpa using this

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ} {W : UnitaryTraceComparison.Half E} {R : Finset (Pl E)}
  {J : Type} [Fintype J] (z : J → ℂ) (Y : J → SpectralExpansionFamily E N)

theorem spectralExpansionFamily_sum_ok (hY : ∀ j, (Y j).Ok W R) : (SpectralExpansionFamily.sum z Y).Ok W R where
  lin p := (hY p.1).lin p.2
  nsp p := (hY p.1).nsp p.2
  sph p := (hY p.1).sph p.2
  ae p := (hY p.1).ae p.2
  fin m hm := by
    refine (Set.finite_iUnion fun j => ((hY j).fin m hm).image (Sigma.mk j)).subset ?_
    rintro ⟨j, i⟩ ⟨hc, h⟩
    exact Set.mem_iUnion.2 ⟨j, i, ⟨right_ne_zero_of_mul hc, h⟩, rfl⟩

theorem sum_val (h0 : LocalOrbitalIntegralBasics) (hY : ∀ j, (Y j).Ok W R) (τ : ProductTestFunction₅ E N) :
    (SpectralExpansionFamily.sum z Y).val W τ = ∑ j, z j * (Y j).val W τ := by
  have := fsum z (fun j i => (Y j).c i * (Y j).tm W i τ) fun j => fin_supp h0 (hY j) τ
  simp only [SpectralExpansionFamily.val]
  rw [← this]
  exact finsum_congr fun p => mul_assoc _ _ _

theorem sum_part (h0 : LocalOrbitalIntegralBasics) (hY : ∀ j, (Y j).Ok W R) (τ : ProductTestFunction₅ E N) (S : Finset (Pl E)) (lam : Pl E → Multiset ℂ) :
    (SpectralExpansionFamily.sum z Y).part W S lam τ = ∑ j, z j * (Y j).part W S lam τ := by
  have := fsum z (fun j => Set.indicator {i | (Y j).In W S lam i} fun i => (Y j).c i * (Y j).tm W i τ) fun j =>
    (fin_supp h0 (hY j) τ).subset fun i hi => by
      by_contra h
      exact hi (Set.indicator_apply_eq_zero.2 fun _ => not_not.1 h)
  simp only [SpectralExpansionFamily.part, finsum_mem_def] at this ⊢
  rw [← this]
  refine finsum_congr fun p => ?_
  by_cases h : (Y p.1).In W S lam p.2
  · rw [Set.indicator_of_mem (show p ∈ {i | (SpectralExpansionFamily.sum z Y).In W S lam i} from h),
      Set.indicator_of_mem (show p.2 ∈ {i | (Y p.1).In W S lam i} from h)]
    exact mul_assoc _ _ _
  · rw [Set.indicator_of_notMem (show p ∉ {i | (SpectralExpansionFamily.sum z Y).In W S lam i} from h),
      Set.indicator_of_notMem (show p.2 ∉ {i | (Y p.1).In W S lam i} from h), mul_zero]

end ExpansionSeparation

theorem sEP : SatakeSystemSeparation := fun h0 h1 E _ _ _ N W R =>
  ⟨fun X S τ ok hRS hτ => ExpansionSeparation.expansion_part_eq_zero_of_val_eq_zero h0 h1 ok hRS τ hτ, fun J _ z Y hY =>
    ⟨ExpansionSeparation.spectralExpansionFamily_sum_ok z Y hY, fun τ => ⟨ExpansionSeparation.sum_val z Y h0 hY τ, fun S lam => ExpansionSeparation.sum_part z Y h0 hY τ S lam⟩⟩⟩

end UnitaryTraceFormula
end
end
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
namespace BoxProductExpansion

variable {E : Type} [Field E] [NumberField E] {N a b : ℕ} {w : Pl E}

def IsLinearOnTestFunctions (L : (GLv (Fin N) w → ℂ) → ℂ) : Prop :=
  ∀ f f' (c : ℂ), IsCompactConjugationInvariant f → IsCompactConjugationInvariant f' → L (c • f + f') = c * L f + L f'

theorem conjInvariant_zero : IsCompactConjugationInvariant (0 : GLv (Fin N) w → ℂ) :=
  ⟨⟨IsLocallyConstant.const 0, HasCompactSupport.zero⟩, fun _ _ _ => rfl⟩

theorem conjInvariant_smul_add {f f' : GLv (Fin N) w → ℂ} (c : ℂ) (h : IsCompactConjugationInvariant f) (h' : IsCompactConjugationInvariant f') : IsCompactConjugationInvariant (c • f + f') := by
  refine ⟨⟨((IsLocallyConstant.const c).mul h.1.1).add h'.1.1, ?_⟩, fun k hk x => ?_⟩
  · exact (h.1.2.mul_left (f := fun _ => c)).add h'.1.2
  · simp [h.2 k hk x, h'.2 k hk x]

theorem conjInvariant_finset_sum {ι : Type} (s : Finset ι) (c : ι → ℂ) (F : ι → GLv (Fin N) w → ℂ) (h : ∀ i ∈ s, IsCompactConjugationInvariant (F i)) :
    IsCompactConjugationInvariant (fun x => ∑ i ∈ s, c i * F i x) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact conjInvariant_zero
  | insert i t hi ih =>
    have := conjInvariant_smul_add (c i) (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
    convert this using 1
    ext x; simp [Finset.sum_insert hi]

theorem IsLinearOnTestFunctions.zero {L : (GLv (Fin N) w → ℂ) → ℂ} (h : IsLinearOnTestFunctions L) : L 0 = 0 := by
  have := h 0 0 1 conjInvariant_zero conjInvariant_zero
  simpa using this

theorem IsLinearOnTestFunctions.sum {L : (GLv (Fin N) w → ℂ) → ℂ} (hL : IsLinearOnTestFunctions L) {ι : Type} (s : Finset ι) (c : ι → ℂ)
    (F : ι → GLv (Fin N) w → ℂ) (h : ∀ i ∈ s, IsCompactConjugationInvariant (F i)) :
    L (fun x => ∑ i ∈ s, c i * F i x) = ∑ i ∈ s, c i * L (F i) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, Finset.sum_empty]; exact hL.zero
  | insert i t hi ih =>
    have h1 := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    have h2 := hL (F i) (fun x => ∑ j ∈ t, c j * F j x) (c i) (h i (Finset.mem_insert_self _ _))
      (conjInvariant_finset_sum t c F fun j hj => h j (Finset.mem_insert_of_mem hj))
    rw [Finset.sum_insert hi, ← h1, ← h2]
    congr 1; ext x; simp [Finset.sum_insert hi]

theorem conjInvariant_right_of_sum_mul {n : ℕ} {g : Fin n → GLv (Fin a) w → ℂ} {h : Fin n → GLv (Fin b) w → ℂ}
    (hh : ∀ j, IsCompactConjugationInvariant (h j)) {F : GLv (Fin a) w → GLv (Fin b) w → ℂ}
    (hF : ∀ x y, F x y = ∑ j, g j x * h j y) (x) : IsCompactConjugationInvariant (F x) := by
  have : F x = fun y => ∑ j ∈ Finset.univ, g j x * h j y := funext (hF x)
  rw [this]; exact conjInvariant_finset_sum _ _ _ fun j _ => hh j

theorem dec_M {M : (GLv (Fin b) w → ℂ) → ℂ} (hM : IsLinearOnTestFunctions M) {n : ℕ} {g : Fin n → GLv (Fin a) w → ℂ}
    {h : Fin n → GLv (Fin b) w → ℂ}
    (hh : ∀ j, IsCompactConjugationInvariant (h j)) {F : GLv (Fin a) w → GLv (Fin b) w → ℂ}
    (hF : ∀ x y, F x y = ∑ j, g j x * h j y) (x) : M (F x) = ∑ j, M (h j) * g j x := by
  have : F x = fun y => ∑ j ∈ Finset.univ, g j x * h j y := funext (hF x)
  rw [this, hM.sum _ _ _ fun j _ => hh j]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem conjInvariant_functional_of_sum_mul {M : (GLv (Fin b) w → ℂ) → ℂ} (hM : IsLinearOnTestFunctions M) {n : ℕ} {g : Fin n → GLv (Fin a) w → ℂ}
    {h : Fin n → GLv (Fin b) w → ℂ} (hg : ∀ j, IsCompactConjugationInvariant (g j))
    (hh : ∀ j, IsCompactConjugationInvariant (h j)) {F : GLv (Fin a) w → GLv (Fin b) w → ℂ}
    (hF : ∀ x y, F x y = ∑ j, g j x * h j y) : IsCompactConjugationInvariant (fun x => M (F x)) := by
  have : (fun x => M (F x)) = fun x => ∑ j ∈ Finset.univ, M (h j) * g j x := funext (dec_M hM hh hF)
  rw [this]; exact conjInvariant_finset_sum _ _ _ fun j _ => hg j

theorem dec_LM {L : (GLv (Fin a) w → ℂ) → ℂ} {M : (GLv (Fin b) w → ℂ) → ℂ} (hL : IsLinearOnTestFunctions L) (hM : IsLinearOnTestFunctions M) {n : ℕ}
    {g : Fin n → GLv (Fin a) w → ℂ} {h : Fin n → GLv (Fin b) w → ℂ} (hg : ∀ j, IsCompactConjugationInvariant (g j))
    (hh : ∀ j, IsCompactConjugationInvariant (h j)) {F : GLv (Fin a) w → GLv (Fin b) w → ℂ}
    (hF : ∀ x y, F x y = ∑ j, g j x * h j y) : L (fun x => M (F x)) = ∑ j, L (g j) * M (h j) := by
  have : (fun x => M (F x)) = fun x => ∑ j ∈ Finset.univ, M (h j) * g j x := funext (dec_M hM hh hF)
  rw [this, hL.sum _ _ _ fun j _ => hg j]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

section trf
variable (ho : LocalOrbitalIntegralBasics) (ht : TestFunctionTransfer) (μ : AutomorphicRepresentationsGL.Hecke E) (a b w)
include ho ht
theorem conjInvariant_leviTransfer {f : GLv (Fin (a + b)) w → ℂ} (hf : IsCompactConjugationInvariant f) (x) : IsCompactConjugationInvariant (leviTransfer μ f x) := by
  obtain ⟨n, g, h, hj, hd, -⟩ := (ht ho E w a b μ).1 f hf
  exact conjInvariant_right_of_sum_mul (fun j => (hj j).2.1) hd x
theorem cj_apply_trf_of_cj_of_CL {f : GLv (Fin (a + b)) w → ℂ} (hf : IsCompactConjugationInvariant f) {M : (GLv (Fin b) w → ℂ) → ℂ} (hM : IsLinearOnTestFunctions M) :
    IsCompactConjugationInvariant (fun x => M (leviTransfer μ f x)) := by
  obtain ⟨n, g, h, hj, hd, -⟩ := (ht ho E w a b μ).1 f hf
  exact conjInvariant_functional_of_sum_mul hM (fun j => (hj j).1) (fun j => (hj j).2.1) hd
theorem box_cl {L : (GLv (Fin a) w → ℂ) → ℂ} {M : (GLv (Fin b) w → ℂ) → ℂ} (hL : IsLinearOnTestFunctions L) (hM : IsLinearOnTestFunctions M) :
    IsLinearOnTestFunctions (N := a + b) (w := w) fun f => L fun x => M fun y => leviTransfer μ f x y := by
  intro f f' c hf hf'
  have h3 := (ht ho E w a b μ).2.2.1 f f' hf.1 hf'.1 c
  have e : (fun x => M fun y => leviTransfer μ (c • f + f') x y) =
      c • (fun x => M (leviTransfer μ f x)) + fun x => M (leviTransfer μ f' x) := by
    ext x
    have : (fun y => leviTransfer μ (c • f + f') x y) = c • leviTransfer μ f x + leviTransfer μ f' x := by
      ext y; rw [h3]; simp
    rw [this, hM _ _ c (conjInvariant_leviTransfer a b w ho ht μ hf x) (conjInvariant_leviTransfer a b w ho ht μ hf' x)]; simp
  show L (fun x => M fun y => leviTransfer μ (c • f + f') x y) = _
  rw [e, hL _ _ c (cj_apply_trf_of_cj_of_CL a b w ho ht μ hf hM) (cj_apply_trf_of_cj_of_CL a b w ho ht μ hf' hM)]
theorem box_one {L : (GLv (Fin a) w → ℂ) → ℂ} {M : (GLv (Fin b) w → ℂ) → ℂ} (hL : IsLinearOnTestFunctions L) (hM : IsLinearOnTestFunctions M)
    (hu : ∀ x : (Fv E w)ˣ, ‖x.val‖ = 1 → μ.loc w x = 1) :
    (L fun x => M fun y => leviTransfer μ (one w (a + b)) x y) = L (one w a) * M (one w b) := by
  have h := ((ht ho E w a b μ).2.2.2.2.1 hu).1
  have c1 := fun N => (ho E w N).2.2.2.1
  have := dec_LM (n := 1) (g := fun _ => one w a) (h := fun _ => one w b) hL hM (fun _ => c1 a) (fun _ => c1 b)
    (F := leviTransfer μ (one w (a + b))) (by simpa using h)
  simpa using this
end trf
end BoxProductExpansion
end UnitaryTraceFormula
end
end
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
namespace BoxProductExpansion

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}

theorem bi_mono {G : Type} [Group G] {K K' : Subgroup G} (h : K' ≤ K) {f : G → ℂ} (hf : BiInv K f) : BiInv K' f :=
  fun k hk x => hf k (h hk) x

theorem bi_M {G H : Type} [Group G] {K : Subgroup G} {F : G → H → ℂ} (hF : ∀ y, BiInv K fun x => F x y)
    (M : (H → ℂ) → ℂ) : BiInv K fun x => M (F x) := fun k hk x =>
  ⟨congrArg M (funext fun y => (hF y k hk x).1), congrArg M (funext fun y => (hF y k hk x).2)⟩

variable (ho : LocalOrbitalIntegralBasics) (ht : TestFunctionTransfer) {W : UnitaryTraceComparison.Half E} {R : Finset (Pl E)} {μ : AutomorphicRepresentationsGL.Hecke E} {X : SpectralExpansionFamily E a} {Y : SpectralExpansionFamily E b}
include ho ht

theorem box_local_eq_zero_of_parameter_none (hμ : UnrOff μ R) (hx : X.Ok W R) (hy : Y.Ok W R) (p : (SpectralExpansionFamily.box μ X Y).ι) (w) (hw : w ∈ W.W) (hR : w ∉ R)
    (hs : (SpectralExpansionFamily.box μ X Y).s p w = none) (f) (hf : IsCompactConjugationInvariant f) (hb : BiInv (Kw w (a + b)) f) : (SpectralExpansionFamily.box μ X Y).θ p w f = 0 := by
  have BI := ((ht ho E w a b μ).2.2.2.2.1 (hμ w hR)).2 f hf.1 hb
  show X.θ p.1 w (fun x => Y.θ p.2 w fun y => leviTransfer μ f x y) = 0
  cases h : X.s p.1 w with
  | none => exact hx.nsp p.1 w hw hR h _ (cj_apply_trf_of_cj_of_CL a b w ho ht μ hf (hy.lin p.2 w hw)) (bi_M BI.1 _)
  | some α =>
    have h2 : Y.s p.2 w = none := by
      have : ((X.s p.1 w).bind fun α => (Y.s p.2 w).map fun β => twistedParameterSum μ a b w α β) = none := hs
      rw [h] at this
      simpa using this
    have : (fun x => Y.θ p.2 w fun y => leviTransfer μ f x y) = 0 := by
      ext x
      exact hy.nsp p.2 w hw hR h2 _ (conjInvariant_leviTransfer a b w ho ht μ hf x) (BI.2 x)
    rw [this]; exact IsLinearOnTestFunctions.zero (hx.lin p.1 w hw)

omit ho ht in
theorem box_ae (hx : X.Ok W R) (hy : Y.Ok W R) (p : (SpectralExpansionFamily.box μ X Y).ι) :
    ∀ᶠ w in cofinite, w ∈ W.W → ((SpectralExpansionFamily.box μ X Y).s p w).isSome := by
  filter_upwards [hx.ae p.1, hy.ae p.2] with w h1 h2 hw
  show ((X.s p.1 w).bind fun α => (Y.s p.2 w).map fun β => twistedParameterSum μ a b w α β).isSome
  obtain ⟨α, hα⟩ := Option.isSome_iff_exists.1 (h1 hw)
  obtain ⟨β, hβ⟩ := Option.isSome_iff_exists.1 (h2 hw)
  simp [hα, hβ]

theorem principalCongruenceSubgroup_antitone (w : Pl E) (N : ℕ) {m m' : ℕ} (h : m ≤ m') : PrincipalCongruenceSubgroup₆ w N m' ≤ PrincipalCongruenceSubgroup₆ w N m :=
  antitone_nat_of_succ_le (f := fun m => PrincipalCongruenceSubgroup₆ w N m) (fun n => ((ho E w N).2.2.2.2.2.1 n).2.1) h

theorem box_lev (hμ : UnrOff μ R) (m : Pl E → ℕ) (hm : ∀ᶠ w in cofinite, m w = 0) :
    ∃ m' : Pl E → ℕ, (∀ᶠ w in cofinite, m' w = 0) ∧ ∀ w (f : GLv (Fin (a + b)) w → ℂ), IsCompactConjugationInvariant f →
      BiInv (PrincipalCongruenceSubgroup₆ w (a + b) (m w)) f → (∀ y, BiInv (PrincipalCongruenceSubgroup₆ w a (m' w)) fun x => leviTransfer μ f x y) ∧
        ∀ x, BiInv (PrincipalCongruenceSubgroup₆ w b (m' w)) fun y => leviTransfer μ f x y := by
  choose m₀ h₀ using fun w => (ht ho E w a b μ).2.1
  refine ⟨fun w => if w ∈ R ∨ m w ≠ 0 then max (m w) (m₀ w) else 0, ?_, fun w f hf hb => ?_⟩
  · filter_upwards [hm, R.finite_toSet.eventually_cofinite_notMem] with w h1 h2
    rw [if_neg]; simp only [not_or, not_not]; exact ⟨h2, h1⟩
  · by_cases c : w ∈ R ∨ m w ≠ 0
    · simp only [if_pos c]
      exact h₀ w _ (le_max_right _ _) f hf (bi_mono (principalCongruenceSubgroup_antitone ho ht w _ (le_max_left _ _)) hb)
    · simp only [if_neg c]
      simp only [not_or, not_not] at c
      rw [c.2, (ho E w _).2.2.2.2.1] at hb
      have := ((ht ho E w a b μ).2.2.2.2.1 (hμ w c.1)).2 f hf.1 hb
      rwa [(ho E w a).2.2.2.2.1, (ho E w b).2.2.2.2.1]

theorem box_fin (hμ : UnrOff μ R) (hx : X.Ok W R) (hy : Y.Ok W R) (m : Pl E → ℕ) (hm : ∀ᶠ w in cofinite, m w = 0) :
    {p | (SpectralExpansionFamily.box μ X Y).c p ≠ 0 ∧ ∀ w ∈ W.W, ∃ f, IsCompactConjugationInvariant f ∧ BiInv (PrincipalCongruenceSubgroup₆ w (a + b) (m w)) f ∧ (SpectralExpansionFamily.box μ X Y).θ p w f ≠ 0}.Finite := by
  obtain ⟨m', h0, hl⟩ := box_lev ho ht (a := a) (b := b) hμ m hm
  refine ((hx.fin m' h0).prod (hy.fin m' h0)).subset ?_
  rintro ⟨i, j⟩ ⟨hc, hp⟩
  have hc' : X.c i * Y.c j ≠ 0 := hc
  refine ⟨⟨left_ne_zero_of_mul hc', fun w hw => ?_⟩, ⟨right_ne_zero_of_mul hc', fun w hw => ?_⟩⟩ <;>
  · obtain ⟨f, hf, hb, hn⟩ := hp w hw
    have hn' : X.θ i w (fun x => Y.θ j w fun y => leviTransfer μ f x y) ≠ 0 := hn
    first
    | exact ⟨_, cj_apply_trf_of_cj_of_CL a b w ho ht μ hf (hy.lin j w hw), bi_M (hl w f hf hb).1 _, hn'⟩
    | (by_contra hh
       push_neg at hh
       apply hn'
       have : (fun x => Y.θ j w fun y => leviTransfer μ f x y) = 0 := by
         ext x
         exact hh _ (conjInvariant_leviTransfer a b w ho ht μ hf x) ((hl w f hf hb).2 x)
       rw [this]; exact IsLinearOnTestFunctions.zero (hx.lin i w hw))
end BoxProductExpansion
end UnitaryTraceFormula
end
end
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
namespace BoxProductExpansion

section es
theorem esymm_cons_succ₂ (x : ℂ) (s : Multiset ℂ) (k : ℕ) :
    (x ::ₘ s).esymm (k + 1) = s.esymm (k + 1) + x * s.esymm k := by
  simp only [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_add, Multiset.sum_add, Multiset.map_map,
    Function.comp_def, Multiset.prod_cons, Multiset.sum_map_mul_left]

theorem multiset_esymm_zero₂ (s : Multiset ℂ) : s.esymm 0 = 1 := by simp [Multiset.esymm]

theorem esymm_eq_zero_of_card_lt₄ (s : Multiset ℂ) {j : ℕ} (h : Multiset.card s < j) : s.esymm j = 0 := by
  simp [Multiset.esymm, Multiset.powersetCard_eq_empty _ h]

theorem esymm_add_eq_sum_range (A B : Multiset ℂ) (k : ℕ) :
    (A + B).esymm k = ∑ i ∈ Finset.range (k + 1), A.esymm i * B.esymm (k - i) := by
  induction B using Multiset.induction_on generalizing k with
  | empty =>
    rw [Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
    · simp [multiset_esymm_zero₂]
    · intro i hi
      rw [esymm_eq_zero_of_card_lt₄ 0 (j := k - i) (by have := Finset.mem_range.1 hi; simp; omega), mul_zero]
  | cons x B ih =>
    cases k with
    | zero => simp [multiset_esymm_zero₂]
    | succ k =>
      rw [Multiset.add_cons, esymm_cons_succ₂, ih, ih, Finset.sum_range_succ, Finset.sum_range_succ _ (k + 1)]
      have : ∀ i ∈ Finset.range (k + 1), A.esymm i * (x ::ₘ B).esymm (k + 1 - i) =
          A.esymm i * B.esymm (k + 1 - i) + x * (A.esymm i * B.esymm (k - i)) := by
        intro i hi
        have : k + 1 - i = (k - i) + 1 := by have := Finset.mem_range.1 hi; omega
        rw [this, esymm_cons_succ₂]; ring
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.mul_sum]
      simp [multiset_esymm_zero₂]
      ring

theorem esymm_map_mul_right (s : Multiset ℂ) (c : ℂ) (j : ℕ) : (s.map fun z => z * c).esymm j = c ^ j * s.esymm j := by
  have : (fun z : ℂ => z * c) = (c * ·) := funext fun z => mul_comm _ _
  rw [this]
  simp only [Multiset.esymm, Multiset.powersetCard_map, Multiset.map_map, Function.comp_def]
  rw [← Multiset.sum_map_mul_left]
  refine congrArg _ (Multiset.map_congr rfl fun t ht => ?_)
  rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, Multiset.map_id',
    (Multiset.mem_powersetCard.1 ht).2]

theorem esymm_add_eq_sum_filter_product (A B : Multiset ℂ) {a b k : ℕ} (ha : Multiset.card A = a) (hb : Multiset.card B = b) :
    (A + B).esymm k = ∑ p ∈ Finset.range (a + 1) ×ˢ Finset.range (b + 1) with p.1 + p.2 = k,
      A.esymm p.1 * B.esymm p.2 := by
  rw [esymm_add_eq_sum_range, ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk (f := fun p => A.esymm p.1 * B.esymm p.2)]
  symm
  apply Finset.sum_subset
  · intro p hp
    simp only [Finset.mem_filter] at hp
    simpa using hp.2
  · intro p hp hn
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, not_and] at hn
    have hp' := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    by_cases c : p.1 ≤ a
    · rw [esymm_eq_zero_of_card_lt₄ B (j := p.2), mul_zero]
      by_contra h
      exact hn ⟨by omega, by omega⟩ hp'
    · rw [esymm_eq_zero_of_card_lt₄ A (j := p.1), zero_mul]; omega
end es

section twist
variable {E : Type} [Field E] [NumberField E] {N a b : ℕ} {w : Pl E} (μ : AutomorphicRepresentationsGL.Hecke E)

def tw (w : Pl E) (b : ℕ) {N : ℕ} (x : GLv (Fin N) w) : ℂ :=
  (((μ.loc w (Matrix.GeneralLinearGroup.det x ^ b))⁻¹ : ℂˣ) : ℂ) * ((‖x.val.det‖ ^ (-(b : ℝ) / 2) : ℝ) : ℂ)

theorem leviTransfer_eq_twist_mul (f : GLv (Fin (a + b)) w → ℂ) (x y) : leviTransfer μ f x y = tw μ w b x * tw μ w a y * flat f x y := by
  unfold leviTransfer tw
  rw [map_mul, mul_inv, Units.val_mul]
  push_cast
  ring

theorem tw_mul (x y : GLv (Fin N) w) : tw μ w b (x * y) = tw μ w b x * tw μ w b y := by
  unfold tw
  rw [map_mul, mul_pow, map_mul, mul_inv, Units.val_mul, Units.val_mul, Matrix.det_mul, norm_mul,
    Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  push_cast
  ring

theorem tw_one : tw μ w b (1 : GLv (Fin N) w) = 1 := by
  simp [tw]

theorem tw_inv (x : GLv (Fin N) w) : tw μ w b x⁻¹ = (tw μ w b x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← tw_mul, inv_mul_cancel, tw_one])

theorem tw_ne (x : GLv (Fin N) w) : tw μ w b x ≠ 0 := fun h => by
  have := tw_mul μ (b := b) x x⁻¹
  rw [mul_inv_cancel, tw_one, h, zero_mul] at this
  exact one_ne_zero this

theorem tw_K (hu : ∀ x : (Fv E w)ˣ, ‖x.val‖ = 1 → μ.loc w x = 1) {k : GLv (Fin N) w} (hk : ‖k.val.det‖ = 1) :
    tw μ w b k = 1 := by
  have h1 : ‖(Matrix.GeneralLinearGroup.det k).val‖ = 1 := by
    rw [Matrix.GeneralLinearGroup.val_det_apply]; exact hk
  unfold tw
  rw [map_pow, hu _ h1, hk]
  simp

theorem sum_ite_lt_eq_cast {p : ℕ} (hp : p ≤ N) : ∑ i : Fin N, (if (i : ℕ) < p then (1 : ℤ) else 0) = p := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < p then (1 : ℤ) else 0) N, Finset.sum_boole]
  have : (Finset.range N).filter (· < p) = Finset.range p := by
    ext i; simp; omega
  rw [this]; simp

theorem q_pos (w : Pl E) : 0 < SymplecticTransfer.qv w := by
  have h : ‖(SymplecticTransfer.unif w).val‖ = (SymplecticTransfer.qv w)⁻¹ := SymplecticTransfer.norm_unif w
  have h2 : 0 < ‖(SymplecticTransfer.unif w).val‖ := norm_pos_iff.2 (SymplecticTransfer.unif w).ne_zero
  rw [h] at h2
  exact inv_pos.1 h2

def rt (w : Pl E) : ℝ := SymplecticTransfer.qv w ^ (1 / 2 : ℝ)
theorem sqrtResidueCard_pos (w : Pl E) : 0 < rt w := Real.rpow_pos_of_pos (q_pos w) _
theorem sqrtResidueCard_sq (w : Pl E) : rt w ^ 2 = SymplecticTransfer.qv w := by
  unfold rt
  rw [← Real.rpow_natCast, ← Real.rpow_mul (q_pos w).le]
  norm_num
theorem q_cpow (w : Pl E) (n : ℕ) : (SymplecticTransfer.qv w : ℂ) ^ ((n : ℂ) / 2) = (rt w : ℂ) ^ n := by
  have h : (((SymplecticTransfer.qv w ^ ((n : ℝ) / 2) : ℝ)) : ℂ) = (SymplecticTransfer.qv w : ℂ) ^ (((n : ℝ) / 2 : ℝ) : ℂ) :=
    Complex.ofReal_cpow (q_pos w).le _
  have e : ((((n : ℝ) / 2 : ℝ)) : ℂ) = (n : ℂ) / 2 := by push_cast; ring
  rw [e] at h
  rw [← h, ← Complex.ofReal_pow]
  congr 1
  unfold rt
  rw [← Real.rpow_natCast, ← Real.rpow_mul (q_pos w).le]
  congr 1; ring

theorem det_uniformiserDiagonal {p : ℕ} (hp : p ≤ N) : Matrix.GeneralLinearGroup.det (tk w N p) = SymplecticTransfer.unif w ^ p := by
  apply Units.ext
  show (tk w N p).val.det = _
  rw [tk, SymplecticTransfer.tμ_det, sum_ite_lt_eq_cast hp]; simp

theorem norm_det_uniformiserDiagonal {p : ℕ} (hp : p ≤ N) : ‖(tk w N p).val.det‖ = SymplecticTransfer.qv w ^ (-(p : ℤ)) := by
  rw [tk, SymplecticTransfer.norm_det_tμ, sum_ite_lt_eq_cast hp]

theorem twist_uniformiserDiagonal {p : ℕ} (hp : p ≤ N) :
    tw μ w b (tk w N p) = ((μ.loc w (SymplecticTransfer.unif w) : ℂ) ^ (p * b))⁻¹ * (rt w : ℂ) ^ (p * b) := by
  unfold tw
  rw [det_uniformiserDiagonal hp, norm_det_uniformiserDiagonal hp, ← pow_mul, map_pow]
  congr 1
  · simp
  · rw [← Complex.ofReal_pow]
    congr 1
    unfold rt
    rw [← Real.rpow_intCast, ← Real.rpow_mul (q_pos w).le, ← Real.rpow_natCast, ← Real.rpow_mul (q_pos w).le]
    congr 1
    push_cast; ring
end twist
end BoxProductExpansion
end UnitaryTraceFormula
end
end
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
namespace BoxProductExpansion

variable {E : Type} [Field E] [NumberField E] {N a b : ℕ} {w : Pl E}

section hl
variable (ho : LocalOrbitalIntegralBasics) (h0 : HeckePreservesSpherical)
include ho h0
theorem doubleCoset_maximalCompact_finite (t : GLv (Fin N) w) : (UnitaryTraceComparison.dc (Kw w N) t).Finite := (h0 ho E w N t).1
theorem heckeOperator_eq_sum_doubleCoset₂ (t : GLv (Fin N) w) (f) (x) :
    hL t f x = ∑ c ∈ (doubleCoset_maximalCompact_finite ho h0 t⁻¹).toFinset, f (x * c.out) :=
  finsum_mem_eq_finite_toFinset_sum _ _
theorem cj_hL_and_biInv (t : GLv (Fin N) w) {f} (hf : IsCompactConjugationInvariant f) (hb : BiInv (Kw w N) f) : IsCompactConjugationInvariant (hL t f) ∧ BiInv (Kw w N) (hL t f) := by
  obtain ⟨-, hl, hb', -⟩ := (h0 ho E w N t).2 f hf.1 hb
  exact ⟨((h0 ho E w N t).2 _ hl hb').1, hb'⟩
theorem heckeOperator_const_mul (t : GLv (Fin N) w) (C : ℂ) (F) (x) : hL t (fun x' => C * F x') x = C * hL t F x := by
  rw [heckeOperator_eq_sum_doubleCoset₂ ho h0, heckeOperator_eq_sum_doubleCoset₂ ho h0, Finset.mul_sum]
omit ho h0 in
theorem exists_out_eq_of_mem_doubleCoset₂ {G : Type} [Group G] {K : Subgroup G} {t : G} {c : G ⧸ K} (hc : c ∈ UnitaryTraceComparison.dc K t) :
    ∃ u ∈ K, ∃ k ∈ K, c.out = u * t * k := by
  obtain ⟨u, hu, rfl⟩ := hc
  refine ⟨u, hu, (u * t)⁻¹ * (Quotient.out ((u * t : G) : G ⧸ K)), ?_, by group⟩
  exact QuotientGroup.eq.1 (QuotientGroup.out_eq' _).symm
theorem heckeOperator_twist_mul (μ : AutomorphicRepresentationsGL.Hecke E) (hu : ∀ x : (Fv E w)ˣ, ‖x.val‖ = 1 → μ.loc w x = 1) (t : GLv (Fin N) w) (F) (x) :
    hL t (fun x' => tw μ w b x' * F x') x = tw μ w b t⁻¹ * tw μ w b x * hL t F x := by
  rw [heckeOperator_eq_sum_doubleCoset₂ ho h0, heckeOperator_eq_sum_doubleCoset₂ ho h0, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c hc => ?_
  obtain ⟨u, hu1, k, hk, e⟩ := exists_out_eq_of_mem_doubleCoset₂ ((doubleCoset_maximalCompact_finite ho h0 t⁻¹).mem_toFinset.1 hc)
  have hK : ∀ k ∈ Kw w N, tw μ w b k = 1 := fun k hk =>
    tw_K μ hu (((ho E w N).1 k).1 hk).2
  rw [tw_mul, e, tw_mul, tw_mul, hK u hu1, hK k hk]
  ring
theorem trf_eq_sum_hL_hL_trf (μ : AutomorphicRepresentationsGL.Hecke E) (hu : ∀ x : (Fv E w)ˣ, ‖x.val‖ = 1 → μ.loc w x = 1) {ι : Type} {H f : GLv (Fin (a + b)) w → ℂ}
    {s : Finset ι} {c : ι → ℂ} {t1 : ι → GLv (Fin a) w} {t2 : ι → GLv (Fin b) w}
    (hfl : ∀ x y, flat H x y = ∑ p ∈ s, c p * hL (t1 p) (fun x' => hL (t2 p) (flat f x') y) x) (x y) :
    leviTransfer μ H x y = ∑ p ∈ s, (c p * tw μ w b (t1 p) * tw μ w a (t2 p)) *
      hL (t1 p) (fun x' => hL (t2 p) (leviTransfer μ f x') y) x := by
  rw [leviTransfer_eq_twist_mul, hfl, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have A : ∀ x', hL (t2 p) (leviTransfer μ f x') y =
      tw μ w b x' * (tw μ w a (t2 p)⁻¹ * tw μ w a y * hL (t2 p) (flat f x') y) := by
    intro x'
    have : leviTransfer μ f x' = fun y' => tw μ w a y' * (tw μ w b x' * flat f x' y') := by
      ext y'; rw [leviTransfer_eq_twist_mul]; ring
    rw [this, heckeOperator_twist_mul ho h0 μ hu, heckeOperator_const_mul ho h0]; ring
  have B : (fun x' => hL (t2 p) (leviTransfer μ f x') y) =
      fun x' => tw μ w b x' * (tw μ w a (t2 p)⁻¹ * tw μ w a y * hL (t2 p) (flat f x') y) := funext A
  rw [B, heckeOperator_twist_mul ho h0 μ hu, heckeOperator_const_mul ho h0, tw_inv, tw_inv]
  have h1 := tw_ne μ (b := b) (t1 p)
  have h2 := tw_ne μ (b := a) (t2 p)
  field_simp
theorem functional_sum_heckeOperator_eq_eigenvalue_mul {L : (GLv (Fin a) w → ℂ) → ℂ} {M : (GLv (Fin b) w → ℂ) → ℂ} (hLc : IsLinearOnTestFunctions L) (hMc : IsLinearOnTestFunctions M)
    {G F : GLv (Fin a) w → GLv (Fin b) w → ℂ} (hGc : ∀ x, IsCompactConjugationInvariant (G x)) (hGb : ∀ x, BiInv (Kw w b) (G x))
    (hHc : IsCompactConjugationInvariant fun x => M (G x)) (hHb : BiInv (Kw w a) fun x => M (G x)) {ι : Type} (s : Finset ι)
    (t1 : ι → GLv (Fin a) w) (t2 : ι → GLv (Fin b) w) (e1 e2 C : ι → ℂ)
    (h1 : ∀ p ∈ s, ∀ H, IsCompactConjugationInvariant H → BiInv (Kw w a) H → L (hL (t1 p) H) = e1 p * L H)
    (h2 : ∀ p ∈ s, ∀ H, IsCompactConjugationInvariant H → BiInv (Kw w b) H → M (hL (t2 p) H) = e2 p * M H)
    (hF : ∀ x y, F x y = ∑ p ∈ s, C p * hL (t1 p) (fun x' => hL (t2 p) (G x') y) x) :
    L (fun x => M (F x)) = (∑ p ∈ s, C p * e1 p * e2 p) * L (fun x => M (G x)) := by
  have hD : ∀ p ∈ s, ∀ x, IsCompactConjugationInvariant (fun y => hL (t1 p) (fun x' => hL (t2 p) (G x') y) x) ∧
      M (fun y => hL (t1 p) (fun x' => hL (t2 p) (G x') y) x) = e2 p * hL (t1 p) (fun x' => M (G x')) x := by
    intro p hp x
    have e : (fun y => hL (t1 p) (fun x' => hL (t2 p) (G x') y) x) =
        fun y => ∑ c ∈ (doubleCoset_maximalCompact_finite ho h0 (t1 p)⁻¹).toFinset, (1 : ℂ) * hL (t2 p) (G (x * c.out)) y := by
      ext y; rw [heckeOperator_eq_sum_doubleCoset₂ ho h0]; simp
    have hc : ∀ c ∈ (doubleCoset_maximalCompact_finite ho h0 (t1 p)⁻¹).toFinset, IsCompactConjugationInvariant (hL (t2 p) (G (x * c.out))) := fun c _ =>
      (cj_hL_and_biInv ho h0 _ (hGc _) (hGb _)).1
    rw [e]
    refine ⟨conjInvariant_finset_sum _ _ _ hc, ?_⟩
    rw [hMc.sum _ _ _ hc, heckeOperator_eq_sum_doubleCoset₂ ho h0, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by rw [h2 p hp _ (hGc _) (hGb _), one_mul]
  have e : (fun x => M (F x)) = fun x => ∑ p ∈ s, (C p * e2 p) * hL (t1 p) (fun x' => M (G x')) x := by
    ext x
    have : F x = fun y => ∑ p ∈ s, C p * (fun y => hL (t1 p) (fun x' => hL (t2 p) (G x') y) x) y :=
      funext (hF x)
    rw [this, hMc.sum _ _ _ fun p hp => (hD p hp x).1]
    exact Finset.sum_congr rfl fun p hp => by rw [(hD p hp x).2]; ring
  rw [e, hLc.sum _ _ _ fun p _ => (cj_hL_and_biInv ho h0 _ hHc hHb).1, Finset.sum_mul]
  exact Finset.sum_congr rfl fun p hp => by rw [h1 p hp _ hHc hHb]; ring
end hl

section sc
theorem twist_pow_mul_rearrange (r m e f : ℂ) (hr : r ≠ 0) (hm : m ≠ 0) (i j a' b' : ℕ) :
    ((r ^ 2) ^ (i * j))⁻¹ * ((m ^ (i * (j + b')))⁻¹ * r ^ (i * (j + b'))) * ((m ^ (j * (i + a')))⁻¹ * r ^ (j * (i + a'))) *
      (r ^ (i * a') * e) * (r ^ (j * b') * f) =
    r ^ ((i + j) * (a' + b')) * (((m ^ (j + b'))⁻¹) ^ i * e) * (((m ^ (i + a'))⁻¹) ^ j * f) := by
  simp only [inv_pow, ← pow_mul]
  field_simp
  ring
theorem term2 (r m e f : ℂ) (hr : r ≠ 0) (hm : m ≠ 0) (i j a' b' : ℕ) :
    (r ^ 2) ^ (i * b' + j * (i + a')) * ((m ^ (i * (j + b')))⁻¹ * r ^ (i * (j + b')))⁻¹ * ((m ^ (j * (i + a')))⁻¹ * r ^ (j * (i + a')))⁻¹ *
      (r ^ (i * a') * e) * (r ^ (j * b') * f) =
    r ^ ((i + j) * (a' + b')) * (((m ^ (j + b'))) ^ i * e) * (((m ^ (i + a'))) ^ j * f) := by
  simp only [inv_pow, ← pow_mul, mul_inv, inv_inv]
  field_simp
  ring
end sc
end BoxProductExpansion
end UnitaryTraceFormula
end
end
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
namespace BoxProductExpansion

section loc
variable {E : Type} [Field E] [NumberField E] {N a b : ℕ} {w : Pl E}

theorem residueCard_eq_sqrtResidueCard_sq (w : Pl E) : (SymplecticTransfer.qv w : ℂ) = (rt w : ℂ) ^ 2 := by
  rw [← sqrtResidueCard_sq w]; push_cast; rfl
theorem ofReal_sqrtResidueCard_ne_zero (w : Pl E) : (rt w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (sqrtResidueCard_pos w).ne'

theorem sc1 (μ : AutomorphicRepresentationsGL.Hecke E) {i j a b : ℕ} (hi : i ≤ a) (hj : j ≤ b) (e f : ℂ) :
    ((SymplecticTransfer.qv w : ℂ) ^ (i * j))⁻¹ * tw μ w b (tk w a i) * tw μ w a (tk w b j) *
      ((SymplecticTransfer.qv w : ℂ) ^ (((i * (a - i) : ℕ) : ℂ) / 2) * e) * ((SymplecticTransfer.qv w : ℂ) ^ (((j * (b - j) : ℕ) : ℂ) / 2) * f) =
    (SymplecticTransfer.qv w : ℂ) ^ ((((i + j) * (a + b - (i + j)) : ℕ) : ℂ) / 2) *
      ((((μ.loc w (SymplecticTransfer.unif w) : ℂ) ^ b)⁻¹ ^ i * e) * (((μ.loc w (SymplecticTransfer.unif w) : ℂ) ^ a)⁻¹ ^ j * f)) := by
  obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le hi
  obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [twist_uniformiserDiagonal μ hi, twist_uniformiserDiagonal μ hj, q_cpow, q_cpow, q_cpow]
  have e1 : i + a' - i = a' := by omega
  have e2 : j + b' - j = b' := by omega
  have e3 : i + a' + (j + b') - (i + j) = a' + b' := by omega
  rw [e1, e2, e3, residueCard_eq_sqrtResidueCard_sq w]
  exact (twist_pow_mul_rearrange _ _ e f (ofReal_sqrtResidueCard_ne_zero w) (Units.ne_zero _) i j a' b').trans (mul_assoc _ _ _)

theorem sc2 (μ : AutomorphicRepresentationsGL.Hecke E) {i j a b : ℕ} (hi : i ≤ a) (hj : j ≤ b) (e f : ℂ) :
    (SymplecticTransfer.qv w : ℂ) ^ (i * (b - j) + j * a) * tw μ w b (tk w a i)⁻¹ * tw μ w a (tk w b j)⁻¹ *
      ((SymplecticTransfer.qv w : ℂ) ^ (((i * (a - i) : ℕ) : ℂ) / 2) * e) * ((SymplecticTransfer.qv w : ℂ) ^ (((j * (b - j) : ℕ) : ℂ) / 2) * f) =
    (SymplecticTransfer.qv w : ℂ) ^ ((((i + j) * (a + b - (i + j)) : ℕ) : ℂ) / 2) *
      ((((μ.loc w (SymplecticTransfer.unif w) : ℂ) ^ b) ^ i * e) * (((μ.loc w (SymplecticTransfer.unif w) : ℂ) ^ a) ^ j * f)) := by
  obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le hi
  obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [tw_inv, tw_inv, twist_uniformiserDiagonal μ hi, twist_uniformiserDiagonal μ hj, q_cpow, q_cpow, q_cpow]
  have e1 : i + a' - i = a' := by omega
  have e2 : j + b' - j = b' := by omega
  have e3 : i + a' + (j + b') - (i + j) = a' + b' := by omega
  rw [e1, e2, e3, residueCard_eq_sqrtResidueCard_sq w]
  exact (term2 _ _ e f (ofReal_sqrtResidueCard_ne_zero w) (Units.ne_zero _) i j a' b').trans (mul_assoc _ _ _)

theorem twistedParameterSum_map_inv (μ : AutomorphicRepresentationsGL.Hecke E) (α β : Multiset ℂ) : (twistedParameterSum μ a b w α β).map (·⁻¹) =
    (α.map (·⁻¹)).map (fun z => z * (μ.loc w (SymplecticTransfer.unif w) : ℂ) ^ b) +
      (β.map (·⁻¹)).map fun z => z * (μ.loc w (SymplecticTransfer.unif w) : ℂ) ^ a := by
  simp [twistedParameterSum, Multiset.map_add, Multiset.map_map]
  exact congrArg₂ (· + ·) (Multiset.map_congr rfl fun _ _ => mul_comm _ _) (Multiset.map_congr rfl fun _ _ => mul_comm _ _)

variable (ho : LocalOrbitalIntegralBasics) (h0 : HeckePreservesSpherical) (ht : TestFunctionTransfer) (hc : HeckeConstantTerms) (μ : AutomorphicRepresentationsGL.Hecke E)
include ho h0 ht hc

theorem leviTransfer_heckeOperator_eigenvalue {L : (GLv (Fin a) w → ℂ) → ℂ} {M : (GLv (Fin b) w → ℂ) → ℂ} (hLc : IsLinearOnTestFunctions L) (hMc : IsLinearOnTestFunctions M) {α β : Multiset ℂ}
    (ca : Multiset.card α = a) (cb : Multiset.card β = b) (hu : ∀ x : (Fv E w)ˣ, ‖x.val‖ = 1 → μ.loc w x = 1)
    (hLs : ∀ f, IsCompactConjugationInvariant f → BiInv (Kw w a) f → ∀ k ≤ a, L (hL (tk w a k) f) = ev w a k α * L f ∧
      L (hL (tk w a k)⁻¹ f) = ev w a k (α.map (·⁻¹)) * L f)
    (hMs : ∀ f, IsCompactConjugationInvariant f → BiInv (Kw w b) f → ∀ k ≤ b, M (hL (tk w b k) f) = ev w b k β * M f ∧
      M (hL (tk w b k)⁻¹ f) = ev w b k (β.map (·⁻¹)) * M f)
    (f : GLv (Fin (a + b)) w → ℂ) (hf : IsCompactConjugationInvariant f) (hb : BiInv (Kw w (a + b)) f) (k : ℕ) (hk : k ≤ a + b) :
    (L fun x => M fun y => leviTransfer μ (hL (tk w (a + b) k) f) x y) =
      ev w (a + b) k (twistedParameterSum μ a b w α β) * (L fun x => M fun y => leviTransfer μ f x y) ∧
    (L fun x => M fun y => leviTransfer μ (hL (tk w (a + b) k)⁻¹ f) x y) =
      ev w (a + b) k ((twistedParameterSum μ a b w α β).map (·⁻¹)) * (L fun x => M fun y => leviTransfer μ f x y) := by
  have BI := ((ht ho E w a b μ).2.2.2.2.1 hu).2 f hf.1 hb
  have hGc := conjInvariant_leviTransfer a b w ho ht μ hf
  have hHc := cj_apply_trf_of_cj_of_CL a b w ho ht μ hf hMc
  have hHb := bi_M BI.1 M
  obtain ⟨s, hsd⟩ : ∃ s : Finset (ℕ × ℕ), s = (Finset.range (a + 1) ×ˢ Finset.range (b + 1)).filter (fun p => p.1 + p.2 = k) := ⟨_, rfl⟩
  have hs : ∀ p ∈ s, p.1 ≤ a ∧ p.2 ≤ b ∧ p.1 + p.2 = k := by
    intro p hp
    rw [hsd] at hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    exact ⟨by omega, by omega, hp.2⟩
  have H := hc ho E w a b f hf.1 hb k hk
  simp only [← hsd] at H
  constructor
  · have T := trf_eq_sum_hL_hL_trf ho h0 μ hu (s := s) (c := fun p : ℕ × ℕ => ((SymplecticTransfer.qv w : ℂ) ^ (p.1 * p.2))⁻¹)
      (t1 := fun p => tk w a p.1) (t2 := fun p => tk w b p.2) (H := hL (tk w (a + b) k) f) (f := f) fun x y => (H x y).1
    have h1 : ∀ p ∈ s, ∀ G, IsCompactConjugationInvariant G → BiInv (Kw w a) G → L (hL (tk w a p.1) G) = ev w a p.1 α * L G :=
      fun p hp G hG hB => (hLs G hG hB p.1 (hs p hp).1).1
    have h2 : ∀ p ∈ s, ∀ G, IsCompactConjugationInvariant G → BiInv (Kw w b) G → M (hL (tk w b p.2) G) = ev w b p.2 β * M G :=
      fun p hp G hG hB => (hMs G hG hB p.2 (hs p hp).2.1).1
    refine (functional_sum_heckeOperator_eq_eigenvalue_mul ho h0 hLc hMc hGc BI.2 hHc hHb s (fun p => tk w a p.1) (fun p => tk w b p.2)
      (fun p => ev w a p.1 α) (fun p => ev w b p.2 β) _ h1 h2 T).trans (congrArg (· * _) ?_)
    rw [ev, twistedParameterSum, esymm_add_eq_sum_filter_product _ _ (a := a) (b := b) (by simp [ca]) (by simp [cb]), ← hsd, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨h1, h2, h3⟩ := hs p hp
    have := sc1 (w := w) μ h1 h2 (α.esymm p.1) (β.esymm p.2)
    rw [h3] at this
    rw [esymm_map_mul_right, esymm_map_mul_right, ← this]
    rfl
  · have T := trf_eq_sum_hL_hL_trf ho h0 μ hu (s := s) (c := fun p : ℕ × ℕ => (SymplecticTransfer.qv w : ℂ) ^ (p.1 * (b - p.2) + p.2 * a))
      (t1 := fun p => (tk w a p.1)⁻¹) (t2 := fun p => (tk w b p.2)⁻¹) (H := hL (tk w (a + b) k)⁻¹ f) (f := f)
      fun x y => (H x y).2
    have h1 : ∀ p ∈ s, ∀ G, IsCompactConjugationInvariant G → BiInv (Kw w a) G → L (hL (tk w a p.1)⁻¹ G) = ev w a p.1 (α.map (·⁻¹)) * L G :=
      fun p hp G hG hB => (hLs G hG hB p.1 (hs p hp).1).2
    have h2 : ∀ p ∈ s, ∀ G, IsCompactConjugationInvariant G → BiInv (Kw w b) G → M (hL (tk w b p.2)⁻¹ G) = ev w b p.2 (β.map (·⁻¹)) * M G :=
      fun p hp G hG hB => (hMs G hG hB p.2 (hs p hp).2.1).2
    refine (functional_sum_heckeOperator_eq_eigenvalue_mul ho h0 hLc hMc hGc BI.2 hHc hHb s (fun p => (tk w a p.1)⁻¹) (fun p => (tk w b p.2)⁻¹)
      (fun p => ev w a p.1 (α.map (·⁻¹))) (fun p => ev w b p.2 (β.map (·⁻¹))) _ h1 h2 T).trans (congrArg (· * _) ?_)
    rw [ev, twistedParameterSum_map_inv, esymm_add_eq_sum_filter_product _ _ (a := a) (b := b) (by simp [ca]) (by simp [cb]), ← hsd, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨h1, h2, h3⟩ := hs p hp
    have := sc2 (w := w) μ h1 h2 ((α.map (·⁻¹)).esymm p.1) ((β.map (·⁻¹)).esymm p.2)
    rw [h3] at this
    rw [esymm_map_mul_right, esymm_map_mul_right, ← this]
    rfl
end loc

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}
variable (ho : LocalOrbitalIntegralBasics) (h0 : HeckePreservesSpherical) (ht : TestFunctionTransfer) (hc : HeckeConstantTerms) {W : UnitaryTraceComparison.Half E} {R : Finset (Pl E)} {μ : AutomorphicRepresentationsGL.Hecke E} {X : SpectralExpansionFamily E a} {Y : SpectralExpansionFamily E b}
include ho h0 ht hc

theorem box_sph (hμ : UnrOff μ R) (hx : X.Ok W R) (hy : Y.Ok W R) (p : (SpectralExpansionFamily.box μ X Y).ι) (w) (hw : w ∈ W.W) (hR : w ∉ R)
    (α) (hs : (SpectralExpansionFamily.box μ X Y).s p w = some α) : α.card = a + b ∧ 0 ∉ α ∧ (SpectralExpansionFamily.box μ X Y).θ p w (one w (a + b)) = 1 ∧
    ∀ f, IsCompactConjugationInvariant f → BiInv (Kw w (a + b)) f → ∀ k ≤ a + b, (SpectralExpansionFamily.box μ X Y).θ p w (hL (tk w (a + b) k) f) = ev w (a + b) k α * (SpectralExpansionFamily.box μ X Y).θ p w f ∧
      (SpectralExpansionFamily.box μ X Y).θ p w (hL (tk w (a + b) k)⁻¹ f) = ev w (a + b) k (α.map (·⁻¹)) * (SpectralExpansionFamily.box μ X Y).θ p w f := by
  have h : ((X.s p.1 w).bind fun α => (Y.s p.2 w).map fun β => twistedParameterSum μ a b w α β) = some α := hs
  cases h1 : X.s p.1 w with
  | none => simp [h1] at h
  | some α₁ =>
    cases h2 : Y.s p.2 w with
    | none => simp [h1, h2] at h
    | some β₁ =>
      simp only [h1, h2, Option.bind_some, Option.map_some, Option.some.injEq] at h
      subst h
      obtain ⟨c1, z1, o1, e1⟩ := hx.sph p.1 w hw hR _ h1
      obtain ⟨c2, z2, o2, e2⟩ := hy.sph p.2 w hw hR _ h2
      have hL' := hx.lin p.1 w hw
      have hM' := hy.lin p.2 w hw
      have hm : (μ.loc w (SymplecticTransfer.unif w) : ℂ) ≠ 0 := Units.ne_zero _
      refine ⟨by simp [twistedParameterSum, c1, c2], ?_, ?_, fun f hf hb k hk => ?_⟩
      · simp only [twistedParameterSum, Multiset.mem_add, Multiset.mem_map, not_or, not_exists, not_and]
        refine ⟨fun z hz e => ?_, fun z hz e => ?_⟩
        · rcases mul_eq_zero.1 e with e | e
          · exact z1 (e ▸ hz)
          · exact inv_ne_zero (pow_ne_zero _ hm) e
        · rcases mul_eq_zero.1 e with e | e
          · exact z2 (e ▸ hz)
          · exact inv_ne_zero (pow_ne_zero _ hm) e
      · show (X.θ p.1 w fun x => Y.θ p.2 w fun y => leviTransfer μ (one w (a + b)) x y) = 1
        rw [box_one a b w ho ht μ hL' hM' (hμ w hR), o1, o2, one_mul]
      · exact leviTransfer_heckeOperator_eigenvalue ho h0 ht hc μ hL' hM' c1 c2 (hμ w hR) e1 e2 f hf hb k hk

theorem spectralExpansionFamily_box_ok (hμ : UnrOff μ R) (hx : X.Ok W R) (hy : Y.Ok W R) : (SpectralExpansionFamily.box μ X Y).Ok W R where
  lin p w hw := box_cl a b w ho ht μ (hx.lin p.1 w hw) (hy.lin p.2 w hw)
  nsp p w hw hR hs f hf hb := box_local_eq_zero_of_parameter_none ho ht hμ hx hy p w hw hR hs f hf hb
  sph p w hw hR α hs := box_sph ho h0 ht hc hμ hx hy p w hw hR α hs
  ae p := box_ae hx hy p
  fin m hm := box_fin ho ht hμ hx hy m hm
end BoxProductExpansion
end UnitaryTraceFormula
end
end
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
namespace BoxProductExpansion

section gen
theorem finsum_mem_eq_sum_ite {ι : Type} (s : Set ι) (g : ι → ℂ) (Z : Finset ι) (h : ∀ a, g a ≠ 0 → a ∈ Z) :
    ∑ᶠ a ∈ s, g a = ∑ a ∈ Z, if a ∈ s then g a else 0 := by
  rw [finsum_mem_def, finsum_eq_sum_of_support_subset (s := Z)]
  · exact Finset.sum_congr rfl fun a _ => by simp [Set.indicator_apply]
  · intro a ha
    have h1 : s.indicator g a ≠ 0 := ha
    exact_mod_cast h a fun e => h1 (by simp [Set.indicator_apply, e])

theorem finsum_mem_sum_comm_of_finite_support {ι Ξ : Type} [Fintype Ξ] (s : Set ι) (f : Ξ → ι → ℂ) (h : ∀ ξ, (Function.support (f ξ)).Finite) :
    ∑ᶠ a ∈ s, ∑ ξ, f ξ a = ∑ ξ, ∑ᶠ a ∈ s, f ξ a := by
  have hZ : ∀ ξ a, f ξ a ≠ 0 → a ∈ Finset.univ.biUnion fun ξ => (h ξ).toFinset := fun ξ a ha =>
    Finset.mem_biUnion.2 ⟨ξ, Finset.mem_univ _, (h ξ).mem_toFinset.2 ha⟩
  rw [finsum_mem_eq_sum_ite s _ (Finset.univ.biUnion fun ξ => (h ξ).toFinset) ?_]
  · rw [Finset.sum_congr rfl fun ξ _ => finsum_mem_eq_sum_ite s (f ξ) _ (hZ ξ), Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases c : a ∈ s <;> simp [c]
  · intro a ha
    obtain ⟨ξ, -, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
    exact hZ ξ a h1

theorem fs_set {I J : Type} (P : I → Prop) (P' : J → Prop) (Φ : I → ℂ) (Ψ : J → ℂ) (hΦ : (Function.support Φ).Finite)
    (hΨ : (Function.support Ψ).Finite) : ∑ᶠ p ∈ {p : I × J | P p.1 ∧ P' p.2}, Φ p.1 * Ψ p.2 =
      (∑ᶠ i ∈ {i | P i}, Φ i) * ∑ᶠ j ∈ {j | P' j}, Ψ j := by
  rw [finsum_mem_eq_sum_ite _ _ (hΦ.toFinset ×ˢ hΨ.toFinset), finsum_mem_eq_sum_ite _ Φ hΦ.toFinset, finsum_mem_eq_sum_ite _ Ψ hΨ.toFinset, Finset.sum_mul_sum,
    Finset.sum_product]
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases c : P i <;> by_cases d : P' j <;> simp [c, d]
  · exact fun a ha => hΨ.mem_toFinset.2 ha
  · exact fun a ha => hΦ.mem_toFinset.2 ha
  · intro p hp
    exact Finset.mem_product.2 ⟨hΦ.mem_toFinset.2 (left_ne_zero_of_mul hp), hΨ.mem_toFinset.2 (right_ne_zero_of_mul hp)⟩

theorem part_split {I J A B : Type} (σ : I → A) (ρ : J → B) (Q : A → B → Prop) (Φ : I → ℂ) (Ψ : J → ℂ)
    (hΦ : (Function.support Φ).Finite) (hΨ : (Function.support Ψ).Finite) :
    ∑ᶠ p ∈ {p : I × J | Q (σ p.1) (ρ p.2)}, Φ p.1 * Ψ p.2 =
      ∑ ab ∈ (hΦ.toFinset.image σ ×ˢ hΨ.toFinset.image ρ).filter (fun ab => Q ab.1 ab.2),
        (∑ᶠ i ∈ {i | σ i = ab.1}, Φ i) * ∑ᶠ j ∈ {j | ρ j = ab.2}, Ψ j := by
  have h1 : ∀ a, Φ a ≠ 0 → a ∈ hΦ.toFinset := fun a ha => hΦ.mem_toFinset.2 ha
  have h2 : ∀ a, Ψ a ≠ 0 → a ∈ hΨ.toFinset := fun a ha => hΨ.mem_toFinset.2 ha
  rw [finsum_mem_eq_sum_ite _ _ (hΦ.toFinset ×ˢ hΨ.toFinset) fun p hp =>
    Finset.mem_product.2 ⟨h1 _ (left_ne_zero_of_mul hp), h2 _ (right_ne_zero_of_mul hp)⟩]
  have e : (∑ p ∈ hΦ.toFinset ×ˢ hΨ.toFinset, if p ∈ {p : I × J | Q (σ p.1) (ρ p.2)} then Φ p.1 * Ψ p.2 else 0) =
      ∑ p ∈ (hΦ.toFinset ×ˢ hΨ.toFinset).filter (fun p => Q (σ p.1) (ρ p.2)), Φ p.1 * Ψ p.2 := by
    rw [Finset.sum_filter]; rfl
  rw [e, ← Finset.sum_fiberwise_of_maps_to (g := fun p : I × J => (σ p.1, ρ p.2))
    (t := (hΦ.toFinset.image σ ×ˢ hΨ.toFinset.image ρ).filter (fun ab => Q ab.1 ab.2))]
  · refine Finset.sum_congr rfl fun ab hab => ?_
    rw [finsum_mem_eq_sum_ite _ Φ _ h1, finsum_mem_eq_sum_ite _ Ψ _ h2]
    have e1 : (∑ a ∈ hΦ.toFinset, if a ∈ {i | σ i = ab.1} then Φ a else 0) =
        ∑ a ∈ hΦ.toFinset.filter (fun i => σ i = ab.1), Φ a := by rw [Finset.sum_filter]; rfl
    have e2 : (∑ a ∈ hΨ.toFinset, if a ∈ {i | ρ i = ab.2} then Ψ a else 0) =
        ∑ a ∈ hΨ.toFinset.filter (fun i => ρ i = ab.2), Ψ a := by rw [Finset.sum_filter]; rfl
    rw [e1, e2, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext ⟨i, j⟩
    have hq := (Finset.mem_filter.1 hab).2
    simp only [Finset.mem_filter, Finset.mem_product, Prod.ext_iff]
    constructor
    · rintro ⟨⟨⟨a, b⟩, c⟩, d, e⟩
      exact ⟨⟨a, d⟩, b, e⟩
    · rintro ⟨⟨a, d⟩, b, e⟩
      exact ⟨⟨⟨a, b⟩, d ▸ e ▸ hq⟩, d, e⟩
  · intro p hp
    obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hp
    obtain ⟨h5, h6⟩ := Finset.mem_product.1 h3
    exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ h5, Finset.mem_image_of_mem _ h6⟩, h4⟩

theorem fp_split {ι : Type} (s : Set ι) (T : Finset ι) (F : ι → ℂ) (hT : ∀ w ∈ T, w ∈ s)
    (hF : ∀ᶠ w in cofinite, w ∈ s → F w = 1) : ∏ᶠ w ∈ s, F w = (∏ w ∈ T, F w) * ∏ᶠ w ∈ s \ (T : Set ι), F w := by
  have hf : (s ∩ Function.mulSupport F).Finite := by
    refine (Filter.eventually_cofinite.1 hF).subset ?_
    rintro w ⟨h1, h2⟩ h3
    exact h2 (h3 h1)
  have e : s = (T : Set ι) ∪ s \ (T : Set ι) := by
    rw [Set.union_diff_self]; exact (Set.union_eq_self_of_subset_left fun w hw => hT w hw).symm
  conv_lhs => rw [e]
  rw [finprod_mem_union' Set.disjoint_sdiff_right ?_ ?_, finprod_mem_coe_finset]
  · exact (T.finite_toSet).inter_of_left _
  · exact hf.subset fun w hw => ⟨hw.1.1, hw.2⟩
end gen
end BoxProductExpansion
end UnitaryTraceFormula
end
end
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
namespace BoxProductExpansion

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N a b : ℕ}

structure Gd (X : SpectralExpansionFamily E N) (W : UnitaryTraceComparison.Half E) : Prop where
  lin : ∀ i, ∀ w ∈ W.W, IsLinearOnTestFunctions (X.θ i w)
  un : ∀ i, ∀ᶠ w in cofinite, w ∈ W.W → X.θ i w (one w N) = 1
  fin : ∀ τ : ProductTestFunction₅ E N, {i | X.c i * X.tm W i τ ≠ 0}.Finite

def mk (ho : LocalOrbitalIntegralBasics) (T : Finset (Pl E)) (u : Pl E) {n : Pl E → ℕ} (g : ∀ w, Fin (n w) → GLv (Fin N) w → ℂ)
    (hg : ∀ w j, IsCompactConjugationInvariant (g w j)) (ξ : ∀ w : T, Fin (n w)) : ProductTestFunction₅ E N where
  f w := if h : w ∈ T then g w (ξ ⟨w, h⟩) else if w = u then 0 else one w N
  cj w := by
    by_cases h : w ∈ T
    · simp only [dif_pos h]; exact hg _ _
    · simp only [dif_neg h]
      by_cases c : w = u
      · simp only [if_pos c]; exact conjInvariant_zero
      · simp only [if_neg c]; exact (ho E w N).2.2.2.1
  ae := by
    filter_upwards [T.finite_toSet.eventually_cofinite_notMem, (Set.finite_singleton u).eventually_cofinite_notMem]
      with w h1 h2
    have h1' : w ∉ T := h1
    have h2' : w ≠ u := h2
    simp only [dif_neg h1', if_neg h2']

section mk
variable (ho : LocalOrbitalIntegralBasics) {T : Finset (Pl E)} {u : Pl E} {n : Pl E → ℕ} {g : ∀ w, Fin (n w) → GLv (Fin N) w → ℂ}
  (hg : ∀ w j, IsCompactConjugationInvariant (g w j)) (ξ : ∀ w : T, Fin (n w))
theorem mk_in {w : Pl E} (h : w ∈ T) : (mk ho T u g hg ξ).f w = g w (ξ ⟨w, h⟩) := dif_pos h
theorem mk_off {w : Pl E} (h : w ∉ T) (c : w ≠ u) : (mk ho T u g hg ξ).f w = one w N := by
  show (if h : w ∈ T then g w (ξ ⟨w, h⟩) else if w = u then 0 else one w N) = _
  rw [dif_neg h, if_neg c]
theorem mk_u (h : u ∉ T) : (mk ho T u g hg ξ).f u = 0 := by
  show (if h : u ∈ T then g u (ξ ⟨u, h⟩) else if u = u then 0 else one u N) = _
  rw [dif_neg h, if_pos rfl]

theorem expansionTerm_mk_eq_prod {W : UnitaryTraceComparison.Half E} {X : SpectralExpansionFamily E N} (hX : Gd X W) (i) (hTW : ∀ w ∈ T, w ∈ W.W) (hu : u ∈ W.W → u ∈ T) :
    X.tm W i (mk ho T u g hg ξ) = (∏ w : T, X.θ i w (g w (ξ w))) * ∏ᶠ w ∈ W.W \ (T : Set (Pl E)), X.θ i w (one w N) := by
  have hne : ∀ w ∈ W.W, w ∉ T → w ≠ u := fun w hw hT e => hT (e ▸ hu (e ▸ hw))
  unfold SpectralExpansionFamily.tm
  rw [fp_split W.W T _ hTW ?_, ← Finset.prod_coe_sort]
  · congr 1
    · exact Finset.prod_congr rfl fun w _ => by rw [mk_in ho hg ξ w.2]
    · refine finprod_mem_congr rfl fun w hw => ?_
      rw [mk_off ho hg ξ hw.2 (hne w hw.1 hw.2)]
  · filter_upwards [hX.un i, T.finite_toSet.eventually_cofinite_notMem] with w h1 h2 hw
    rw [mk_off ho hg ξ h2 (hne w hw h2)]
    exact h1 hw
end mk

def IsProductDecomposition₂ (μ : AutomorphicRepresentationsGL.Hecke E) (W : UnitaryTraceComparison.Half E) (τ : ProductTestFunction₅ E (a + b)) (u : Pl E) (T : Finset (Pl E)) (Ξ : Type) [Fintype Ξ]
    (t1 : Ξ → ProductTestFunction₅ E a) (t2 : Ξ → ProductTestFunction₅ E b) : Prop :=
  (∀ ξ, ∀ w ∈ W.W, w ∉ T → (t1 ξ).f w = one w a ∧ (t2 ξ).f w = one w b) ∧
  (SupportedOnRegularSemisimple (τ.f u) → ∀ ξ, SupportedOnRegularSemisimple ((t1 ξ).f u) ∧ SupportedOnRegularSemisimple ((t2 ξ).f u)) ∧
  ∀ (X : SpectralExpansionFamily E a) (Y : SpectralExpansionFamily E b), Gd X W → Gd Y W → ∀ p : X.ι × Y.ι,
    (SpectralExpansionFamily.box μ X Y).tm W p τ = ∑ ξ, X.tm W p.1 (t1 ξ) * Y.tm W p.2 (t2 ξ)

theorem dec_ex (ho : LocalOrbitalIntegralBasics) (ht : TestFunctionTransfer) (μ : AutomorphicRepresentationsGL.Hecke E) (W : UnitaryTraceComparison.Half E) (τ : ProductTestFunction₅ E (a + b)) (u : Pl E) (T : Finset (Pl E))
    (hTW : ∀ w ∈ T, w ∈ W.W) (hu : u ∈ W.W → u ∈ T)
    (hoff : ∀ w ∈ W.W, w ∉ T → τ.f w = one w (a + b) ∧ ∀ x : (Fv E w)ˣ, ‖x.val‖ = 1 → μ.loc w x = 1) :
    ∃ (Ξ : Type) (_ : Fintype Ξ) (t1 : Ξ → ProductTestFunction₅ E a) (t2 : Ξ → ProductTestFunction₅ E b), IsProductDecomposition₂ μ W τ u T Ξ t1 t2 := by
  choose n g h hj hd hr using fun w => (ht ho E w a b μ).1 (τ.f w) (τ.cj w)
  have hg : ∀ w j, IsCompactConjugationInvariant (g w j) := fun w j => (hj w j).1
  have hh : ∀ w j, IsCompactConjugationInvariant (h w j) := fun w j => (hj w j).2.1
  have hne : ∀ w ∈ W.W, w ∉ T → w ≠ u := fun w hw hT e => hT (e ▸ hu (e ▸ hw))
  refine ⟨∀ w : T, Fin (n w), inferInstance, mk ho T u g hg, mk ho T u h hh, fun ξ w hw hT =>
    ⟨mk_off ho hg ξ hT (hne w hw hT), mk_off ho hh ξ hT (hne w hw hT)⟩, fun hreg ξ => ?_, fun X Y hX hY p => ?_⟩
  · by_cases c : u ∈ T
    · rw [mk_in ho hg ξ c, mk_in ho hh ξ c]
      exact (hj u _).2.2.2 hreg
    · rw [mk_u ho hg ξ c, mk_u ho hh ξ c]
      exact ⟨fun x hx => absurd rfl hx, fun x hx => absurd rfl hx⟩
  · have h1 : ∀ w ∈ W.W, w ∉ T → X.θ p.1 w (fun x => Y.θ p.2 w fun y => leviTransfer μ (τ.f w) x y) =
        X.θ p.1 w (one w a) * Y.θ p.2 w (one w b) := fun w hw hT => by
      rw [(hoff w hw hT).1]
      exact box_one a b w ho ht μ (hX.lin _ w hw) (hY.lin _ w hw) (hoff w hw hT).2
    have hT : ∀ᶠ w in cofinite, w ∉ T := T.finite_toSet.eventually_cofinite_notMem
    have hfx : ((W.W \ (T : Set (Pl E))) ∩ Function.mulSupport fun w => X.θ p.1 w (one w a)).Finite := by
      refine (Filter.eventually_cofinite.1 (hX.un p.1)).subset ?_
      rintro w ⟨h2, h3⟩ h4
      exact h3 (h4 h2.1)
    have hfy : ((W.W \ (T : Set (Pl E))) ∩ Function.mulSupport fun w => Y.θ p.2 w (one w b)).Finite := by
      refine (Filter.eventually_cofinite.1 (hY.un p.2)).subset ?_
      rintro w ⟨h2, h3⟩ h4
      exact h3 (h4 h2.1)
    show (∏ᶠ w ∈ W.W, X.θ p.1 w (fun x => Y.θ p.2 w fun y => leviTransfer μ (τ.f w) x y)) = _
    rw [fp_split W.W T _ hTW ?_]
    · rw [finprod_mem_congr rfl fun w hw => h1 w hw.1 hw.2, finprod_mem_mul_distrib' hfx hfy, ← Finset.prod_coe_sort]
      have e : ∀ w : T, X.θ p.1 w.1 (fun x => Y.θ p.2 w.1 fun y => leviTransfer μ (τ.f w.1) x y) =
          ∑ k, X.θ p.1 w.1 (g w.1 k) * Y.θ p.2 w.1 (h w.1 k) := fun w =>
        dec_LM (hX.lin _ _ (hTW _ w.2)) (hY.lin _ _ (hTW _ w.2)) (hg _) (hh _) (hd w.1)
      rw [Finset.prod_congr rfl fun w _ => e w, Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      rw [expansionTerm_mk_eq_prod ho hg ξ hX _ hTW hu, expansionTerm_mk_eq_prod ho hh ξ hY _ hTW hu, Finset.prod_mul_distrib]
      ring
    · filter_upwards [hX.un p.1, hY.un p.2, hT] with w h2 h3 h4 hw
      rw [h1 w hw h4, h2 hw, h3 hw, one_mul]
end BoxProductExpansion
end UnitaryTraceFormula
end
end
section
open scoped NumberField Matrix Topology Classical
open MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂ BiInv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula
theorem hL0 : HeckePreservesSpherical := fun hO E _ _ w N t => by
  obtain ⟨-, ho, hc, -⟩ := hO E w N
  exact ⟨HeckeDoubleCosetSums.dc_finite_of_isOpen_of_isCompact ho hc t, fun f hf hb => HeckeDoubleCosetSums.heckeOperator_spherical ho hc t hf hb⟩
theorem hCT : HeckeConstantTerms := fun hO E _ _ w a b f hf hb k hk x y => by
  have ho : ∀ n, IsOpen (Kw w n : Set (GLv (Fin n) w)) := fun n => (hO E w n).2.1
  have hc : ∀ n, IsCompact (Kw w n : Set (GLv (Fin n) w)) := fun n => (hO E w n).2.2.1
  exact ⟨HeckeDoubleCosetSums.flat_heckeOperator ho hc hf hb hk x y, HeckeDoubleCosetSums.flat_hLi ho hc hf hb hk x y⟩
end UnitaryTraceFormula
end
end
