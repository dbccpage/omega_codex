import Gln.AnabelianGeometry.ProPGrothendieckConjecture.NonabelianImageStatement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OpenImageReduction.Assembly

noncomputable section
namespace ProPGrothendieck.ProPGroupsOfCurves
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.OpenImageReduction
open ProPGrothendieck.ProSigmaFreeGroups (FeP)
section
variable (p : ℕ) [Fact p.Prime] (P : Set ℕ) {K k Q E : Type} [Field K] [Field k] [Algebra K k] [Group Q] [TopologicalSpace Q] [Group E] [TopologicalSpace E]
  (j : Q →* E) (π : E →* (k ≃ₐ[K] k))
def IsCompleteCurveKernel (Z : Subgroup E) : Prop := ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra K Ω) (_ : IsAlgClosed Ω) (M : IntermediateField K Ω) (_ : Algebra.IsAlgebraic M Ω) (D : Set _)
  (i : (Ω ≃ₐ[M] Ω) →* E) (e : algebraicClosure K Ω ≃ₐ[K] k), (M.FG ∧ Algebra.trdeg K M = 1 ∧ D.Finite ∧ Continuous i ∧ Function.Surjective i ∧
    i.ker = (NuS M D P).map (Ge M).subtype ∧ ∀ (t : Ω ≃ₐ[M] Ω) (x y : algebraicClosure K Ω), (y : Ω) = t x → e y = π (i t) (e x)) ∧
    Z = ((NuS M ∅ {p}).map (Ge M).subtype).map i
def IsCurveSubfieldGroup (b : Prop) (R : Subgroup E) (n : ℕ) : Prop :=
  ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra K Ω) (_ : IsAlgClosed Ω) (L : IntermediateField K Ω) (_ : Algebra.IsAlgebraic L Ω) (A : Finset Ω)
    (e : algebraicClosure K Ω ≃ₐ[K] k) (φ : (Ω ≃ₐ[L] Ω) →* E), L = adjoin K (A : Set Ω) ∧ Algebra.trdeg K L = n ∧ Continuous φ ∧ φ.range = R ∧
    (∀ (s : Ω ≃ₐ[L] Ω) (x y : algebraicClosure K Ω), (y : Ω) = s x → e y = π (φ s) (e x)) ∧
    ∀ V : ValuationSubring Ω, (∀ c, algebraMap K Ω c ∈ V) → b ∨ (A : Set Ω) ⊆ V → ∀ s : Ω ≃ₐ[L] Ω, (∀ x ∈ V, V.valuation (s x - x) < 1) → φ s = 1
def IsNonabelianModulo (R Z : Subgroup E) : Prop := ∃ x ∈ R ⊓ π.ker, ∃ y ∈ R ⊓ π.ker, x * y * x⁻¹ * y⁻¹ ∉ Z
def Kx (U : Set E) (O : Subgroup Q) (x : O) : Prop := ∀ s ∈ U, ∀ y : O, j y = s * j x * s⁻¹ → ∀ l : O →* Multiplicative ℤ_[p], Continuous l →
  (l y).toAdd = ck p (π s) * (l x).toAdd
end
def InfiniteIndexSubgroupsFree : Prop := OpenImageReduction.ForallProfiniteGroups₂ fun p _ P Q _ _ _ => P = {p} → IsSurfaceOrFreeProSigma P Q → ∀ N : Subgroup Q, IsTopologicallyFinitelyGenerated₃ N → ¬ IsOpen (N : Set Q) → ∃ (r : ℕ) (a : Fin r → N), FeP P a
def CharactersExtendAndSeparate : Prop := OpenImageReduction.ForallProfiniteGroups₂ fun p _ P Q _ _ _ => P = {p} → (IsSurfaceOrFreeProSigma P Q → (∀ N : Subgroup Q, IsTopologicallyFinitelyGenerated₃ N → ∃ (U : Subgroup Q) (h : N ≤ U), IsOpen (U : Set Q) ∧
    ∀ l : N →* Multiplicative ℤ_[p], Continuous l → ∃ m : U →* Multiplicative ℤ_[p], Continuous m ∧ m.comp (Subgroup.inclusion h) = l) ∧
  ∀ x : Q, x ≠ 1 → ∃ (U : Subgroup Q) (h : x ∈ U) (l : U →* Multiplicative ℤ_[p]), IsOpen (U : Set Q) ∧ Continuous l ∧ l ⟨x, h⟩ ≠ 1) ∧
  ∀ (g : ℕ) (a b : Fin g → Q), SfS P a b → (∀ (r : ℕ) (c : Fin r → Q), ¬ FeP P c) ∧ ∀ (W : Subgroup Q) (z : Q),
    (W ⊔ Subgroup.zpowers z).topologicalClosure = ⊤ → ∃ l : Q →* Multiplicative ℤ_[p], Continuous l ∧ ¬ W ≤ l.ker
def AbelianImagesAreCyclic : Prop := OpenImageReduction.ForallProfiniteGroups₂ fun p _ P Q _ _ _ => P = {p} → IsSurfaceOrFreeProSigma P Q → (∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] (w : F →* Q),
    Continuous w → IsTopologicallyFinitelyGenerated₃ (⊤ : Subgroup F) → (∀ x y, w (x * y) = w (y * x)) → ∃ z, (w.ker ⊔ Subgroup.zpowers z).topologicalClosure = ⊤) ∧
  ∀ N : Subgroup Q, IsTopologicallyFinitelyGenerated₃ N → (∃ x ∈ N, ∃ y ∈ N, x * y ≠ y * x) → IsOpen (N : Set Q) ∨ IsProSigmaWithOddPrime p P N ∧ ∃ (r : ℕ) (a : Fin r → N), FeS P a
def S2 : Prop := OpenImageReduction.ForallProSigmaExtensions fun p _ _ K _ Q E _ _ _ _ _ _ _ j π => ∀ [IsTopologicalGroup Q] b (R : Subgroup E) n, IsSubPadic p K → IsCurveSubfieldGroup π b R n → (IsOpen (R.comap j : Set Q) → IsOpen (R : Set E)) ∧
  (∀ W ∈ nhds (1 : R), π '' (Subtype.val '' W) ∈ nhds 1) ∧
  (IsNonabelianModulo π R ⊥ → ∃ R' ≤ R, IsCurveSubfieldGroup π b R' 1 ∧ IsNonabelianModulo π R' ⊥ ∧ IsTopologicallyFinitelyGenerated₃ (R'.comap j))
def CompleteCurveKernelLevels : Prop := OpenImageReduction.ForallProSigmaExtensions fun p _ P K _ _ E _ _ _ _ _ _ _ _ π => IsSubPadic p K → ∀ Z (R : Subgroup E), IsCompleteCurveKernel p P π Z → IsOpen (R : Set E) →
  (IsNonabelianModulo π ⊤ Z → IsNonabelianModulo π R Z) ∧ ∃ Z', IsCompleteCurveKernel p P (π.comp R.subtype) Z' ∧ Z' ≤ Z.comap R.subtype
def ExistsLevelOfGenusTwoLE : Prop := OpenImageReduction.ForallProSigmaExtensions fun p _ P K _ _ E _ _ _ _ _ _ _ j π => IsSubPadic p K → ∀ Z, IsCompleteCurveKernel p P π Z → IsNonabelianModulo π ⊤ ((primeSetResidualKernel {p} {1}).map j) → ∃ (R : Subgroup E) (Z' : Subgroup R),
  IsOpen (R : Set E) ∧ IsCompleteCurveKernel p P (π.comp R.subtype) Z' ∧ IsNonabelianModulo (π.comp R.subtype) ⊤ Z' ∧ (primeSetResidualKernel {p} {1}).map j ≤ Z'.map R.subtype
def CompleteAndProPQuotients : Prop := OpenImageReduction.ForallProSigmaExtensions fun p _ P K k Q E _ _ _ _ _ _ _ j π => ∀ Z Y, IsCompleteCurveKernel p P π Z → Y = Z ∨ Y = (primeSetResidualKernel {p} {1}).map j → ∃ (F G : Type) (_ : Group F) (_ : TopologicalSpace F)
  (_ : IsTopologicalGroup F) (_ : CompactSpace F) (_ : T2Space F) (_ : TotallyDisconnectedSpace F) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
  (_ : CompactSpace G) (_ : T2Space G) (_ : TotallyDisconnectedSpace G) (i : F →* G) (ρ : G →* (k ≃ₐ[K] k)) (m : E →* G) (q : Q →* F), IsProSigmaExtension p {p} i ρ ∧
    Continuous m ∧ Function.Surjective m ∧ ρ.comp m = π ∧ m.ker = Y ∧ IsCompleteCurveKernel p {p} ρ (Z.map m) ∧ Continuous q ∧ Function.Surjective q ∧ ∀ x, i (q x) = m (j x)
def CompleteCurveGroupType : Prop := OpenImageReduction.ForallProSigmaExtensions fun p _ P K _ Q _ _ _ _ _ _ _ _ _ π => P = {p} → IsSubPadic p K → ∀ Z, IsCompleteCurveKernel p P π Z → IsNonabelianModulo π ⊤ ⊥ →
  IsSurfaceOrFreeProSigma P Q ∧ (Z = ⊥ → ∃ (g : ℕ) (a b : Fin g → Q), SfS P a b)
def KX : Prop := OpenImageReduction.ForallProSigmaExtensions fun p _ P _ _ Q E _ _ _ _ _ _ _ j π => P = {p} → ∀ Z, IsCompleteCurveKernel p P π Z → (∃ U ∈ nhds (1 : E), ∀ x : (⊤ : Subgroup Q), j x ∈ Z → Kx p j π U ⊤ x) ∧
  (Z ≠ ⊥ → ∃ x : Q, x ≠ 1 ∧ ∀ (O : Subgroup Q) (h : x ∈ O), IsOpen (O : Set Q) → ∃ U ∈ nhds (1 : E), Kx p j π U O ⟨x, h⟩)
def CompleteCurveFinitelyGeneratedCase : Prop := OpenImageReduction.ForallProSigmaExtensions fun p _ P K k Q E _ _ _ _ _ _ _ j π => P = {p} → FinitelyGeneratedFields.IsFinitelyGeneratedField K → IsCompleteCurveKernel p P π ⊥ → IsNonabelianModulo π ⊤ ⊥ → ∀ (U : Set E) (x : (⊤ : Subgroup Q)),
  π '' U ∈ nhds (1 : k ≃ₐ[K] k) → Kx p j π U ⊤ x → ∀ l : Q →* Multiplicative ℤ_[p], Continuous l → l x = 1
def A0 : Prop := OpenImageReduction.ForallProSigmaExtensions fun p _ P K _ _ E _ _ _ _ _ _ _ _ π => P = {p} → FinitelyGeneratedFields.IsFinitelyGeneratedField K → IsCompleteCurveKernel p P π ⊥ → ∀ R n, HigherDimensionalSources.HasVarietySource π R n → IsNonabelianModulo π R ⊥ → IsOpen (R : Set E)
def NonabelianOnCompleteCurve : Prop := OpenImageReduction.ForallProSigmaExtensions fun p _ P K _ _ E _ _ _ _ _ _ _ _ π => FinitelyGeneratedFields.IsFinitelyGeneratedField K → ∀ Z, IsCompleteCurveKernel p P π Z → ∀ R n, HigherDimensionalSources.HasVarietySource π R n → IsNonabelianModulo π R Z → IsOpen (R : Set E)
def NP : Prop := OpenImageReduction.ForallProSigmaExtensions fun p _ P K _ Q _ _ _ _ _ _ _ _ _ π => P = {p} → FinitelyGeneratedFields.IsFinitelyGeneratedField K → ∀ (r : ℕ) (a : Fin r → Q), FeS P a → ¬ IsCurveSubfieldGroup π True ⊤ 1
end ProPGrothendieck.ProPGroupsOfCurves
