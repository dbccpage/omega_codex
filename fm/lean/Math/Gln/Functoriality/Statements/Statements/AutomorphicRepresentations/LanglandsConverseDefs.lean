import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.LanglandsConverse
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.CasimirStatements
import Gln.Functoriality.Statements.AutomorphicForms.CentralCharacter.ScalarSubquotient
import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.Defs
import Gln.Functoriality.Statements.Statements.LanglandsQuotients.GlobalBlocks
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison.V
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation (prods)
open RamanujanSelberg (GK GLFin ipK PairsWithCuspidal elementaryLieDerivative cj capelli)
open SymplecticTransfer (rt)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct φK)
open InducedModule (AdelicLevi AdelicLeviFunction adelicBlockDiagonal₂ slc finiteVectorTensor globalInducedModule)
open IsobaricSumTheory (adelicUnipotent ForallNumberFieldRank ForallNumberFieldBlockSizes)
open ScalarSubquotient (IsIrreducibleSubquotient Isom Line Comm Pres ActsLocallyFinitely Ops)
def IsIsomorphicIrreducibleSubquotient {M : Type} [AddCommGroup M] [Module ℂ M] (O : Set (M → M)) (W V W' V' : Submodule ℂ M) : Prop :=
  IsIrreducibleSubquotient O W' V' ∧ Isom O W V W' V'
def Alg : Prop := ∀ (M : Type) [AddCommGroup M] [Module ℂ M] (O : Set (M → M)) (W V : Submodule ℂ M), IsIrreducibleSubquotient O W V →
  IsIsomorphicIrreducibleSubquotient O W V W V ∧ (∀ W' V' W'' V'', IsIsomorphicIrreducibleSubquotient O W V W' V' → IsIsomorphicIrreducibleSubquotient O W' V' W'' V'' → IsIsomorphicIrreducibleSubquotient O W V W'' V'') ∧
  (∀ W' V', Line O V → Line O V' → IsIsomorphicIrreducibleSubquotient O W V W' V' → Isom O W' V' W V) ∧
  (∀ T : M →ₗ[ℂ] M, Line O V → (∀ A ∈ O, ∀ φ ∈ V, T (A φ) = A (T φ)) →
    IsIsomorphicIrreducibleSubquotient O W V (W.map T) (V.map T) ∨ IsIsomorphicIrreducibleSubquotient O W V (W ⊓ (V ⊓ LinearMap.ker T)) (V ⊓ LinearMap.ker T)) ∧
  (∀ (Z : Set (Module.End ℂ M)) (B : Submodule ℂ M), Comm O Z → Line O B → Pres Z B → ActsLocallyFinitely Z B → V ≤ B →
    ∃ W' V', IsIsomorphicIrreducibleSubquotient O W V W' V' ∧ V' ≤ B ∧ ∀ z ∈ Z, ∃ c : ℂ, ∀ ψ ∈ V', z ψ = c • ψ) ∧
  ∀ (ι : Type) (T : ι → M →ₗ[ℂ] M), Line O V → (∀ s, ∀ A ∈ O, ∀ φ ∈ V, T s (A φ) = A (T s φ)) →
    (∀ φ ∈ V, {s | T s φ ≠ 0}.Finite ∧ ((∀ s, T s φ = 0) → φ = 0)) → ∃ s W' V', IsIsomorphicIrreducibleSubquotient O W V W' V' ∧ V' ≤ V.map (T s)
section defs
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def Per {ι : Type} (F : (ι → AdeleRingProduct K) → ℂ) : Prop := Continuous F ∧ ∀ (a : ι → K) u, F ((fun i => φK K (a i)) + u) = F u
variable (K) in
structure Avg (ι : Type) where
  Z : Type
  [ms : MeasurableSpace Z]
  ν : Measure Z
  prob : IsProbabilityMeasure ν
  p : Z → ι → AdeleRingProduct K
  mp : @Measurable _ _ ms (borel _) p
  Q : Set (ι → AdeleRingProduct K)
  cpt : IsCompact Q
  mem : ∀ z, p z ∈ Q
  inv : ∀ F, Per F → ∀ b, ∫ z, F (p z + b) ∂ν = ∫ z, F (p z) ∂ν
def Avg.av {ι : Type} (M : Avg K ι) (F : (ι → AdeleRingProduct K) → ℂ) : ℂ := letI := M.ms; ∫ z, F (M.p z) ∂M.ν
def cterm {j : ℕ} (M : Avg K (RamanujanSelberg.Blk n j)) (f : Fa K n) (g : GK K n) : ℂ := M.av fun x => f (adelicUnipotent x * g)
def InC (c : Finset ℕ) (f : Fa K n) : Prop :=
  (∀ γ : GL (Fin n) K, (∀ j ∈ c, ∀ a b : Fin n, b.val < j → j ≤ a.val → γ.val a b = 0) → ∀ g, f (rationalToAdelicGL₄ K _ γ * g) = f g) ∧
  ∀ j ∈ c, ∀ (x : RamanujanSelberg.Blk n j → AdeleRingProduct K) g, f (adelicUnipotent x * g) = f g
def ZfS (φ : Fa K n) : Prop := ∃ U : Submodule ℂ (Fa K n), FiniteDimensional ℂ U ∧ φ ∈ U ∧ (∀ ψ ∈ U, Fin' ψ) ∧
  AtI fun _ _ j => ∀ u, ∀ ψ ∈ U, capelli j u ψ ∈ U
def AtJ (P : ∀ (𝕜 : Type) [RCLike 𝕜], (∀ n, GLFin n 𝕜 →* GK K n) → Prop) : Prop :=
  (∀ w, P ℝ fun _ => jR w) ∧ ∀ w, (P ℂ fun _ => jC w) ∧ P ℂ fun n => (jC w).comp (cj n)
variable (K n) in
def Sig : Submodule ℂ (Fa K n) := ⨆ π : Cusp K (Fin n), fin π
section fam
variable {Y : Type} (w : Y → Fa K n)
def IsCompactFiniteFamily : Prop := FiniteDimensional ℂ (Submodule.span ℂ {v : Y → Fa K n | ∃ k ∈ StandardMaximalCompactAdelic K n, v = fun y => rt k (w y)})
def IsCentreFiniteFamily : Prop := AtI fun _ _ j => ∃ U : Submodule ℂ (Y → Fa K n), FiniteDimensional ℂ U ∧ w ∈ U ∧
  (∀ v ∈ U, ∀ y, Fin' (v y)) ∧ ∀ u, ∀ v ∈ U, (fun y => capelli j u (v y)) ∈ U
def IsCasimirFiniteFamily : Prop := ∃ U : Submodule ℂ (Y → Fa K n), FiniteDimensional ℂ U ∧ w ∈ U ∧ (∀ v ∈ U, ∀ y, Fin' (v y)) ∧
  AtI fun _ _ j => ∀ v ∈ U, (fun y => ∑ a, ∑ b, elementaryLieDerivative j a b (elementaryLieDerivative j b a (v y))) ∈ U
end fam
variable {r : ℕ} {m : Fin r → ℕ}
def IsUnipotentRadicalInvariant₃ (f : Fa K (∑ i, m i)) : Prop := ∀ u, HasAdelicLeviComponent u (1 : AdelicLevi K m) → ∀ g, f (u * g) = f g
def IsLeviRationalInvariant₂ (f : Fa K (∑ i, m i)) : Prop := ∀ (γ : ∀ i, GL (Fin (m i)) K) g, f (adelicBlockDiagonal₂ (fun i => rationalToAdelicGL₄ K _ (γ i)) * g) = f g
def vr (Φ : AdelicLeviFunction K m) (i : Fin r) (y : AdelicLevi K m) : Fa K (m i) := fun h => Φ (Function.update y i h)
structure IsLeviCuspidalForm (f : Fa K (∑ i, m i)) : Prop where
  fn : Fin' f
  md : Mod f
  zf : ZfS f
  ni : IsUnipotentRadicalInvariant₃ f
  mi : IsLeviRationalInvariant₂ f
  cs : ∀ g i y, IsCuspidalFunction (vr (slc (rt g f)) i y)
def leviCentreLeftTranslation (z : Fin r → IdeleGroup₃ K) : Module.End ℂ (Fa K (∑ i, m i)) :=
  LinearMap.funLeft ℂ ℂ fun g => adelicBlockDiagonal₂ (fun i => (scA (z i) : GK K (m i))) * g
def blockCapelliOperator {𝕜 : Type} [RCLike 𝕜] (J : ∀ n, GLFin n 𝕜 →* GK K n) (i : Fin r) (u : ℂ) (Φ : AdelicLeviFunction K m) : AdelicLeviFunction K m :=
  fun y => capelli (J (m i)) u (vr Φ i y) (y i)
def slS (V : Submodule ℂ (Fa K (∑ i, m i))) (i : Fin r) : Submodule ℂ (Fa K (m i)) :=
  Submodule.span ℂ {φ | ∃ f ∈ V, ∃ y, φ = vr (slc f) i y}
variable (K m) in
def leviTensorSpace : Submodule ℂ (AdelicLeviFunction K m) := prods fun i => (Sig K (m i) : Set (Fa K (m i)))
def IsTensorOperator (p : ∀ i, Module.End ℂ (Fa K (m i))) (P : Module.End ℂ (AdelicLeviFunction K m)) : Prop :=
  ∀ φ : ∀ i, Fa K (m i), (∀ i, φ i ∈ Sig K (m i)) → P (fun y => ∏ i, φ i (y i)) = fun y => ∏ i, p i (φ i) (y i)
def IsAdmissibleSubquotient (W V : Submodule ℂ (Fa K n)) : Prop := ∀ (Y : Type) [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
  (τ : StandardMaximalCompactAdelic K n → Module.End ℂ Y), ∃ U : Submodule ℂ (Fa K n), FiniteDimensional ℂ U ∧
    ∀ T : Y →ₗ[ℂ] Fa K n, (∀ y, T y ∈ V ∧ ∀ k, T (τ k y) - rt k.1 (T y) ∈ W) → ∀ y, T y ∈ U ⊔ W
end defs
def Avs : Prop := ∀ (K : Type) [Field K] [NumberField K] (ι : Type) [Finite ι], Nonempty (Avg K ι) ∧
  ∀ (M M' : Avg K ι) F, Per F → M.av F = M'.av F
def CtA : Prop := ForallNumberFieldRank fun K _ _ n => (∀ j (M : Avg K (RamanujanSelberg.Blk n j)), ∃ C : Fa K n →ₗ[ℂ] Fa K n, ∀ f, Fin' f →
    C f = cterm M f ∧ Fin' (C f) ∧ (Mod f → Mod (C f)) ∧ ∀ A ∈ Ops K n, C (A f) = A (C f)) ∧
  ∀ (V : Submodule ℂ (Fa K n)), IsAdelicLieCompactSubmodule V → (∀ f ∈ V, Fin' f) → (∀ f ∈ V, IsCapelliFinite f → ZfS f) ∧ ∀ T : Fa K n →ₗ[ℂ] Fa K n,
    (∀ f, Fin' f → Fin' (T f) ∧ ∀ A ∈ Ops K n, T (A f) = A (T f)) → ∀ f ∈ V, ZfS f → ZfS (T f)
def CtB : Prop := Avs → ForallNumberFieldRank fun K _ _ n => ∀ (c : Finset ℕ) j (M : Avg K (RamanujanSelberg.Blk n j)) (f : Fa K n), Continuous f → InC c f →
  InC (insert j c) (cterm M f)
def CtC : Prop := Avs → ForallNumberFieldBlockSizes fun K _ _ r m => ∀ (c : Finset ℕ) (f : Fa K (∑ i, m i)), Continuous f → InC c f →
  (∀ j, 0 < j → j < ∑ i, m i → (j ∈ c ↔ ∃ i, j = ∑ l with l < i, m l)) →
  (∀ j, 0 < j → j < ∑ i, m i → j ∉ c → ∃ M : Avg K (RamanujanSelberg.Blk (∑ i, m i) j), cterm M f = 0) →
  IsUnipotentRadicalInvariant₃ f ∧ IsLeviRationalInvariant₂ f ∧ ∀ g i y, IsCuspidalFunction (vr (slc (rt g f)) i y)
def Desc : Prop := ForallNumberFieldRank fun K _ _ n => ∀ W V : Submodule ℂ (Fa K n), IsRep W V →
  ∃ (r : ℕ) (m : Fin r → ℕ) (h : n = ∑ i, m i) (W' V' : Submodule ℂ (Fa K (∑ i, m i))), (∀ i, 0 < m i) ∧
    IsIsomorphicIrreducibleSubquotient (Ops K _) (h ▸ W) (h ▸ V) W' V' ∧ ∀ f ∈ V', IsLeviCuspidalForm f
def Desc' : Prop := Alg → Avs → CtA → CtB → CtC → Desc
def LeviCentreFinitenessStatement : Prop := ForallNumberFieldBlockSizes fun K _ _ r m => ∀ f : Fa K (∑ i, m i), IsUnipotentRadicalInvariant₃ f → ZfS f → AtJ fun _ _ J =>
  ∃ R : Submodule ℂ (AdelicLeviFunction K m), FiniteDimensional ℂ R ∧ slc f ∈ R ∧ (∀ Φ ∈ R, ∃ φ, Fin' φ ∧ IsUnipotentRadicalInvariant₃ φ ∧ slc φ = Φ) ∧
    ∀ i u, ∀ Φ ∈ R, blockCapelliOperator J i u Φ ∈ R
def SlF : Prop := ForallNumberFieldBlockSizes fun K _ _ r m => ∀ (f : Fa K (∑ i, m i)) i, Fin' f → (∀ y, Fin' (vr (slc f) i y)) ∧
  IsCompactFiniteFamily (vr (slc f) i) ∧ (Mod f → IsLeviRationalInvariant₂ f → ∀ y, Pre (vr (slc f) i y))
def SlV : Prop := SlF → ForallNumberFieldBlockSizes fun K _ _ r m => ∀ V : Submodule ℂ (Fa K (∑ i, m i)), IsAdelicLieCompactSubmodule V → (∀ f ∈ V, IsLeviCuspidalForm f) →
  (∀ z, ∃ c : ℂ, ∀ f ∈ V, leviCentreLeftTranslation z f = c • f) → ∀ i, IsAdelicLieCompactSubmodule (slS V i) ∧ (∀ φ ∈ slS V i, Pre φ ∧ IsCuspidalFunction φ) ∧
    (slS V i ≠ ⊥ → ∃ om, HasHeckeCentralCharacter (slS V i) om)
def LeviCentreOrbitFinite : Prop := ForallNumberFieldBlockSizes fun K _ _ r m => ∀ f : Fa K (∑ i, m i), IsUnipotentRadicalInvariant₃ f → IsLeviRationalInvariant₂ f → ZfS f →
  FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun z => leviCentreLeftTranslation z f))
def LeviCentreOrbitFiniteReduction : Prop := LeviCentreFinitenessStatement → SlF → LeviCentreOrbitFinite
def Cen2 : Prop := ForallNumberFieldBlockSizes fun K _ _ r m => ∀ W V : Submodule ℂ (Fa K (∑ i, m i)), IsIrreducibleAdelicSubquotient W V → (∀ f ∈ V, IsLeviCuspidalForm f) →
  ∃ W' V', IsIsomorphicIrreducibleSubquotient (Ops K _) W V W' V' ∧ (∀ f ∈ V', IsLeviCuspidalForm f) ∧ ∀ z, ∃ c : ℂ, ∀ f ∈ V', leviCentreLeftTranslation z f = c • f
def Cen2' : Prop := Alg → SlF → LeviCentreOrbitFinite → Cen2
def TwistedFamilyCasimirFinite : Prop := All fun K _ _ n => ∀ (Y : Type) (w : Y → Fa K n), IsCentreFiniteFamily w → ∀ x : ℝ,
  IsCasimirFiniteFamily fun y => mulFn (fun g => (abI (adelicDet g) : ℂ) ^ (x : ℂ)) (w y)
def UniB : Prop := All fun K _ _ n => ∀ (V : Submodule ℂ (Fa K n)) μ D, IsPeterssonData μ D → IsAdelicLieCompactSubmodule V → (∀ φ ∈ V, IsModerateCuspFunction φ ∧ Fin' φ) → HasUnitaryCentralCharacter V →
  ∀ (Y : Type) (w : Y → Fa K n), (∀ y, w y ∈ V) → IsCompactFiniteFamily w → IsCasimirFiniteFamily w →
    {π : Cusp K (Fin n) | ∃ y, PairsWithCuspidal (w y) π μ D ∧ ∃ ψ ∈ π.fin, ipK μ D (w y) ψ ≠ 0}.Finite
def CuspidalFamilyFiniteness : Prop := All fun K _ _ n => ∀ (V : Submodule ℂ (Fa K n)) om, IsAdelicLieCompactSubmodule V → (∀ φ ∈ V, Pre φ ∧ IsCuspidalFunction φ) → HasHeckeCentralCharacter V om →
  ∀ (Y : Type) (w : Y → Fa K n), (∀ y, w y ∈ V) → IsCompactFiniteFamily w → IsCentreFiniteFamily w →
    ∃ U ≤ Sig K n, FiniteDimensional ℂ U ∧ ∀ y, w y ∈ U
def HC' : Prop := TwistedFamilyCasimirFinite → UniB → CuspidalFamilyFiniteness
def Prj : Prop := All fun K _ _ n => IsAdelicLieCompactSubmodule (Sig K n) ∧ (∀ φ ∈ Sig K n, Fin' φ) ∧ ∃ p : Cusp K (Fin n) → Module.End ℂ (Fa K n), ∀ π,
  Eqv (Sig K n) (p π) ∧ (∀ φ ∈ Sig K n, p π φ ∈ fin π) ∧ (∀ φ ∈ fin π, p π φ = φ) ∧ ∀ π', π' ≠ π → ∀ φ ∈ fin π', p π φ = 0
def TensorOperatorExistence : Prop := ForallNumberFieldBlockSizes fun K _ _ r m => (∀ p : ∀ i, Module.End ℂ (Fa K (m i)), ∃ P, IsTensorOperator p P) ∧
  ∀ (p : ∀ i, Cusp K (Fin (m i)) → Module.End ℂ (Fa K (m i))) (P : (∀ i, Cusp K (Fin (m i))) → Module.End ℂ (AdelicLeviFunction K m)),
    (∀ i π, (∀ φ ∈ fin π, p i π φ = φ) ∧ ∀ π', π' ≠ π → ∀ φ ∈ fin π', p i π φ = 0) → (∀ π, IsTensorOperator (fun i => p i (π i)) (P π)) →
    ∀ Φ ∈ leviTensorSpace K m, {π | P π Φ ≠ 0}.Finite ∧ ((∀ π, P π Φ = 0) → Φ = 0)
def Frob : Prop := Prj → IsobaricSumTheory.ForallCuspidalData fun K _ _ r m π => ∀ (V : Submodule ℂ (Fa K (∑ i, m i))) (p : ∀ i, Module.End ℂ (Fa K (m i))) P,
  IsAdelicLieCompactSubmodule V → (∀ f ∈ V, Fin' f ∧ IsUnipotentRadicalInvariant₃ f ∧ slc f ∈ leviTensorSpace K m) →
  (∀ i, Eqv (Sig K (m i)) (p i) ∧ ∀ φ ∈ Sig K (m i), p i φ ∈ fin (π i)) → IsTensorOperator p P →
  ∃ T : Fa K (∑ i, m i) →ₗ[ℂ] Fa K (∑ i, m i), Eqv V T ∧ ∀ f ∈ V, InIndI π (T f) ∧ slc (T f) = P (slc f)
def LanglandsConverseStatement : Prop := ForallNumberFieldRank fun K _ _ n => ∀ W V : Submodule ℂ (Fa K n), IsRep W V →
  ∃ (r : ℕ) (m : Fin r → ℕ) (h : n = ∑ i, m i) (π : ∀ i, Cusp K (Fin (m i))) (V₀ V₁ : Submodule ℂ (Fa K (∑ i, m i))),
    (∀ i, 0 < m i) ∧ IsIrreducibleAdelicSubquotient V₀ V₁ ∧ (∀ f ∈ V₁, InIndI π f) ∧ IsAdelicSubquotientIso V₀ V₁ (h ▸ W) (h ▸ V) ∧ IsAdelicSubquotientIso (h ▸ W) (h ▸ V) V₀ V₁
def Conv' : Prop := Alg → Desc → LeviCentreFinitenessStatement → SlF → SlV → Cen2 → CuspidalFamilyFiniteness → Prj → TensorOperatorExistence → Frob → LanglandsConverseStatement
def AdmA : Prop := InducedModuleAdmissible → IsobaricSumTheory.ForallCuspidalData fun K _ _ r m π => ∀ V₀ V₁ W V : Submodule ℂ (Fa K (∑ i, m i)), IsIrreducibleAdelicSubquotient V₀ V₁ →
  (∀ f ∈ V₁, InIndI π f) → IsIrreducibleAdelicSubquotient W V → (∀ f ∈ V, Fin' f) → IsAdelicSubquotientIso V₀ V₁ W V → IsAdelicSubquotientIso W V V₀ V₁ → IsAdmissibleSubquotient W V
def Trs : Prop := LanglandsConverseStatement → AutomorphicRepresentation.LanglandsConv ∧ (AdmA → InducedModuleAdmissible → AutomorphicRepresentation.Admissibility)
end AutomorphicRepComparison.V
