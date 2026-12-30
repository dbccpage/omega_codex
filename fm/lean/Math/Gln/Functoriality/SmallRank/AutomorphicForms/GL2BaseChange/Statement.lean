import Gln.Functoriality.SmallRank.AutomorphicForms.GL2BaseChange.Defs
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.Part04
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProducts.JordanChains
import Gln.Functoriality.SmallRank.Statements.CMFields.TensorSymmetricPowers
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ContDiff
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psi)
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsRationalFundamentalDomain μV μI inf ad adI lr iT)
section top
open AdelicSymplecticBasics (Pl)
variable {K : Type} [Field K] [NumberField K] {k : ℕ}
abbrev YL (v : Pl K) (k : ℕ) := Y (GLv (Fin k) v) (Fin k → Fv K v)
def lift {v : Pl K} (g : X (Fv K v) k → ℂ) (x : YL v k) : ℂ :=
  if x.2.1 ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k) then g (mk (x.1 * x.2.1⁻¹).val x.2.2.1 (x.2.1.val *ᵥ x.2.2.2)) else 0
def splitCentreAverage₂ (ν : Measure (ArchimedeanGL₃ K k)) (h h' : ArchimedeanGL₃ K k → ℂ) (κ : ℝ → ℂ) (g : ArchimedeanGL₃ K k) : ℂ :=
  (∫ r : ℝ, SimpleTraceFormula.cv ν h (SimpleTraceFormula.adj h') ((scA (aI r) : G K k).1 * g)) * κ (Real.log (adI g))
structure Top (K : Type) [Field K] [NumberField K] (k : ℕ) where
  S' : Finset (Pl K)
  F : ∀ v : Pl K, YL v k → ℂ
  lcc : ∀ v ∈ S', SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (F v)
  ν : Measure (ArchimedeanGL₃ K k)
  haar : ν.IsHaarMeasure
  h : Fin 6 → ArchimedeanGL₃ K k → ℂ
  sm : ∀ i, SimpleTraceFormula.SmI (h i)
  κ : Fin 2 → ℝ → ℂ
  κs : ∀ i, ContDiff ℝ ∞ (κ i) ∧ HasCompactSupport (κ i)
  P : Fin 2 → SchwartzMap (ArchimedeanRowVector K (Fin k)) ℂ
  v₂ : Pl K
  v₃ : Pl K
  m₂ : v₂ ∈ S'
  m₃ : v₃ ∈ S'
  t₂ : SimpleTraceFormula.SimpleSupercuspidalType v₂ k
  t₃ : SimpleTraceFormula.SimpleSupercuspidalType v₃ k
  e₂ : ∀ j ∈ t₂.J, ∀ a b x y, F v₂ (a * j, b, x, y) = conj (t₂.χ j) * F v₂ (a, b, x, y)
  e₃ : ∀ j ∈ t₃.J, ∀ a b x y, F v₃ (a, b * j, x, y) = conj (t₃.χ j) * F v₃ (a, b, x, y)
def Top.f (T : Top K k) (x : Y (G K k) (AdelicRowVector K (Fin k))) : ℂ :=
  splitCentreAverage₂ T.ν (SimpleTraceFormula.cv T.ν (T.h 4) (T.h 0)) (SimpleTraceFormula.cv T.ν (T.h 4) (T.h 1)) (T.κ 0) x.1.1 *
    splitCentreAverage₂ T.ν (SimpleTraceFormula.cv T.ν (T.h 5) (T.h 2)) (SimpleTraceFormula.cv T.ν (T.h 5) (T.h 3)) (T.κ 1) x.2.1.1 * T.P 0 (inf x.2.2.1) * T.P 1 (inf x.2.2.2) *
    (∏ v ∈ T.S', T.F v (cp v x.1.2, cp v x.2.1.2, cv v x.2.2.1, cv v x.2.2.2)) *
    if ∀ v ∉ T.S', cp v x.1.2 ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k) ∧ cp v x.2.1.2 ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k) ∧ ‖cv v x.2.2.1‖ ≤ 1 ∧ ‖cv v x.2.2.2‖ ≤ 1
    then 1 else 0
def SR (C : UnitaryIdeleCharacterPair K) (μ : Measure (G K k)) (R : G K k → AdelicRowVector K (Fin k) → AdelicRowVector K (Fin k) → ℂ) : ℂ := ∑' o : Orb K k,
  if h : (mt o.out.1).det ≠ 0 then rv1 C.χ₁ (D1 o.out.1) * rv1 C.χ₂ (D2 o.out.1) *
    ∫ x, R (x⁻¹ * rationalToAdelicGL₄ K _ (GeneralLinearGroup.mkOfDetNeZero _ h) * x) (RankinSelbergTheory.rv (rw o.out.1) ᵥ* adelicMatrixHom₂ x)
      (adelicMatrixHom₂ x⁻¹ *ᵥ RankinSelbergTheory.rv (cl o.out.1)) * C.mu x ∂μ else 0
def VectorPairFourier (R : G K k → AdelicRowVector K (Fin k) → AdelicRowVector K (Fin k) → ℂ) (g : G K k) (v' w' : AdelicRowVector K (Fin k)) : ℂ :=
  ∫ v, ∫ w, R g v w * χK K (v' ⬝ᵥ w + v ⬝ᵥ w') ∂μV K _ ∂μV K _
variable {v : Pl K}
def inverseTransposeLocal (g : GLv (Fin k) v) : GLv (Fin k) v := ⟨(g⁻¹).valᵀ, g.valᵀ, by
  rw [← transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, transpose_one],
  by rw [← transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, transpose_one]⟩
def IsFourfoldUnipotentEquivariant (b : Bool) (Δ : (GLv (Fin k) v × GLv (Fin k) v → ℂ) →ₗ[ℂ] ℂ) : Prop := ∀ φ, SimpleTraceFormula.IsLocallyConstantCompactSupport₂ φ → ∀ n₁ n₂ n₃ n₄ : GLv (Fin k) v,
  SymplecticTransfer.UniT n₁ → SymplecticTransfer.UniT n₂ → SymplecticTransfer.UniT n₃ → SymplecticTransfer.UniT n₄ → Δ (fun x => φ (n₁⁻¹ * x.1 * inverseTransposeLocal n₂, n₃⁻¹ * x.2 * inverseTransposeLocal n₄)) =
    RankinSelbergTheory.ψb b v (SymplecticTransfer.supA n₁.val + SymplecticTransfer.supA n₂.val - SymplecticTransfer.supA n₃.val - SymplecticTransfer.supA n₄.val) * Δ φ
def Mono (C : UnitaryIdeleCharacterPair K) (F : YL v k → ℂ) : Prop := ∃ r₀ : ℝ, ∀ b Δ, IsFourfoldUnipotentEquivariant b Δ → ∀ r ≠ r₀,
  (intN fun x : GLv (Fin k) v => intN fun y : GLv (Fin k) v => if ‖x.val.det‖ * ‖y.val.det‖ = r then
    (C.χ₁ (localIdeleEmbedding₂ v (GeneralLinearGroup.det x)) * C.χ₂ (localIdeleEmbedding₂ v (GeneralLinearGroup.det y)) : ℂ) *
      Δ fun a => F (x⁻¹ * a.1 * inverseTransposeLocal y, x⁻¹ * a.2 * inverseTransposeLocal y, eL _ k ᵥ* x.val, eL _ k ᵥ* y.val) else 0) = 0
def Fdv (F : YL v k → ℂ) (x : YL v k) : ℂ :=
  hat (psi v) (fun y => hat (psi v) (fun y' => F (x.1⁻¹, x.2.1⁻¹, y, y')) x.2.2.1) x.2.2.2
end top
def GeometricSide : Prop := ∃ 𝒰 : ∀ (K : Type) [Field K] [NumberField K] (C : UnitaryIdeleCharacterPair K) (v : AdelicSymplecticBasics.Pl K) (η : (Fv K v)ˣ →* ℂˣ) (k : ℕ),
    (X (Fv K v) k → ℂ) → Prop, ∀ (K : Type) [Field K] [NumberField K] (C : UnitaryIdeleCharacterPair K) (k : ℕ), 0 < k →
  (∀ v η, Ram η → ∃ g, 𝒰 K C v η k g ∧ IsRegularSplitEquivariant η g ∧ (∀ p, g p ≠ 0 → (mt p).det ≠ 0) ∧ ∃ O : Set (Fin k → Fv K v), IsOpen O ∧ O.Nonempty ∧
    ∀ l ∈ O, Function.Injective l ∧ ∃ r : Fin k → (Fv K v)ˣ, ∀ [MeasurableSpace (GLv (Fin k) v)] [BorelSpace (GLv (Fin k) v)]
      (μ : Measure (GLv (Fin k) v)), μ.IsHaarMeasure → ∃ c ≠ 0, ∀ a : Fin k → (Fv K v)ˣ,
        localOrbitalIntegral C μ g (mk (diagonal l) (fun i => a i) 1) = if ∀ i, ‖(a i).val‖ = ‖(r i).val‖ then c * ∏ i, (η (a i / r i) : ℂ) else 0) ∧
  (∀ v η g, 𝒰 K C v η k g → Mono C (lift g) ∧ Mono C.dual (Fdv (lift g))) ∧
  ∀ (T : Top K k) (S : Finset (AdelicSymplecticBasics.Pl K)) (η : ∀ v : AdelicSymplecticBasics.Pl K, (Fv K v)ˣ →* ℂˣ) (g : ∀ v : AdelicSymplecticBasics.Pl K, X (Fv K v) k → ℂ) (μ : Measure (G K k)) D, S.Nonempty → S ⊆ T.S' →
    (∀ v ∈ S, Ram (η v) ∧ 𝒰 K C v (η v) k (g v) ∧ T.F v = lift (g v)) → μ.IsHaarMeasure → IsRationalFundamentalDomain 0 μ D →
    (∀ j < k, VoronoiFormula C S j ∧ VoronoiFormula C.dual S j) → SumTOriginalVariables C μ D T.f = SumTOriginalVariables C.dual μ D (DualTestFunction T.f) →
    SR C μ (Red C μ T.f) = SR C μ (VectorPairFourier (Red C μ T.f))
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl supp)
structure Dat (k : Fld) [NumberField k] where
  π : CF k
  two : π.rk = 2
  uni : π.f.Unitary
  C : UnitaryIdeleCharacterPair k
  Sig : Finset (AutomorphicTensorProduct.Pl k)
  sph : ∀ v ∉ Sig, SphI {π} v ∧
    satI {π} v = {(C.χ₁ (localIdeleEmbedding₂ v (SymplecticTransfer.unif v)) : ℂ), (C.χ₂ (localIdeleEmbedding₂ v (SymplecticTransfer.unif v)) : ℂ)}
  st : ∀ v ∈ Sig, C.χ₁ (localIdeleEmbedding₂ v (SymplecticTransfer.unif v)) = C.χ₂ (localIdeleEmbedding₂ v (SymplecticTransfer.unif v)) ∧ ∃ z : ℂ, z.re = 0 ∧
    (SymplecticTransfer.qv v : ℂ) ^ (-z) = C.χ₁ (localIdeleEmbedding₂ v (SymplecticTransfer.unif v)) ∧ isobaricSupport {π} v = {ch (nu _ (z + 1 / 2)), ch (nu _ (z - 1 / 2))}
  l : Fin 2 → CP k → ℤ
  t : Fin 2 → CP k → ℝ
  par : ∀ w, π.f.parC w = {(l 0 w, (t 0 w * Complex.I : ℂ)), (l 1 w, (t 1 w * Complex.I : ℂ))}
  arch : ∀ x : CP k → ℂˣ, (C.χ₁ ((1, x), 1) : ℂ) = ∏ w, chC (l 0 w) (t 0 w * Complex.I) (x w) ∧
    (C.χ₂ ((1, x), 1) : ℂ) = ∏ w, chC (l 1 w) (t 1 w * Complex.I) (x w)
def DualDatumExists : Prop := ∀ (k : Fld) [NumberField k] (D : Dat k), ∃ D' : Dat k, D'.C = D.C.dual ∧ D'.Sig = D.Sig ∧ {D'.π} = dualI {D.π}
def SpectralSidesAgree₂ : Prop := TensorProductLocalParameters.ForallBaseFields fun k _ _ => ∀ (D : Dat k) (n : ℕ) (T : Top k n) (μ : Measure (G k n)) E, 2 ≤ n → D.Sig ⊆ T.S' →
  T.v₂ ∉ D.Sig → T.v₃ ∉ D.Sig → (∀ v ∈ D.Sig, Mono D.C (T.F v) ∧ Mono D.C.dual (Fdv (T.F v))) →
  (∃ u ∈ T.S', u ∉ D.Sig ∧ u ≠ T.v₂ ∧ u ≠ T.v₃ ∧ Mono D.C (T.F u) ∧ Mono D.C.dual (Fdv (T.F u))) → μ.IsHaarMeasure → IsRationalFundamentalDomain 0 μ E →
  SumTOriginalVariables D.C μ E T.f = SumTOriginalVariables D.C.dual μ E (DualTestFunction T.f)
def BaseChangeToSplittingField : Prop := TensorProductLocalParameters.ForallBaseFields fun k _ _ => ∀ (D : Dat k) (L : Fld) [NumberField L] (h : k ≤ L), (∀ v ∈ D.Sig, SplitIn h v) →
  ∃ A : Isob L, AutomorphicTensorProduct.Unit A ∧ rank A = 2 ∧ (∀ w, und h w ∉ D.Sig → SphI A w ∧ satI A w = (satI {D.π} (und h w)).map (· ^ fd h w)) ∧
    ∀ φ, isobaricInfinitesimalCharacter A φ = isobaricInfinitesimalCharacter {D.π} (φ.comp (incl h))
end CyclicBaseChange.E
