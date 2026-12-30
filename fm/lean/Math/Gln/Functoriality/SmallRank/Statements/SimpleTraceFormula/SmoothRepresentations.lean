import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.QuotientIntegrals
import Gln.Functoriality.SmallRank.AutomorphicForms.GeneralLinearGroups.GlobalStatements
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.HarrisTaylorStatement
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryComparison.HighestWeightVectors
import Gln.Functoriality.SmallRank.TraceFormula.ConjugationCharts.DeterminantBaseChange
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
section
open scoped Topology ENNReal ComplexConjugate Classical
open MeasureTheory Filter Matrix
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula
section gen
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
def IsLocallyConstantCompactSupport₂ (f : G → ℂ) : Prop := IsLocallyConstant f ∧ HasCompactSupport f
def IsOp (μ : Measure G) (ρ : Rp G) (f : G → ℂ) (A : Module.End ℂ ρ.Y) : Prop :=
  ∀ (l : ρ.Y →ₗ[ℂ] ℂ) y, l (A y) = ∫ g, f g * l (ρ.π g y) ∂μ
def opR (μ : Measure G) (ρ : Rp G) (f : G → ℂ) : Module.End ℂ ρ.Y := Classical.epsilon (IsOp μ ρ f)
def trR (μ : Measure G) (ρ : Rp G) (f : G → ℂ) : ℂ := finiteRankTrace₃ (opR μ ρ f)
def BiInv (K : Subgroup G) (f : G → ℂ) : Prop := ∀ k ∈ K, ∀ x, f (k * x) = f x ∧ f (x * k) = f x
def doubleCosetIndicator₄ (K : Subgroup G) (t : G) (x : G) : ℂ := if ∃ a ∈ K, ∃ b ∈ K, x = a * t * b then 1 else 0
end gen
def SmoothOperatorCalculus : Prop := ∀ (G : Type) [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] (μ : Measure G) [IsTwoSidedHaarMeasure μ],
  LocalHarmonicAnalysis.HasCompactOpenSubgroupBasis G → (∀ f : G → ℂ, IsLocallyConstantCompactSupport₂ f → ∃ K : Subgroup G, IsOpen (K : Set G) ∧ IsCompact (K : Set G) ∧ BiInv K f) ∧
  ∀ ρ : Rp G, SymplecticTransfer.Smooth ρ.π → (∀ f, IsLocallyConstantCompactSupport₂ f → IsOp μ ρ f (opR μ ρ f)) ∧
  (∀ f A, IsLocallyConstantCompactSupport₂ f → IsOp μ ρ f A → A = opR μ ρ f) ∧
  (∀ f f' (c : ℂ), IsLocallyConstantCompactSupport₂ f → IsLocallyConstantCompactSupport₂ f' → opR μ ρ (c • f + f') = c • opR μ ρ f + opR μ ρ f' ∧
    IsLocallyConstantCompactSupport₂ (fun g => ∫ y, f y * f' (y⁻¹ * g) ∂μ) ∧
    opR μ ρ (fun g => ∫ y, f y * f' (y⁻¹ * g) ∂μ) = opR μ ρ f * opR μ ρ f') ∧
  (∀ f g, IsLocallyConstantCompactSupport₂ f → opR μ ρ (fun x => f (g⁻¹ * x)) = ρ.π g * opR μ ρ f ∧ opR μ ρ (fun x => f (x * g⁻¹)) = opR μ ρ f * ρ.π g) ∧
  (∀ ρ' : Rp G, AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ' → ∀ f, IsLocallyConstantCompactSupport₂ f → trR μ ρ f = trR μ ρ' f) ∧
  (SymplecticTransfer.Admis ρ.π → (∀ f, IsLocallyConstantCompactSupport₂ f → FiniteDimensional ℂ (LinearMap.range (opR μ ρ f))) ∧
    (∀ f f' (c : ℂ), IsLocallyConstantCompactSupport₂ f → IsLocallyConstantCompactSupport₂ f' → trR μ ρ (c • f + f') = c * trR μ ρ f + trR μ ρ f') ∧
    ∀ K : Subgroup G, IsOpen (K : Set G) → IsCompact (K : Set G) → trR μ ρ (doubleCosetIndicator₄ K 1) =
      μ.real K * Module.finrank ℂ (Representation.invariants (ρ.π.comp K.subtype)))
def SmoothRepFamilyProperty : Prop := ∀ (G : Type) [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] (μ : Measure G) [IsTwoSidedHaarMeasure μ],
  LocalHarmonicAnalysis.HasCompactOpenSubgroupBasis G → ∀ (ι : Type) [Fintype ι] (ρ : ι → Rp G) (c : ι → ℂ), (∀ k, (ρ k).Good ∧ SymplecticTransfer.Admis (ρ k).π) →
  (∀ k k', AutomorphicRepresentationsGL.IsIsomorphicRep (ρ k) (ρ k') → k = k') → (∀ f, IsLocallyConstantCompactSupport₂ f → ∑ k, c k * trR μ (ρ k) f = 0) → c = 0
def TraceClassFactorisation : Prop := ∀ (H G₁ G : Type) [Group H] [TopologicalSpace H] [MeasurableSpace H] [LG H] [Group G₁]
  [TopologicalSpace G₁] [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] (μ : Measure G) [IsTwoSidedHaarMeasure μ]
  (j₁ : G₁ →* H) (j : G →* H) (f : LocalHarmonicAnalysis.Gen2 j₁ j), LocalHarmonicAnalysis.HasCompactOpenSubgroupBasis G → ∀ (π : LocalHarmonicAnalysis.UnitaryContinuousRep H) (V : Submodule ℂ π.E), π.IrrSub V →
  ∀ (ρ : Rp G) (φ : ρ.Y →ₗ[ℂ] π.E), ρ.Good → SymplecticTransfer.Admis ρ.π → φ ≠ 0 → (∀ y, φ y ∈ V) →
  (∀ g y, φ (ρ.π g y) = π.ρ (j g) (φ y)) →
  (∀ (ρ' : Rp G) (φ' : ρ'.Y →ₗ[ℂ] π.E), ρ'.Good → φ' ≠ 0 → (∀ y, φ' y ∈ V) →
    (∀ g y, φ' (ρ'.π g y) = π.ρ (j g) (φ' y)) → AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ') ∧
  (∀ h, IsLocallyConstantCompactSupport₂ h → (opR μ ρ h = 0 ↔ ∀ v ∈ V, Op (π.comp j f.c2) μ h v = 0)) ∧
  ∀ (K : Subgroup G), IsOpen (K : Set G) → IsCompact (K : Set G) → ∀ (B : π.E →L[ℂ] π.E) b, HasTr B b →
  (∀ v, B v ∈ V) → (∀ h, IsLocallyConstantCompactSupport₂ h → BiInv K h → Commute B (Op (π.comp j f.c2) μ h)) →
  ∃ c : ℂ, ∀ h, IsLocallyConstantCompactSupport₂ h → BiInv K h → HasTr (B * Op (π.comp j f.c2) μ h) (c * trR μ ρ h)
section loc
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}
abbrev MaximalUnipotentRadical (v : Pl F) (c : Fin n) : Subgroup (GLv (Fin n) v) := SymplecticTransfer.unipotentRadicalGL (fun a => if a ≤ c then 1 else 0) (Fv F v)
def CuspLoc (f : GLv (Fin n) v → ℂ) : Prop := ∀ c : Fin n, (∃ b, c < b) → ∀ [MeasurableSpace (MaximalUnipotentRadical v c)]
  [BorelSpace (MaximalUnipotentRadical v c)] (ν : Measure (MaximalUnipotentRadical v c)), ν.IsHaarMeasure → ∀ x y, ∫ u, f (x * u.1 * y) ∂ν = 0
def Ell (g : GLv (Fin n) v) : Prop := Irreducible g.val.charpoly
structure SimpleSupercuspidalType (v : Pl F) (n : ℕ) where
  J : Subgroup (GLv (Fin n) v)
  χ : GLv (Fin n) v → ℂ
  g : GLv (Fin n) v
  op : IsOpen (J : Set (GLv (Fin n) v))
  cpt : IsCompact (J : Set (GLv (Fin n) v))
  mul : ∀ a ∈ J, ∀ b ∈ J, χ (a * b) = χ a * χ b
  one : ∀ᶠ a in 𝓝 1, χ a = 1
  le : J ≤ SymplecticTransfer.IntegralGLSubgroup v (Fin n)
  cen : ∀ u : (Fv F v)ˣ, ‖u.val‖ = 1 → GeneralLinearGroup.scalar _ u ∈ J
  nrm : ∀ a, (g⁻¹ * a * g ∈ J ↔ a ∈ J) ∧ (a ∈ J → χ (g⁻¹ * a * g) = χ a)
  det : ‖g.val.det‖ = (SymplecticTransfer.qv v)⁻¹
  pow : ∃ z, g ^ n = GeneralLinearGroup.scalar _ z
  cusp : ∀ c : Fin n, (∃ b, c < b) → ∀ x, ∃ u ∈ MaximalUnipotentRadical v c, x * u * x⁻¹ ∈ J ∧ χ (x * u * x⁻¹) ≠ 1
  ell : ∀ k : ℤ, IsCoprime k n → ∀ a ∈ J, Ell (g ^ k * a)
  int : ∀ x, (∀ a ∈ J, x * a * x⁻¹ ∈ J → χ (x * a * x⁻¹) = χ a) → ∃ k : ℤ, (g ^ k)⁻¹ * x ∈ J
def SimpleSupercuspidalType.In (t : SimpleSupercuspidalType v n) (ρ : Rp (GLv (Fin n) v)) (l : ℂ) : Prop :=
  ∃ y : ρ.Y, y ≠ 0 ∧ (∀ a ∈ t.J, ρ.π a y = t.χ a • y) ∧ ρ.π t.g y = l • y
def SimpleSupercuspidalType.f (t : SimpleSupercuspidalType v n) (k : ℤ) (x : GLv (Fin n) v) : ℂ :=
  if (t.g ^ k)⁻¹ * x ∈ t.J then conj (t.χ ((t.g ^ k)⁻¹ * x)) else 0
def IsUnlinkedParameter (q : ℝ) (α : Fin n → ℂ) : Prop := ∀ i j, α i ≠ q * α j
end loc
def Loc (P : ∀ (F : Type) [Field F] [NumberField F] (v : Pl F) (n : ℕ) [MeasurableSpace (GLv (Fin n) v)]
    [LG (GLv (Fin n) v)] (μ : Measure (GLv (Fin n) v)) [IsTwoSidedHaarMeasure μ], Prop) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : Pl F) (n : ℕ) [MeasurableSpace (GLv (Fin n) v)]
    [LG (GLv (Fin n) v)] (μ : Measure (GLv (Fin n) v)) [IsTwoSidedHaarMeasure μ], 0 < n → P F v n μ
def SimpleSupercuspidalProperties : Prop := Loc fun _ _ _ v n _ _ μ _ => Nonempty (SimpleSupercuspidalType v n) ∧ ∀ t : SimpleSupercuspidalType v n,
  (∀ l : ℂ, l ≠ 0 → ∃ ρ : Rp (GLv (Fin n) v), ρ.Good ∧ t.In ρ l ∧ (‖l‖ = 1 → LocalHarmonicAnalysis.IsUnitarizableSmooth ρ.π)) ∧
  (∀ k, IsLocallyConstantCompactSupport₂ (t.f k) ∧ CuspLoc (t.f k) ∧
    ∀ k' x, ∫ y, t.f k y * t.f k' (y⁻¹ * x) ∂μ = μ.real t.J * t.f (k + k') x) ∧
  ∀ ρ : Rp (GLv (Fin n) v), ρ.Good → ((∃ l, t.In ρ l) ∨ ∀ k, opR μ ρ (t.f k) = 0) ∧ ∀ l, t.In ρ l → l ≠ 0 ∧ AutomorphicRepresentationsGL.SC ρ ∧
    (∀ l', t.In ρ l' → l' = l) ∧ (∀ k, trR μ ρ (t.f k) = μ.real t.J * l ^ k) ∧
    (∀ k, opR μ ρ (t.f k) = l ^ k • opR μ ρ (t.f 0)) ∧
    ∀ ρ' : Rp (GLv (Fin n) v), ρ'.Good → t.In ρ' l → AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ'
def IwahoriDoubleCosetTrace : Prop := Loc fun _ _ _ v n _ _ μ _ => ∀ ρ : Rp (GLv (Fin n) v), ρ.Good → ∃ M : Multiset (Fin n → ℂ),
  (∀ α ∈ M, ∃ z : Fin n → ℂ, (∀ i, α i = (SymplecticTransfer.qv v : ℂ) ^ (-z i)) ∧
    AutomorphicComparison.IsSubquotientRep (AutomorphicComparison.ParabolicInducedSpace (AutomorphicRepresentationsGL.borel n) (fun _ => AutomorphicRepresentationsGL.triv _) z) ρ) ∧
  M.card = Module.finrank ℂ (Representation.invariants (ρ.π.comp (AutomorphicRepresentationsGL.Iw v n).subtype)) ∧
  (∀ a : Fin n → ℤ, StrictAnti a → trR μ ρ (doubleCosetIndicator₄ (AutomorphicRepresentationsGL.Iw v n) (SymplecticTransfer.tμ n v a)) = μ.real (AutomorphicRepresentationsGL.Iw v n) *
    (SymplecticTransfer.qv v : ℂ) ^ (∑ i, AutomorphicRepresentationsGL.rhoB n i * a i) * (M.map fun α => ∏ i, α i ^ a i).sum) ∧
  (∀ α, AutomorphicRepresentationsGL.HeckeM ρ α → IsUnlinkedParameter (SymplecticTransfer.qv v) α → M = Finset.univ.val.map fun w : Equiv.Perm (Fin n) => α ∘ w) ∧
  ∀ α ∈ M, IsUnlinkedParameter (SymplecticTransfer.qv v) α → AutomorphicRepresentationsGL.HeckeM ρ α
def IwahoriBruhatDecomposition : Prop := ∀ (F : Type) [Field F] [NumberField F] (v : Pl F) (n : ℕ) (ϖ : (Fv F v)ˣ), ‖ϖ.val‖ = (SymplecticTransfer.qv v)⁻¹ →
  IsOpen (AutomorphicRepresentationsGL.Iw v n : Set (GLv (Fin n) v)) ∧ IsCompact (AutomorphicRepresentationsGL.Iw v n : Set (GLv (Fin n) v)) ∧
  (∀ g, g ∈ AutomorphicRepresentationsGL.Iw v n ↔ g ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n) ∧ ∀ a b, b < a → ‖g.val a b‖ < 1) ∧
  ∀ x : GLv (Fin n) v, ∃ a ∈ AutomorphicRepresentationsGL.Iw v n, ∃ b ∈ AutomorphicRepresentationsGL.Iw v n, ∃ (w : Equiv.Perm (Fin n)) (m : Fin n → ℤ),
    (a * x * b).val = of fun i j => if i = w j then (ϖ ^ m j).val else 0
def WeylConeCharacterIndependence : Prop := ∀ (T : Type) [Fintype T] (n : ℕ) (s : Finset (T → Fin n → ℂ)) (c : (T → Fin n → ℂ) → ℂ),
  (∀ α ∈ s, ∀ u i, α u i ≠ 0) → (∀ a : T → Fin n → ℤ, (∀ u, StrictAnti (a u)) →
    ∑ α ∈ s, c α * ∏ u, ∏ i, α u i ^ a u i = 0) → ∀ α ∈ s, c α = 0
end SimpleTraceFormula
end
end
section
open scoped NumberField TensorProduct Topology ENNReal ComplexConjugate Classical
open MeasureTheory Filter Matrix Polynomial
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open DefiniteUnitaryGroup (HasChar Match IsPrd reducedNorm₂ IsUnramifiedTwist LocalAlgebraAt Spl)
open WeilDeligneTheory (Mat)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula
section loc
variable {F : Type} [Field F] [NumberField F]
def UniformizerFundamentalDomain (v : Pl F) (A : Type) [Ring A] [Algebra (Fv F v) A] : Set Aˣ := {x |
  (SymplecticTransfer.qv v ^ Module.finrank (Fv F v) A)⁻¹ < ‖Algebra.norm (Fv F v) x.val‖ ∧ ‖Algebra.norm (Fv F v) x.val‖ ≤ 1}
def OrbitalIntegralModUniformizer (v : Pl F) {A : Type} [Ring A] [Algebra (Fv F v) A] [MeasurableSpace Aˣ] (μ : Measure Aˣ) (f : Aˣ → ℂ)
    (g : Aˣ) : ℂ := ∫ x in UniformizerFundamentalDomain v A, f (x⁻¹ * g * x) ∂μ
variable {v : Pl F} {n : ℕ}
abbrev GLUniformizerDomain (v : Pl F) (n : ℕ) : Set (GLv (Fin n) v) := UniformizerFundamentalDomain v (Matrix (Fin n) (Fin n) (Fv F v))
def chr {G : Type} [Group G] [TopologicalSpace G] (ρ : Rp G) (g : G) : ℂ := Classical.epsilon (HasChar ρ g)
abbrev ElementCentralizer {G : Type} [Group G] (g : G) : Subgroup G := Subgroup.centralizer {g}
def Van [MeasurableSpace (GLv (Fin n) v)] (μ : Measure (GLv (Fin n) v)) (f : GLv (Fin n) v → ℂ) : Prop :=
  ∀ g : GLv (Fin n) v, g.val.charpoly.Separable → ¬ Ell g → ∀ ν : Measure (ElementCentralizer g), ν.IsHaarMeasure →
    TwistedOrbitalIntegral₂ (ElementCentralizer g).subtype ν μ id g f = 0
def fW (ρ : Rp (GLv (Fin n) v)) (l : ρ.Y →ₗ[ℂ] ℂ) (y : ρ.Y) (g : GLv (Fin n) v) : ℂ :=
  if g ∈ GLUniformizerDomain v n then l (ρ.π g⁻¹ y) else 0
def IsSmoothFunctional₂ {G : Type} [Group G] [TopologicalSpace G] (ρ : Rp G) (l : ρ.Y →ₗ[ℂ] ℂ) : Prop :=
  ∀ᶠ g in 𝓝 (1 : G), ∀ y, l (ρ.π g y) = l y
def UniformizerActsBy (ρ : Rp (GLv (Fin n) v)) (z : ℂ) : Prop := ρ.π (GeneralLinearGroup.scalar _ (SymplecticTransfer.unif v)) = z • 1
variable {D : Type} [Ring D] [Algebra (Fv F v) D] [Module.Free (Fv F v) D] [Module.Finite (Fv F v) D]
def IsEllipticRegularDivision (v : Pl F) (n : ℕ) {D : Type} [Ring D] [Algebra (Fv F v) D] (g : Dˣ) : Prop :=
  (minpoly (Fv F v) g.val).natDegree = n
def AreMatchingFunctions [MeasurableSpace (GLv (Fin n) v)] [MeasurableSpace Dˣ] (μ : Measure (GLv (Fin n) v)) (μ' : Measure Dˣ)
    (f : GLv (Fin n) v → ℂ) (f' : Dˣ → ℂ) : Prop := Van μ f ∧ ∀ g g', Match g g' → OrbitalIntegralModUniformizer v μ f g = OrbitalIntegralModUniformizer v μ' f' g'
def JLs (θ : Dˣ → ℂ) (σ : Rp (GLv (Fin n) v)) : Prop := ∃ a : ℂ, ‖a‖ = 1 ∧ ∀ g g', Match g g' → HasChar σ g (a * θ g')
def IsIrreducibleSmoothDivisionRep [TopologicalSpace D] {d : ℕ} (r : Dˣ →* Mat d ℂ) : Prop := IsOpen {g | r g = 1} ∧ WeilDeligneTheory.Irred r
def IsReducedNormCharacter (v : Pl F) (n : ℕ) {D : Type} [Ring D] [Algebra (Fv F v) D] [Module.Free (Fv F v) D]
    [Module.Finite (Fv F v) D] (θ : Dˣ → ℂ) : Prop := ∃ χ : (Fv F v)ˣ →* ℂˣ, Continuous χ ∧
  ∀ (g : Dˣ) (z : (Fv F v)ˣ), z.val = reducedNorm₂ n (Fv F v) g.val → θ g = χ z
end loc
def ConjugationProperFinitePlace : Prop := ∀ (F : Type) [Field F] [NumberField F] (v : Pl F) (n : ℕ), 0 < n →
  (∀ g : GLv (Fin n) v, g.val.charpoly.Separable → IsTwistedConjProperMod (ElementCentralizer g).subtype id g ∧ (∀ a ∈ ElementCentralizer g, ∀ b ∈ ElementCentralizer g, a * b = b * a) ∧
    (∀ a : GLv (Fin n) v, a ∈ ElementCentralizer g ↔ a.val ∈ Algebra.adjoin (Fv F v) {g.val}) ∧
    ∀ g' : GLv (Fin n) v, g'.val.charpoly = g.val.charpoly → IsConj g g') ∧
  IsOpen {g : GLv (Fin n) v | Ell g} ∧ (∀ g : GLv (Fin n) v, Ell g → g.val.charpoly.Separable) ∧
  (∀ Q Q' : Set (GLv (Fin n) v), IsCompact Q → IsCompact Q' → (∀ g ∈ Q, Ell g) → ∃ C, IsCompact C ∧
    ∀ x ∈ GLUniformizerDomain v n, ∀ g ∈ Q, x⁻¹ * g * x ∈ Q' → x ∈ C) ∧ IsClopen (GLUniformizerDomain v n) ∧
  ∀ x : GLv (Fin n) v, ∃! k : ℤ, GeneralLinearGroup.scalar _ (SymplecticTransfer.unif v) ^ k * x ∈ GLUniformizerDomain v n
def SupercuspidalCoefficients : Prop := Loc fun _ _ _ v n _ _ μ _ => (∀ f : GLv (Fin n) v → ℂ, IsLocallyConstantCompactSupport₂ f → CuspLoc f → Van μ f) ∧
  ∀ ρ : Rp (GLv (Fin n) v), AutomorphicRepresentationsGL.SC ρ → (∃ z, z ≠ 0 ∧ UniformizerActsBy ρ z) ∧ (∃ l y, IsSmoothFunctional₂ ρ l ∧ l y = 1) ∧
  (∀ g, Ell g → HasChar ρ g (chr ρ g) ∧ (∀ c, HasChar ρ g c → c = chr ρ g) ∧ ∀ᶠ g' in 𝓝 g, chr ρ g' = chr ρ g) ∧
  (∀ f, IsLocallyConstantCompactSupport₂ f → (∀ g ∈ tsupport f, Ell g) → trR μ ρ f = ∫ g, f g * chr ρ g ∂μ) ∧
  ∃ e : ℂ, e ≠ 0 ∧ ∀ l y, IsSmoothFunctional₂ ρ l → IsLocallyConstantCompactSupport₂ (fW ρ l y) ∧ CuspLoc (fW ρ l y) ∧
    (∀ y', opR μ ρ (fW ρ l y) y' = (e * l y') • y) ∧ trR μ ρ (fW ρ l y) = e * l y ∧
    (∀ g, Ell g → OrbitalIntegralModUniformizer v μ (fW ρ l y) g = if g ∈ GLUniformizerDomain v n then e * l y * chr ρ g⁻¹ else 0) ∧
    ∀ ρ' : Rp (GLv (Fin n) v), ρ'.Good → opR μ ρ' (fW ρ l y) ≠ 0 →
      IsUnramifiedTwist ρ' ρ ∧ ∀ z, UniformizerActsBy ρ z → UniformizerActsBy ρ' z → AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ'
def ForAllLocalDivisionAlgebras (P : ∀ (F : Type) [Field F] [NumberField F] (v : Pl F) (n : ℕ) (D : Type) [Ring D] [Algebra (Fv F v) D]
    [FiniteDimensional (Fv F v) D] [TopologicalSpace D] [IsModuleTopology (Fv F v) D], Prop) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : Pl F) (n : ℕ) (D : Type) [Ring D] [Algebra (Fv F v) D]
    [FiniteDimensional (Fv F v) D] [TopologicalSpace D] [IsModuleTopology (Fv F v) D], 0 < n →
    (∀ x : D, x ≠ 0 → IsUnit x) → Algebra.IsCentral (Fv F v) D → Module.finrank (Fv F v) D = n ^ 2 → P F v n D
def DivisionAlgebraUnitsProperties : Prop := ForAllLocalDivisionAlgebras fun F _ _ v n D _ _ _ _ _ => IsTopologicalGroup Dˣ ∧ LocallyCompactSpace Dˣ ∧ T2Space Dˣ ∧
  SecondCountableTopology Dˣ ∧ LocalHarmonicAnalysis.HasCompactOpenSubgroupBasis Dˣ ∧ IsCompact (UniformizerFundamentalDomain v D) ∧ IsOpen (UniformizerFundamentalDomain v D) ∧
  (∀ x : Dˣ, ∃! k : ℤ, Units.map (algebraMap (Fv F v) D).toMonoidHom (SymplecticTransfer.unif v) ^ k * x ∈ UniformizerFundamentalDomain v D) ∧
  (∀ x : D, ∃ q, IsPrd n (Fv F v) x q) ∧ (∀ x : D, reducedNorm₂ n (Fv F v) x ^ n = Algebra.norm (Fv F v) x) ∧
  IsOpen {g : Dˣ | IsEllipticRegularDivision v n g} ∧ Dense {g : Dˣ | IsEllipticRegularDivision v n g} ∧
  (∀ (g : GLv (Fin n) v) (g' : Dˣ), Match g g' ↔ IsEllipticRegularDivision v n g' ∧ g.val.charpoly = minpoly (Fv F v) g'.val) ∧
  (∀ (g : GLv (Fin n) v) (g' : Dˣ), Match g g' → Ell g ∧ Match g⁻¹ g'⁻¹ ∧ (g ∈ GLUniformizerDomain v n ↔ g' ∈ UniformizerFundamentalDomain v D) ∧
    g.val.det = reducedNorm₂ n (Fv F v) g'.val ∧ ∀ g'', Match g g'' → IsConj g' g'') ∧
  (∀ g' : Dˣ, IsEllipticRegularDivision v n g' → ∃ g : GLv (Fin n) v, Match g g') ∧
  ∀ (ι : Type) [Fintype ι] (d : ι → ℕ) (r : ∀ k, Dˣ →* Mat (d k) ℂ) (c : ι → ℂ), (∀ k, IsIrreducibleSmoothDivisionRep (r k)) →
    (∀ k k', (∀ g, (r k g).trace = (r k' g).trace) → k = k') →
    (∀ g, IsEllipticRegularDivision v n g → ∑ k, c k * (r k g).trace = 0) → c = 0
def EllipticElementsEmbed : Prop := ForAllLocalDivisionAlgebras fun _ _ _ v n D _ _ _ _ _ => ∀ g : GLv (Fin n) v, Ell g → ∃ g' : Dˣ, Match g g'
def MatchingFunctionsIntegralEq : Prop := ForAllLocalDivisionAlgebras fun _ _ _ v n D _ _ _ _ _ => ∀ [MeasurableSpace (GLv (Fin n) v)] [LG (GLv (Fin n) v)]
  (μ : Measure (GLv (Fin n) v)) [IsTwoSidedHaarMeasure μ] [MeasurableSpace Dˣ] [LG Dˣ] (μ' : Measure Dˣ) [IsTwoSidedHaarMeasure μ'],
  (∀ g g', Match g g' → ∀ V ∈ 𝓝 g, ∀ V' ∈ 𝓝 g', ∃ (f : GLv (Fin n) v → ℂ) (f' : Dˣ → ℂ), IsLocallyConstantCompactSupport₂ f ∧ IsLocallyConstantCompactSupport₂ f' ∧
    (∀ x ∈ tsupport f, x ∈ V ∧ Ell x) ∧ (∀ x ∈ tsupport f', x ∈ V' ∧ IsEllipticRegularDivision v n x) ∧ AreMatchingFunctions μ μ' f f' ∧
    ∫ x, f x ∂μ = 1 ∧ ∫ x, f' x ∂μ' = 1) ∧
  ∀ (f : GLv (Fin n) v → ℂ) (f' : Dˣ → ℂ), IsLocallyConstantCompactSupport₂ f → IsLocallyConstantCompactSupport₂ f' → AreMatchingFunctions μ μ' f f' → ∫ x, f x ∂μ = ∫ x, f' x ∂μ'
def AlbertBrauerHasseNoether : Prop := ∀ (E : Type) [Field E] [NumberField E] [NumberField.IsTotallyComplex E] (n : ℕ) (B : Type)
  [DivisionRing B] [Algebra E B] [FiniteDimensional E B], 0 < n → Algebra.IsCentral E B →
  Module.finrank E B = n ^ 2 → ∀ P : E[X], P.Monic → Irreducible P → P.natDegree = n →
  (∀ w : Pl E, Nonempty (Spl B n w) ∨ ∃ x : LocalAlgebraAt B w, minpoly (Fv E w) x = P.map (algebraMap E _)) →
  ∃ b : B, minpoly E b = P
def GlobalDivisionAlgebraExists : Prop := ForAllLocalDivisionAlgebras fun F _ _ v n D _ _ _ _ _ => 1 < n → ∃ (E : CharactersWithLocalConditions.Fld) (_ : NumberField E)
  (_ : NumberField.IsTotallyComplex E) (B : Type) (_ : DivisionRing B) (_ : Algebra E B) (_ : FiniteDimensional E B)
  (w₁ w₂ : Pl E) (e : Fv F v ≃+* Fv E w₁) (e' : D ≃+* LocalAlgebraAt B w₁), Algebra.IsCentral E B ∧ Module.finrank E B = n ^ 2 ∧
  w₁ ≠ w₂ ∧ (∀ x, ‖e x‖ = ‖x‖) ∧ SymplecticTransfer.qv w₁ = SymplecticTransfer.qv v ∧ (∀ a, e' (algebraMap _ _ a) = algebraMap _ _ (e a)) ∧
  (∀ x : LocalAlgebraAt B w₂, x ≠ 0 → IsUnit x) ∧ ∀ w, w ≠ w₁ → w ≠ w₂ → Nonempty (Spl B n w)
def LocalJacquetLanglandsTransfer : Prop := ForAllLocalDivisionAlgebras fun _ _ _ v n D _ _ _ _ _ => ∀ σ : Rp (GLv (Fin n) v), AutomorphicRepresentationsGL.SC σ →
  ∃ (d : ℕ) (r : Dˣ →* Mat d ℂ), IsIrreducibleSmoothDivisionRep r ∧ JLs (fun g => (r g).trace) σ ∧ (1 < n → ¬ IsReducedNormCharacter v n fun g => (r g).trace) ∧
    (∀ σ' : Rp (GLv (Fin n) v), AutomorphicRepresentationsGL.SC σ' → JLs (fun g => (r g).trace) σ' → AutomorphicRepresentationsGL.IsIsomorphicRep σ σ') ∧
    ∀ (d' : ℕ) (r' : Dˣ →* Mat d' ℂ), IsIrreducibleSmoothDivisionRep r' → JLs (fun g => (r' g).trace) σ → ∀ g, (r' g).trace = (r g).trace
end SimpleTraceFormula
end
end
section
noncomputable section
namespace SimpleTraceFormula
theorem cone : WeylConeCharacterIndependence := fun T _ n s c h0 h => by
  classical
  let M : AddSubmonoid (T → Fin n → ℤ) := ⟨⟨{a | ∀ u, Antitone (a u)}, fun a b u => (a u).add (b u)⟩, fun _ => antitone_const⟩
  let χ : s → Multiplicative M →* ℂ := fun α => ⟨⟨fun a => ∏ u, ∏ i, α.1 u i ^ a.toAdd.1 u i, by simp⟩, fun a b => by
    simp [zpow_add₀ (h0 _ α.2 _ _), Finset.prod_mul_distrib]⟩
  let a0 : T → Fin n → ℤ := fun _ i => -2 * (i : ℤ)
  have s0 : ∀ u, StrictAnti (a0 u) := fun u a b e => by simp only [a0]; omega
  let b0 : Multiplicative M := .ofAdd ⟨a0, fun u => (s0 u).antitone⟩
  have nz : ∀ α a, χ α a ≠ 0 := fun α a => Finset.prod_ne_zero_iff.2 fun u _ => Finset.prod_ne_zero_iff.2 fun i _ =>
    zpow_ne_zero _ (h0 _ α.2 u i)
  have inj : Function.Injective χ := fun α β e => Subtype.ext (funext₂ fun u i => by
    let b1 : Multiplicative M := .ofAdd ⟨a0 + Pi.single u (Pi.single i 1), fun u' a b l => by
      rcases l.eq_or_lt with rfl | l
      · rfl
      · by_cases e : u' = u
        · subst e; simp only [a0, Pi.add_apply, Pi.single_eq_same, Pi.single_apply]; split_ifs <;> omega
        · simp only [a0, Pi.add_apply, Pi.single_eq_of_ne e, Pi.zero_apply]; omega⟩
    have k : ∀ γ, χ γ b1 = χ γ b0 * γ.1 u i := fun γ => by
      show ∏ u', ∏ i', γ.1 u' i' ^ (a0 u' i' + (Pi.single u (Pi.single i 1) : T → Fin n → ℤ) u' i') = _
      simp only [zpow_add₀ (h0 _ γ.2 _ _), Finset.prod_mul_distrib]
      congr 1
      rw [Finset.prod_eq_single u (fun b _ e => by simp [Pi.single_eq_of_ne e]) (by simp),
        Finset.prod_eq_single i (fun b _ e => by simp [Pi.single_eq_of_ne e]) (by simp)]; simp
    have := k α
    rw [e, k] at this
    exact (mul_left_cancel₀ (nz β b0) this).symm)
  have li := Fintype.linearIndependent_iff.1 ((linearIndependent_monoidHom (Multiplicative M) ℂ).comp χ inj)
    (fun α => c α * χ α b0) (funext fun a => by
      have := h (a0 + a.toAdd.1) fun u => (s0 u).add_antitone (a.toAdd.2 u)
      rw [← Finset.sum_coe_sort] at this
      simp only [Finset.sum_apply, Pi.smul_apply, Function.comp, smul_eq_mul, mul_assoc, ← map_mul]
      exact this)
  exact fun α hα => (mul_eq_zero.1 (li ⟨α, hα⟩)).resolve_right (nz _ _)
end SimpleTraceFormula
end
end
section
open scoped Topology Classical Pointwise
open Filter Matrix Polynomial
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
noncomputable section
namespace SimpleTraceFormula.SupercuspidalOrbitalVanishing
theorem norm_mat {K : Type} [Field K] {n : ℕ} (x : Matrix (Fin n) (Fin n) K) : Algebra.norm K x = x.det ^ n := by
  let e : Matrix (Fin n) (Fin n) K ≃ₗ[K] (Fin n → Fin n → K) := transposeLinearEquiv _ _ K K
  rw [Algebra.norm_apply, ← LinearMap.det_conj _ e]
  have := LinearMap.det_pi (R := K) (fun _ : Fin n => toLin' x)
  simp only [LinearMap.det_toLin', Finset.prod_const, Finset.card_fin] at this
  rw [← this]; congr 1
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}
theorem det_ne (g : GLv (Fin n) v) : g.val.det ≠ 0 := ((isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero
def vd (g : GLv (Fin n) v) : ℤ := -(SymplecticTransfer.exists_norm_zpow (det_ne g)).choose
theorem norm_det_eq_zpow_detValuation (g : GLv (Fin n) v) : ‖g.val.det‖ = SymplecticTransfer.qv v ^ (-vd g) := by
  rw [vd, neg_neg]; exact (SymplecticTransfer.exists_norm_zpow (det_ne g)).choose_spec
theorem detValuation_eq_iff {g : GLv (Fin n) v} {k : ℤ} : vd g = k ↔ ‖g.val.det‖ = SymplecticTransfer.qv v ^ (-k) := by
  rw [norm_det_eq_zpow_detValuation, zpow_right_inj₀ (SymplecticTransfer.residueCard_pos₃ v) (SymplecticTransfer.one_lt_residueCard₇ v).ne', neg_inj]
theorem detValuation_mul (g h : GLv (Fin n) v) : vd (g * h) = vd g + vd h := detValuation_eq_iff.2 (by
  rw [Units.val_mul, det_mul, norm_mul, norm_det_eq_zpow_detValuation, norm_det_eq_zpow_detValuation, ← zpow_add₀ (SymplecticTransfer.residueCard_pos₃ v).ne', neg_add])
def vdMonoidHom : GLv (Fin n) v →* Multiplicative ℤ := MonoidHom.mk' (fun g => .ofAdd (vd g)) fun g h => by rw [detValuation_mul]; rfl
theorem detValuation_inv (g : GLv (Fin n) v) : vd g⁻¹ = -vd g := congrArg Multiplicative.toAdd (vdMonoidHom.map_inv g)
abbrev z0 (v : Pl F) (n : ℕ) : GLv (Fin n) v := GeneralLinearGroup.scalar _ (SymplecticTransfer.unif v)
theorem z0_val (k : ℤ) : (z0 v n ^ k).val = (SymplecticTransfer.unif v ^ k).val • (1 : Matrix _ _ _) := by
  rw [← map_zpow]; exact (smul_one_eq_diagonal _).symm
theorem z0_comm (k : ℤ) (x : GLv (Fin n) v) : z0 v n ^ k * x = x * z0 v n ^ k := Units.ext (by
  rw [Units.val_mul, Units.val_mul, z0_val]; simp)
theorem vd_z0_zpow (k : ℤ) : vd (z0 v n ^ k) = k * n := detValuation_eq_iff.2 (by
  rw [z0_val, det_smul, det_one, mul_one, norm_pow, SymplecticTransfer.norm_unif_zpow, ← zpow_natCast, ← _root_.zpow_mul]; simp)
theorem isLocallyConstant_detValuation : IsLocallyConstant (vd : GLv (Fin n) v → ℤ) := IsLocallyConstant.iff_isOpen_fiber.2 fun k => by
  have : vd ⁻¹' {k} = (fun g : GLv (Fin n) v => g.val.det) ⁻¹' Metric.sphere 0 (SymplecticTransfer.qv v ^ (-k)) := by
    ext; simp [detValuation_eq_iff]
  rw [this]
  exact (IsUltrametricDist.isOpen_sphere _ (zpow_pos (SymplecticTransfer.residueCard_pos₃ v) _).ne').preimage
    Units.continuous_val.matrix_det
theorem mem_glUniformizerDomain_iff (hn : 0 < n) {g : GLv (Fin n) v} : g ∈ GLUniformizerDomain v n ↔ 0 ≤ vd g ∧ vd g < n := by
  have hq := SymplecticTransfer.one_lt_residueCard₇ v
  simp only [GLUniformizerDomain, UniformizerFundamentalDomain, Set.mem_ofPred_eq, norm_mat, norm_pow, norm_det_eq_zpow_detValuation, Module.finrank_matrix, Fintype.card_fin,
    Module.finrank_self, mul_one]
  rw [← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_neg, zpow_lt_zpow_iff_right₀ hq,
    zpow_le_one_iff_right₀ hq]
  have : (0 : ℤ) < n := by exact_mod_cast hn
  push_cast
  constructor <;> rintro ⟨a, b⟩ <;> constructor <;> nlinarith
theorem isClopen_WG (hn : 0 < n) : IsClopen (GLUniformizerDomain v n) := by
  have : GLUniformizerDomain v n = vd ⁻¹' {k | 0 ≤ k ∧ k < n} := Set.ext fun _ => mem_glUniformizerDomain_iff hn
  rw [this]; exact ⟨⟨isLocallyConstant_detValuation _ᶜ⟩, isLocallyConstant_detValuation _⟩
theorem existsUnique_z0_zpow_mul_mem_WG (hn : 0 < n) (x : GLv (Fin n) v) : ∃! k : ℤ, z0 v n ^ k * x ∈ GLUniformizerDomain v n := by
  have : (0 : ℤ) < n := by exact_mod_cast hn
  simp only [mem_glUniformizerDomain_iff hn, detValuation_mul, vd_z0_zpow]
  have h1 := Int.emod_nonneg (vd x) this.ne'
  have h2 := Int.emod_lt_of_pos (vd x) this
  have h3 := Int.emod_add_mul_ediv (vd x) n
  refine ⟨-(vd x / n), ⟨by nlinarith, by nlinarith⟩, fun k ⟨a, b⟩ => ?_⟩
  apply le_antisymm <;> apply Int.le_of_lt_add_one <;> nlinarith
theorem cpt_val {S : Set (Matrix (Fin n) (Fin n) (Fv F v))} (h : IsCompact S) (h' : ∀ x ∈ S, x.det ≠ 0) :
    IsCompact {g : GLv (Fin n) v | g.val ∈ S} :=
  (Units.isEmbedding_val_mk' (f := Inv.inv) (fun x hx => (continuousAt_matrix_inv x (by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ ((isUnit_iff_isUnit_det _).1 hx).ne_zero)).continuousWithinAt)
    fun u => (coe_units_inv u).symm).isInducing.isCompact_preimage' h fun x hx =>
    (isUnit_iff_isUnit_det _).2 (h' x hx).isUnit
theorem cm_cont {X : Type} [TopologicalSpace X] {f : X → GLv (Fin n) v} {w : X → Fin n → Fv F v} (hf : Continuous f)
    (hw : Continuous w) : Continuous fun x => cm (f x).val (w x) :=
  continuous_matrix fun a _ => (continuous_apply a).comp
    (((Units.continuous_val.comp hf).pow _).matrix_mulVec hw)
def un (x : Matrix (Fin n) (Fin n) (Fv F v)) (h : x.det ≠ 0) : GLv (Fin n) v :=
  ((isUnit_iff_isUnit_det _).2 h.isUnit).unit
theorem unitOfDetNeZero_val_local (x : Matrix (Fin n) (Fin n) (Fv F v)) (h : x.det ≠ 0) : (un x h).val = x := IsUnit.unit_spec _
theorem mem_elementCentralizer_iff_adjoin_local (hn : 0 < n) {g : GLv (Fin n) v} (h : g.val.charpoly.Separable) (a) :
    a ∈ ElementCentralizer g ↔ a.val ∈ Algebra.adjoin (Fv F v) {g.val} := by
  rw [Subgroup.mem_centralizer_singleton_iff, Algebra.adjoin_singleton_eq_range_aeval]
  constructor
  · intro e
    obtain ⟨w, hw⟩ := ex_cyc hn h
    obtain ⟨p, hp⟩ := intertwiner_eq_aeval_mul_cyclicBasis hn hw (congrArg Units.val e) w
    exact ⟨p, (((isUnit_iff_isUnit_det _).2 hw.isUnit).mul_right_cancel hp).symm⟩
  · rintro ⟨p, hp⟩
    exact Units.ext (by rw [Units.val_mul, Units.val_mul, ← hp]; exact comm_aeval p)
theorem charpoly_conj_localGL (x g : GLv (Fin n) v) : (x⁻¹ * g * x).val.charpoly = g.val.charpoly := by
  simp
theorem isClosed_charpoly_eq_localGL : IsClosed {p : GLv (Fin n) v × GLv (Fin n) v | p.1.val.charpoly = p.2.val.charpoly} := by
  have c : ∀ t, Continuous fun g : GLv (Fin n) v => g.val.charpoly.eval t := fun t => by
    simp only [eval_charpoly]
    exact (continuous_const.sub Units.continuous_val).matrix_det
  have : {p : GLv (Fin n) v × GLv (Fin n) v | p.1.val.charpoly = p.2.val.charpoly} =
      ⋂ t, {p | p.1.val.charpoly.eval t = p.2.val.charpoly.eval t} := by
    ext p; simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun e t => by rw [e], Polynomial.funext⟩
  rw [this]
  exact isClosed_iInter fun t => isClosed_eq ((c t).comp continuous_fst) ((c t).comp continuous_snd)
theorem conj_mul (x g : GLv (Fin n) v) : x.val * (x⁻¹ * g * x).val = g.val * x.val := by
  rw [← Units.val_mul, ← Units.val_mul]; congr 1; group
theorem isTwistedConjProperMod_of_separable_local (hn : 0 < n) {g : GLv (Fin n) v} (h : g.val.charpoly.Separable) : IsTwistedConjProperMod (ElementCentralizer g).subtype id g := by
  intro Q hQ
  obtain ⟨w, hw⟩ := ex_cyc hn h
  refine (hQ.inter_right (isClosed_charpoly_eq_localGL.preimage (Continuous.prodMk_left g))).induction_on
    (p := fun S => CptMod (ElementCentralizer g).subtype {x | x⁻¹ * g * x ∈ S}) ⟨∅, isCompact_empty, fun _ h => h.elim⟩
    (fun s t st ⟨C, a, b⟩ => ⟨C, a, fun x hx => b x (st hx)⟩)
    (fun s t ⟨C, a, b⟩ ⟨C', a', b'⟩ => ⟨C ∪ C', a.union a', fun x hx => hx.elim
      (fun h => let ⟨t, q, h1, h2⟩ := b x h; ⟨t, q, .inl h1, h2⟩)
      (fun h => let ⟨t, q, h1, h2⟩ := b' x h; ⟨t, q, .inr h1, h2⟩)⟩) ?_ |>.imp
    fun C hC => ⟨hC.1, fun x hx => hC.2 x ⟨hx, charpoly_conj_localGL x g⟩⟩
  rintro y ⟨-, hy⟩
  obtain ⟨u, hu⟩ := ex_cyc hn (A := y.val) ((show y.val.charpoly = g.val.charpoly from hy) ▸ h)
  have cc := cm_cont (continuous_id (X := GLv (Fin n) v)) (continuous_const (y := u))
  obtain ⟨U, hU, h1, h2⟩ := local_compact_nhds ((isOpen_ne.preimage cc.matrix_det).mem_nhds hu)
  refine ⟨U, mem_nhdsWithin_of_mem_nhds hU, {un _ hw} * {g | g.val ∈ _}⁻¹,
    isCompact_singleton.mul (cpt_val (h2.image cc) (by rintro _ ⟨a, ha, rfl⟩; exact h1 ha)).inv, fun x hx => ?_⟩
  obtain ⟨p, hp⟩ := intertwiner_eq_aeval_mul_cyclicBasis hn hw (conj_mul x g) u
  refine ⟨⟨x * un _ (h1 hx) * (un _ hw)⁻¹, (mem_elementCentralizer_iff_adjoin_local hn h _).2 ?_⟩, un _ hw * (un _ (h1 hx))⁻¹,
    Set.mul_mem_mul rfl ⟨_, hx, by simp [unitOfDetNeZero_val_local]⟩, by simp⟩
  rw [Algebra.adjoin_singleton_eq_range_aeval]
  refine ⟨p, ?_⟩
  rw [Units.val_mul, Units.eq_mul_inv_iff_mul_eq, Units.val_mul, unitOfDetNeZero_val_local, unitOfDetNeZero_val_local]; exact hp.symm
theorem isConj (hn : 0 < n) {g g' : GLv (Fin n) v} (h : g.val.charpoly.Separable)
    (e : g'.val.charpoly = g.val.charpoly) : IsConj g g' := by
  obtain ⟨w, hw⟩ := ex_cyc hn h
  obtain ⟨w', hw'⟩ := ex_cyc hn (e ▸ h)
  have h1 := mul_cm_comp (A := g.val) (w := w) hn
  have h2 := mul_cm_comp (A := g'.val) (w := w') hn
  rw [e] at h2
  refine isConj_iff.2 ⟨un _ hw' * (un _ hw)⁻¹, ?_⟩
  have : (un _ hw)⁻¹ * g * un _ hw = (un _ hw')⁻¹ * g' * un _ hw' := Units.ext (by
    simp only [Units.val_mul, mul_assoc]
    rw [unitOfDetNeZero_val_local, unitOfDetNeZero_val_local, h1, h2]
    nth_rw 2 [← unitOfDetNeZero_val_local _ hw]; nth_rw 2 [← unitOfDetNeZero_val_local _ hw']
    rw [Units.inv_mul_cancel_left, Units.inv_mul_cancel_left])
  calc _ = un _ hw' * ((un _ hw)⁻¹ * g * un _ hw) * (un _ hw')⁻¹ := by group
    _ = _ := by rw [this]; group
theorem shell {w : Fin n → Fv F v} (hw : w ≠ 0) : ∃ (k : ℤ) (u : Fin n → Fv F v), ‖u‖ ∈ Set.Icc 1 (SymplecticTransfer.qv v) ∧
    w = (SymplecticTransfer.unif v ^ k).val • u := by
  obtain ⟨k, h1, h2⟩ := exists_mem_Ico_zpow (norm_pos_iff.2 hw) (SymplecticTransfer.one_lt_residueCard₇ v)
  have hq := zpow_pos (SymplecticTransfer.residueCard_pos₃ v) k
  refine ⟨-k, (SymplecticTransfer.unif v ^ k).val • w, ?_, by rw [smul_smul, ← Units.val_mul, ← _root_.zpow_add]; simp⟩
  rw [norm_smul, SymplecticTransfer.norm_unif_zpow, _root_.zpow_neg, inv_mul_eq_div]
  rw [zpow_add_one₀ (SymplecticTransfer.residueCard_pos₃ v).ne'] at h2
  exact ⟨(one_le_div hq).2 h1, (div_le_iff₀' hq).2 h2.le⟩
theorem shell_cpt : IsCompact {u : Fin n → Fv F v | ‖u‖ ∈ Set.Icc 1 (SymplecticTransfer.qv v)} :=
  (isCompact_closedBall 0 (SymplecticTransfer.qv v)).of_isClosed_subset (isClosed_Icc.preimage continuous_norm)
    fun u h => by simpa using h.2
theorem shell_ne {u : Fin n → Fv F v} (h : ‖u‖ ∈ Set.Icc 1 (SymplecticTransfer.qv v)) : u ≠ 0 := by
  rintro rfl; exact absurd h.1 (by simp)
theorem cm_smul (A : Matrix (Fin n) (Fin n) (Fv F v)) (c : Fv F v) (u) : cm A (c • u) = c • cm A u := by
  ext; simp [cm, mulVec_smul]
theorem ell_open (hn : 0 < n) : IsOpen {g : GLv (Fin n) v | Ell g} := by
  refine isOpen_iff_mem_nhds.2 fun g hg => ?_
  have := (shell_cpt (v := v) (n := n)).eventually_forall_of_forall_eventually (x₀ := g)
    (P := fun g u => (cm g.val u).det ≠ 0) fun u hu =>
    (isOpen_ne.preimage (cm_cont continuous_fst continuous_snd).matrix_det).mem_nhds ((irr_iff hn).1 hg u (shell_ne hu))
  filter_upwards [this] with g hg
  refine (irr_iff hn).2 fun w hw => ?_
  obtain ⟨k, u, hu, rfl⟩ := shell hw
  rw [cm_smul, det_smul]
  exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) (hg u hu)
theorem exists_isCompact_WG_inter_zpow_mul (hn : 0 < n) {C : Set (GLv (Fin n) v)} (hC : IsCompact C) : ∃ C', IsCompact C' ∧
    ∀ x ∈ GLUniformizerDomain v n, ∀ k : ℤ, ∀ y ∈ C, x = z0 v n ^ k * y → x ∈ C' := by
  have hf : ((fun y => (existsUnique_z0_zpow_mul_mem_WG hn y).choose) '' C).Finite := by
    refine ((isLocallyConstant_detValuation.comp fun m => -(m / n)).continuous.continuousOn |> hC.image_of_continuousOn).finite_of_discrete.subset ?_
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨y, hy, (existsUnique_z0_zpow_mul_mem_WG hn y).choose_spec.2 _ ?_⟩
    have : (0 : ℤ) < n := by exact_mod_cast hn
    have h1 := Int.emod_nonneg (vd y) this.ne'
    have h2 := Int.emod_lt_of_pos (vd y) this
    have h3 := Int.emod_add_mul_ediv (vd y) n
    simp only [mem_glUniformizerDomain_iff hn, detValuation_mul, vd_z0_zpow, Function.comp]
    constructor <;> nlinarith
  refine ⟨⋃ k ∈ _, (z0 v n ^ k * ·) '' C, hf.isCompact_biUnion fun k _ => hC.image (by fun_prop), ?_⟩
  rintro _ hx k y hy rfl
  exact Set.mem_biUnion ⟨y, hy, ((existsUnique_z0_zpow_mul_mem_WG hn y).choose_spec.2 _ hx).symm⟩ ⟨y, hy, rfl⟩
theorem exists_isCompact_conj_of_elliptic (hn : 0 < n) {Q Q' : Set (GLv (Fin n) v)} (hQ : IsCompact Q) (hQ' : IsCompact Q')
    (h : ∀ g ∈ Q, Ell g) : ∃ C, IsCompact C ∧ ∀ x ∈ GLUniformizerDomain v n, ∀ g ∈ Q, x⁻¹ * g * x ∈ Q' → x ∈ C := by
  have h4 : (fun _ => 1 : Fin n → Fv F v) ≠ 0 := fun e => one_ne_zero (congrFun e ⟨0, hn⟩)
  have c1 := cpt_val ((hQ.prod shell_cpt).image (cm_cont continuous_fst continuous_snd)) (by
    rintro _ ⟨a, ha, rfl⟩; exact (irr_iff hn).1 (h _ ha.1) _ (shell_ne ha.2))
  have c2 := cpt_val (((hQ.prod hQ').inter_right isClosed_charpoly_eq_localGL).image
    (cm_cont continuous_snd (continuous_const (y := fun _ => 1)))) (by
    rintro _ ⟨a, ha, rfl⟩
    exact (irr_iff hn).1 ((show a.1.val.charpoly = a.2.val.charpoly from ha.2) ▸ h _ ha.1.1) _ h4)
  obtain ⟨C, hC, h5⟩ := exists_isCompact_WG_inter_zpow_mul hn (c1.mul c2.inv)
  refine ⟨C, hC, fun x hx g hg hy => ?_⟩
  have h6 := (irr_iff hn).1 (show Irreducible (x⁻¹ * g * x).val.charpoly from (charpoly_conj_localGL x g).symm ▸ h g hg) _ h4
  obtain ⟨k, u, hu, e⟩ := shell (w := x.val *ᵥ fun _ => 1) fun e => h4 (by
    rw [← one_mulVec (fun _ => (1 : Fv F v)), ← x.inv_mul, ← mulVec_mulVec, e, mulVec_zero])
  have h7 := (irr_iff hn).1 (h g hg) _ (shell_ne hu)
  refine h5 x hx k (un _ h7 * (un _ h6)⁻¹) (Set.mul_mem_mul ⟨(g, u), ⟨hg, hu⟩, (unitOfDetNeZero_val_local _ _).symm⟩
    ⟨(g, x⁻¹ * g * x), ⟨⟨hg, hy⟩, (charpoly_conj_localGL x g).symm⟩, by simp [unitOfDetNeZero_val_local]⟩) ?_
  rw [← mul_assoc, eq_mul_inv_iff_mul_eq]
  refine Units.ext ?_
  rw [Units.val_mul, unitOfDetNeZero_val_local, mul_cm (conj_mul x g), e, cm_smul, Units.val_mul, z0_val, unitOfDetNeZero_val_local]; simp
theorem ell_inv (hn : 0 < n) {g : GLv (Fin n) v} (h : Ell g) : Ell g⁻¹ := irr_inv hn g.mul_inv h
theorem elementCentralizer_comm_local (hn : 0 < n) {g : GLv (Fin n) v} (h : g.val.charpoly.Separable) :
    ∀ a ∈ ElementCentralizer g, ∀ b ∈ ElementCentralizer g, a * b = b * a := fun a ha b hb => by
  rw [mem_elementCentralizer_iff_adjoin_local hn h, Algebra.adjoin_singleton_eq_range_aeval] at ha hb
  obtain ⟨p, hp⟩ := ha; obtain ⟨q, hq⟩ := hb
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_mul, ← hp, ← hq]
  simpa using congrArg (aeval g.val) (mul_comm p q)
end SimpleTraceFormula.SupercuspidalOrbitalVanishing
open SimpleTraceFormula.SupercuspidalOrbitalVanishing in
theorem SimpleTraceFormula.conjugationProperFinitePlace_holds : SimpleTraceFormula.ConjugationProperFinitePlace := fun _ _ _ _ _ hn => ⟨fun _ h => ⟨isTwistedConjProperMod_of_separable_local hn h, elementCentralizer_comm_local hn h, mem_elementCentralizer_iff_adjoin_local hn h,
  fun _ e => isConj hn h e⟩, ell_open hn, fun _ h => Irreducible.separable h,
  fun _ _ a b c => exists_isCompact_conj_of_elliptic hn a b c, isClopen_WG hn, existsUnique_z0_zpow_mul_mem_WG hn⟩
end
end
section
open scoped Topology Classical Pointwise
open Filter Matrix Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.ProperConjugation
open SimpleTraceFormula.SupercuspidalOrbitalVanishing
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [LocallyCompactSpace 𝕜] {n : ℕ}
theorem cpt_val {S : Set (Matrix (Fin n) (Fin n) 𝕜)} (h : IsCompact S) (h' : ∀ x ∈ S, x.det ≠ 0) :
    IsCompact {g : GL (Fin n) 𝕜 | g.val ∈ S} :=
  (Units.isEmbedding_val_mk' (f := Inv.inv) (fun x hx => (continuousAt_matrix_inv x (by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ ((isUnit_iff_isUnit_det _).1 hx).ne_zero)).continuousWithinAt)
    fun u => (coe_units_inv u).symm).isInducing.isCompact_preimage' h fun x hx =>
    (isUnit_iff_isUnit_det _).2 (h' x hx).isUnit
def un (x : Matrix (Fin n) (Fin n) 𝕜) (h : x.det ≠ 0) : GL (Fin n) 𝕜 :=
  ((isUnit_iff_isUnit_det _).2 h.isUnit).unit
theorem unitOfDetNeZero_val₂ (x : Matrix (Fin n) (Fin n) 𝕜) (h : x.det ≠ 0) : (un x h).val = x := IsUnit.unit_spec _
theorem mem_elementCentralizer_iff_adjoin (hn : 0 < n) {g : GL (Fin n) 𝕜} (h : g.val.charpoly.Separable) (a) :
    a ∈ ElementCentralizer g ↔ a.val ∈ Algebra.adjoin 𝕜 {g.val} := by
  rw [Subgroup.mem_centralizer_singleton_iff, Algebra.adjoin_singleton_eq_range_aeval]
  constructor
  · intro e
    obtain ⟨w, hw⟩ := ex_cyc hn h
    obtain ⟨p, hp⟩ := intertwiner_eq_aeval_mul_cyclicBasis hn hw (congrArg Units.val e) w
    exact ⟨p, (((isUnit_iff_isUnit_det _).2 hw.isUnit).mul_right_cancel hp).symm⟩
  · rintro ⟨p, hp⟩
    exact Units.ext (by rw [Units.val_mul, Units.val_mul, ← hp]; exact comm_aeval p)
theorem charpoly_conj_gl_field (x g : GL (Fin n) 𝕜) : (x⁻¹ * g * x).val.charpoly = g.val.charpoly := by
  simp
theorem isClosed_charpoly_eq_gl : IsClosed {p : GL (Fin n) 𝕜 × GL (Fin n) 𝕜 | p.1.val.charpoly = p.2.val.charpoly} := by
  have c : ∀ t, Continuous fun g : GL (Fin n) 𝕜 => g.val.charpoly.eval t := fun t => by
    simp only [eval_charpoly]
    exact (continuous_const.sub Units.continuous_val).matrix_det
  have : {p : GL (Fin n) 𝕜 × GL (Fin n) 𝕜 | p.1.val.charpoly = p.2.val.charpoly} =
      ⋂ t, {p | p.1.val.charpoly.eval t = p.2.val.charpoly.eval t} := by
    ext p; simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun e t => by rw [e], Polynomial.funext⟩
  rw [this]
  exact isClosed_iInter fun t => isClosed_eq ((c t).comp continuous_fst) ((c t).comp continuous_snd)
theorem conj_mul (x g : GL (Fin n) 𝕜) : x.val * (x⁻¹ * g * x).val = g.val * x.val := by
  rw [← Units.val_mul, ← Units.val_mul]; congr 1; group
theorem isTwistedConjProperMod_of_separable (hn : 0 < n) {g : GL (Fin n) 𝕜} (h : g.val.charpoly.Separable) : IsTwistedConjProperMod (ElementCentralizer g).subtype id g := by
  intro Q hQ
  obtain ⟨w, hw⟩ := ex_cyc hn h
  refine (hQ.inter_right (isClosed_charpoly_eq_gl.preimage (Continuous.prodMk_left g))).induction_on
    (p := fun S => CptMod (ElementCentralizer g).subtype {x | x⁻¹ * g * x ∈ S}) ⟨∅, isCompact_empty, fun _ h => h.elim⟩
    (fun s t st ⟨C, a, b⟩ => ⟨C, a, fun x hx => b x (st hx)⟩)
    (fun s t ⟨C, a, b⟩ ⟨C', a', b'⟩ => ⟨C ∪ C', a.union a', fun x hx => hx.elim
      (fun h => let ⟨t, q, h1, h2⟩ := b x h; ⟨t, q, .inl h1, h2⟩)
      (fun h => let ⟨t, q, h1, h2⟩ := b' x h; ⟨t, q, .inr h1, h2⟩)⟩) ?_ |>.imp
    fun C hC => ⟨hC.1, fun x hx => hC.2 x ⟨hx, charpoly_conj_gl_field x g⟩⟩
  rintro y ⟨-, hy⟩
  obtain ⟨u, hu⟩ := ex_cyc hn (A := y.val) ((show y.val.charpoly = g.val.charpoly from hy) ▸ h)
  have cc : Continuous fun x : Matrix (Fin n) (Fin n) 𝕜 => cm x u :=
    continuous_matrix fun a _ => (continuous_apply a).comp ((continuous_id.pow _).matrix_mulVec continuous_const)
  have : LocallyCompactSpace (Matrix (Fin n) (Fin n) 𝕜) := inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → 𝕜))
  obtain ⟨V, hV, h1, h2⟩ := local_compact_nhds ((isOpen_ne.preimage cc.matrix_det).mem_nhds hu)
  refine ⟨Units.val ⁻¹' V, mem_nhdsWithin_of_mem_nhds (Units.continuous_val.continuousAt.preimage_mem_nhds hV),
    {un _ hw} * {g | g.val ∈ (fun x => cm x u) '' V}⁻¹,
    isCompact_singleton.mul (cpt_val (h2.image cc) (by rintro _ ⟨a, ha, rfl⟩; exact h1 ha)).inv, fun x hx => ?_⟩
  obtain ⟨p, hp⟩ := intertwiner_eq_aeval_mul_cyclicBasis hn hw (conj_mul x g) u
  refine ⟨⟨x * un _ (h1 hx) * (un _ hw)⁻¹, (mem_elementCentralizer_iff_adjoin hn h _).2 ?_⟩, un _ hw * (un _ (h1 hx))⁻¹,
    Set.mul_mem_mul rfl ⟨_, hx, by simp [unitOfDetNeZero_val₂]⟩, by simp⟩
  rw [Algebra.adjoin_singleton_eq_range_aeval]
  refine ⟨p, ?_⟩
  rw [Units.val_mul, Units.eq_mul_inv_iff_mul_eq, Units.val_mul, unitOfDetNeZero_val₂, unitOfDetNeZero_val₂]; exact hp.symm
theorem isConj (hn : 0 < n) {g g' : GL (Fin n) 𝕜} (h : g.val.charpoly.Separable)
    (e : g'.val.charpoly = g.val.charpoly) : IsConj g g' := by
  obtain ⟨w, hw⟩ := ex_cyc hn h
  obtain ⟨w', hw'⟩ := ex_cyc hn (e ▸ h)
  have h1 := mul_cm_comp (A := g.val) (w := w) hn
  have h2 := mul_cm_comp (A := g'.val) (w := w') hn
  rw [e] at h2
  refine isConj_iff.2 ⟨un _ hw' * (un _ hw)⁻¹, ?_⟩
  have : (un _ hw)⁻¹ * g * un _ hw = (un _ hw')⁻¹ * g' * un _ hw' := Units.ext (by
    simp only [Units.val_mul, mul_assoc]
    rw [unitOfDetNeZero_val₂, unitOfDetNeZero_val₂, h1, h2]
    nth_rw 2 [← unitOfDetNeZero_val₂ _ hw]; nth_rw 2 [← unitOfDetNeZero_val₂ _ hw']
    rw [Units.inv_mul_cancel_left, Units.inv_mul_cancel_left])
  calc _ = un _ hw' * ((un _ hw)⁻¹ * g * un _ hw) * (un _ hw')⁻¹ := by group
    _ = _ := by rw [this]; group
theorem elementCentralizer_comm_of_separable (hn : 0 < n) {g : GL (Fin n) 𝕜} (h : g.val.charpoly.Separable) :
    ∀ a ∈ ElementCentralizer g, ∀ b ∈ ElementCentralizer g, a * b = b * a := fun a ha b hb => by
  rw [mem_elementCentralizer_iff_adjoin hn h, Algebra.adjoin_singleton_eq_range_aeval] at ha hb
  obtain ⟨p, hp⟩ := ha; obtain ⟨q, hq⟩ := hb
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_mul, ← hp, ← hq]
  simpa using congrArg (aeval g.val) (mul_comm p q)
end SimpleTraceFormula.ProperConjugation
end
end
