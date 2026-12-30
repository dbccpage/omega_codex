import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.AscentDescent
import Gln.Functoriality.SmallRank.Adeles.AlgebrasWithInvolution.MatrixFrames
import Gln.Functoriality.SmallRank.TraceFormula.MatrixLatticeDatum.ArchimedeanCoordinates
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.Basic
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula
section gen
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ} (A : Arc (E := E) 𝔅 N)
def RE (γ : 𝔅ˣ) : Prop := IsRegularSemisimpleUnit (E := E) N γ ∧ A.EllI γ
def UnitaryEllipticSum (μ : Measure (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅)) (χ : E[X] → ℂ) (f : FiniteAdelicUnits₃ E 𝔅 → ℂ) : ℂ := ∑ᶠ q : ConjClasses (UnitarySubgroupOfUnits 𝔅),
  if RE A q.out.1 then χ (minpoly E q.out.1.val) *
    discreteQuotientIntegral ((Subgroup.centralizer {q.out}).map rationalUnitaryInclusion) μ fun g => f (g⁻¹ * rationalUnitaryInclusion q.out * g).1 else 0
def TwistedEllipticSum (μ : Measure (FiniteAdelicUnits₃ E 𝔅)) (χ : E[X] → ℂ) (φ : FiniteAdelicUnits₃ E 𝔅 → ℂ) : ℂ := ∑ᶠ q : Quotient (twS 𝔅),
  if RE A (twistedNorm₂ q.out) then χ (minpoly E (twistedNorm₂ q.out).val) *
    discreteQuotientIntegral ((twC q.out).map rat) μ fun x => φ (star x * rat q.out * x) else 0
def GeoAt : Prop := EllipticOrbitsProperAt A → FinAt A → ∀ [LG A.ArchimedeanGLProduct] [LG A.ArchimedeanUnitaryProduct] [LG (FiniteAdelicUnits₃ E 𝔅)] [LG (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅)] (A' ι κ δ : Type) [NormedRing A']
  [NormedAlgebra ℝ A'] [FiniteDimensional ℝ A'] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] [Fintype δ] [DecidableEq δ],
  (∀ g (S : Sym A.ArchimedeanGLProduct A' ι κ) (w : S.CoefficientSystem δ) s₀ t, TwistedSetting A g S w s₀ t → ∀ φ : FiniteAdelicUnits₃ E 𝔅 → ℂ, IsLocallyConstantCompactSupport₂ φ →
    (∀ (b : 𝔅ˣ) x, φ (star x * rat b * x) ≠ 0 → IsRegularSemisimpleUnit (E := E) N (twistedNorm₂ b)) →
    ∃ (F : Finset A.ArchimedeanGLProduct) (V : Set A.ArchimedeanGLProduct), (∀ k ∈ F, k ∈ S.K ∧ ∀ i, (k i * k i).val.charpoly.Separable) ∧ IsOpen V ∧
      (S.K : Set A.ArchimedeanGLProduct) ⊆ V ∧ ∀ a : A.ArchimedeanGLProduct → ℂ, Continuous a → HasCompactSupport a → (∀ x ∉ V, a x = 0) →
      (∀ k ∈ F, ∫ x, a ((S.θ x)⁻¹ * k * x) ∂g.μG = ∏ i, t i (k i * k i)) →
      (∃ Q, IsCompact Q ∧ ∀ x, AutomorphicKernel g.Γ (g.tensorTestFunction₂ (fun x => a (s₀⁻¹ * x)) φ) (g.θ x) x ≠ 0 → ∃ γ ∈ g.Γ, ∃ y ∈ Q, x = γ * y) ∧
      ∫ x in g.D, AutomorphicKernel g.Γ (g.tensorTestFunction₂ (fun x => a (s₀⁻¹ * x)) φ) (g.θ x) x ∂g.μ = 2 * TwistedEllipticSum A g.μf (A.chi t) φ) ∧
  ∀ g (S : Sym A.ArchimedeanUnitaryProduct A' ι κ) (w : S.CoefficientSystem δ) t, UnitarySetting A g S w t → ∀ f : FiniteAdelicUnits₃ E 𝔅 → ℂ, IsLocallyConstantCompactSupport₂ (fun x : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅 => f x.1) →
    (∀ (b : UnitarySubgroupOfUnits 𝔅) (x : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅), f (x⁻¹ * rationalUnitaryInclusion b * x).1 ≠ 0 → IsRegularSemisimpleUnit (E := E) N b.1) →
    ∃ V, IsOpen V ∧ (S.K : Set A.ArchimedeanUnitaryProduct) ⊆ V ∧ ∀ Φ, EulerPoincareKernel S g.μG Φ → (∀ x ∉ V, Φ x = 0) →
      ∫ x in g.D, AutomorphicKernel g.Γ (g.tensorTestFunction₂ (fun x => w.φ Φ (1⁻¹ * x)) fun x => f x.1) (g.θ x) x ∂g.μ = UnitaryEllipticSum A g.μf (A.chi t) f
def Geo : Prop := EulerPoincareLefschetz → Soft → ForAllArchimedeanData fun _ _ _ _ _ _ _ _ _ _ _ A => GeoAt A
structure HermitianMatrixFrame where
  α : 𝔅 ≃ₐ[E] Matrix (Fin N) (Fin N) E
  D : GL (Fin N) E
  x₀ : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)
  e : FiniteAdelicUnits₃ E 𝔅 ≃ₜ* SimpleTraceFormula.GF E N
  gi : A.I → GL (Fin N) ℂ
  herm : D.valᴴ = D.val
  adj : ∀ b, α (star b) = (D⁻¹).val * (α b)ᴴ * D.val
  nrm : x₀.valᴴ * x₀.val = D.val.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E))
  e_val : ∀ x, (e x).val = x₀.val * MatrixLatticeDatum.BaseChangeMatrixAlgHom α (AutomorphicRepresentationsGL.FiniteAdeles₄ E) x.val * (x₀⁻¹).val
  e_star : ∀ x, e (star x) = star (e x)
  arc : ∀ i b, A.ψ i b = (gi i).val * (α b).map (A.φ i) * ((gi i)⁻¹).val
  sgn : ∀ i, (gi i).valᴴ * A.S i * (gi i).val = D.val.map (A.φ i)
structure AlgebraicWeight₂ where
  a : (E →+* ℂ) → Fin N → ℤ
  anti : ∀ τ, Antitone (a τ)
  cj : ∀ τ i, a (ComplexEmbedding.conjugate τ) i = -a τ i.rev
  d : A.I → ℕ
  ξ : ∀ i, GL (Fin N) ℂ →* WeilDeligneTheory.Mat (d i) ℂ
  hw : ∀ i, DefiniteUnitaryGroup.IsHighestWeightRep (a (A.φ i)) (ξ i)
variable {A}
def AlgebraicWeight₂.χ (l : AlgebraicWeight₂ A) : E[X] → ℂ := A.chi fun i g => (l.ξ i g).trace
def AlgebraicWeight₂.ρ (l : AlgebraicWeight₂ A) : UnitarySubgroupOfUnits 𝔅 →* Matrix (∀ i, Fin (l.d i)) (∀ i, Fin (l.d i)) ℂ :=
  DefiniteUnitaryGroup.piHom fun i => (l.ξ i).comp ((A.gl i).comp (UnitarySubgroupOfUnits 𝔅).subtype)
end gen
def ForallUnitaryMatrixModels (P : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (N : ℕ) (𝔅 : Type) [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
    [StarModule E 𝔅] [FiniteDimensional E 𝔅] (A : Arc (E := E) 𝔅 N), HermitianMatrixFrame A → Prop) : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (N : ℕ) (𝔅 : Type) [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
    [StarModule E 𝔅] [FiniteDimensional E 𝔅] (A : Arc (E := E) 𝔅 N) (q : HermitianMatrixFrame A), 0 < N → P E N 𝔅 A q
def EllipticOrbitProperness : Prop := SimpleTraceFormula.AdelicGroupProperties → Soft → ForallUnitaryMatrixModels fun _ _ _ _ _ _ _ _ _ _ _ A _ => EllipticOrbitsProperAt A ∧ FinAt A
section std
variable (E : Type) [Field E] [NumberField E] [IsCMField E] (N : ℕ)
abbrev StandardMatrixAlgebra : Type := Matrix (Fin N) (Fin N) E
def A0 (n : ℕ) : Arc (E := E) (StandardMatrixAlgebra E (n + 1)) (n + 1) where
  I := AutomorphicRepresentationsGL.CP E
  φ := AutomorphicRepresentationsGL.coE
  bij := ⟨fun _ _ h => Subtype.ext (by simpa [AutomorphicRepresentationsGL.coE] using h), fun w =>
    ⟨⟨w, IsTotallyComplex.isComplex w⟩, by simp [AutomorphicRepresentationsGL.coE]⟩⟩
  ψ i := (AutomorphicRepresentationsGL.coE i).mapMatrix
  scal i a := by ext j k; by_cases h : j = k <;> simp [Matrix.algebraMap_matrix_apply, h, Matrix.diagonal]
  sg _ _ := 1
  adj i b := by
    ext j k
    simp [IsCMField.complexEmbedding_complexConj, star]
    rfl
  central := inferInstance
  simple := inferInstance
  dim := by simp [Module.finrank_matrix, sq]
def TensorMatrixEquiv (R : Type) [CommRing R] [Algebra E R] : R ⊗[E] StandardMatrixAlgebra E N ≃ₐ[R] Matrix (Fin N) (Fin N) R :=
  AlgEquiv.ofRingEquiv (f := (matrixEquivTensor (Fin N) E R).symm.toRingEquiv) fun a => by
    show (matrixEquivTensor (Fin N) E R).symm (a ⊗ₜ 1) = _
    rw [matrixEquivTensor_apply_symm, Matrix.map_one _ (map_zero _) (map_one _), Algebra.algebraMap_eq_smul_one]
instance : IsModuleTopology (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (FiniteAdelicAlgebra E (StandardMatrixAlgebra E N)) := ⟨rfl⟩
def e0 : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E N) ≃ₜ* SimpleTraceFormula.GF E N := MatrixAlgebraFrames.hU (TensorMatrixEquiv E N (AutomorphicRepresentationsGL.FiniteAdeles₄ E))
end std
section hecke
variable {E : Type} [Field E] [NumberField E] {N : ℕ}
def tk (w : Pl E) (N k : ℕ) : GLv (Fin N) w := SymplecticTransfer.tμ N w fun i => if (i : ℕ) < k then 1 else 0
def inc (w : Pl E) (g : GLv (Fin N) w) : SimpleTraceFormula.GF E N := Classical.epsilon fun x => cp w x = g ∧ ∀ u, u ≠ w → cp u x = 1
def hT (w : Pl E) (k : ℕ) (φ : SimpleTraceFormula.GF E N → ℂ) (x : SimpleTraceFormula.GF E N) : ℂ :=
  ∑ᶠ c ∈ UnitaryTraceComparison.dc (SymplecticTransfer.IntegralGLSubgroup w (Fin N)) (tk w N k)⁻¹, φ (x * inc w c.out)
def hP (V : Finset (Pl E)) (P : MvPolynomial (V × Fin N) ℂ) (φ : SimpleTraceFormula.GF E N → ℂ) : SimpleTraceFormula.GF E N → ℂ :=
  ∑ m ∈ P.support, P.coeff m • (Finset.univ.toList.foldr (fun p ψ => (hT p.1.1 (p.2 + 1))^[m p] ψ) φ)
def ev (w : Pl E) (N k : ℕ) (s : Multiset ℂ) : ℂ := (SymplecticTransfer.qv w : ℂ) ^ (((k * (N - k) : ℕ) : ℂ) / 2) * s.esymm k
def evP (V : Finset (Pl E)) (P : MvPolynomial (V × Fin N) ℂ) (s : Pl E → Multiset ℂ) : ℂ :=
  MvPolynomial.eval (fun p => ev p.1.1 N (p.2 + 1) (s p.1.1)) P
end hecke
end UnitaryTraceFormula
