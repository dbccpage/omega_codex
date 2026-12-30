import Gln.Functoriality.SmallRank.LieTheory.PerelomovPopov.GelfandWords
import Gln.Functoriality.SmallRank.Lattices.AdelicLatticeDegree.DegreeFunction
import Gln.Functoriality.SmallRank.TraceFormula.TwistedSpectralSide.CuspidalData
import Gln.Functoriality.SmallRank.Lattices.AdelicLatticeDegree.Polygons
import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.PolygonsAlongFlow
import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.Defs
import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.AdelicInvolution
import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.NormalisedPolygon
import Gln.Functoriality.SmallRank.Lattices.AdelicLatticeDegree.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.AdeleRing
section
open scoped InnerProductSpace NumberField Matrix Topology Classical Matrix.Norms.Operator ComplexConjugate
open NumberField MeasureTheory Filter LocalHarmonicAnalysis
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
open UnitaryBaseChange UnitaryTraceFormula S SymplecticTransfer EisensteinContinuation.N
attribute [local instance] complexPlaceLinearOrder
namespace S
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ}
def placeKernelPointwise (d : LatticeDatumChoices E n) {δ : (A0 E n).I → Type} [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)]
    (μ : Measure (GC (n + 1))) (i : (A0 E n).I) (B : GC (n + 1) → CochainMatrix (n + 1) (δ i))
    (G : d.g.H → IxC E n δ → ℂ) (a : d.g.H) (p : IxC E n δ) : ℂ :=
  ∫ x, ∑ q : CochainIndex (n + 1) (δ i), B x (p i) q * G (a * jP d i x) (Function.update p i q) ∂μ
def opFinF (d : LatticeDatumChoices E n) {ι : Type} (φ : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) → ℂ) (G : d.g.H → ι → ℂ) (a : d.g.H) (p : ι) : ℂ :=
  ∫ y, φ y * G (a * UnitaryBaseChange.Glob.j2 d.g y) p ∂d.μf
def PointwiseOperatorFamily (d : LatticeDatumChoices E n) (l : AlgebraicWeight₂ (A0 E n)) (J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w)) (V : Finset (Pl E))
    (μ : Measure (GC (n + 1))) (Q : ∀ i, GC (n + 1) → CochainMatrix (n + 1) (Fin (l.d i) × Fin (l.d i)))
    (zQ : ∀ i, Bool → ℕ → GC (n + 1) → CochainMatrix (n + 1) (Fin (l.d i) × Fin (l.d i))) :
    (V × Fin (n + 1)) ⊕ ((A0 E n).I ⊕ ((A0 E n).I × Bool × Fin (n + 2))) →
      (d.g.H → IxC E n (fun i => Fin (l.d i) × Fin (l.d i)) → ℂ) →
      d.g.H → IxC E n (fun i => Fin (l.d i) × Fin (l.d i)) → ℂ :=
  Sum.elim (fun p => opFinF d (hkP d J V (MvPolynomial.X p)))
    (Sum.elim (fun i => placeKernelPointwise d μ i (Q i)) fun t => placeKernelPointwise d μ t.1 (zQ t.1 t.2.1 t.2.2))
def htG (d : LatticeDatumChoices E n) (a : d.g.H) : ℝ := 1 + ∑ i, TwistedTraceFormula.C.halfPolygonVector TwistedTraceFormula.C.deg2 (N := n + 1) a i
structure GeneralizedEigenCochain (d : LatticeDatumChoices E n) (l : AlgebraicWeight₂ (A0 E n)) (J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w)) (V : Finset (Pl E))
    (μ : Measure (GC (n + 1))) (Q : ∀ i, GC (n + 1) → CochainMatrix (n + 1) (Fin (l.d i) × Fin (l.d i)))
    (zQ : ∀ i, Bool → ℕ → GC (n + 1) → CochainMatrix (n + 1) (Fin (l.d i) × Fin (l.d i)))
    (x' : (V × Fin (n + 1)) ⊕ ((A0 E n).I ⊕ ((A0 E n).I × Bool × Fin (n + 2))) → ℂ)
    (G : d.g.H → IxC E n (fun i => Fin (l.d i) × Fin (l.d i)) → ℂ) : Prop where
  meas : ∀ p, Measurable fun a => G a p
  ne : ¬ ∀ᵐ a ∂d.g.μ.restrict d.g.D, G a = 0
  linv : ∀ γ ∈ d.g.Γ, ∀ᵐ a ∂d.g.μ, G (γ * a) = G a
  eig : ∀ j, ∀ᵐ a ∂d.g.μ, ∀ p, PointwiseOperatorFamily d l J V μ Q zQ j G a p = x' j * G a p
  coK : ∀ i, ∀ g ∈ (SymmetricComplexGL (n + 1)).K, ∀ᵐ a ∂d.g.μ, ∀ p,
    ∑ q, kA (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) g (p i) q * G (a * jP d i g) (Function.update p i q) = G a p
  jinv : ∀ j : SimpleTraceFormula.GF E (n + 1), (∀ w : Pl E, SimpleTraceFormula.cp w j ∈ J w) →
    ∀ᵐ a ∂d.g.μ, G (a * UnitaryBaseChange.Glob.j2 d.g ((e0 E (n + 1)).symm j)) = G a
  grow : ∃ N : ℕ, Integrable (fun a => (∑ p, ‖G a p‖ ^ 2) / htG d a ^ N) (d.g.μ.restrict d.g.D) ∧
    ∀ φ ∈ C2S d.g.Γ d.g.μ d.g.D ∅, Cuspidal d.g.Γ d.g.𝒩 φ →
      Integrable (fun a => ‖φ a‖ ^ 2 * htG d a ^ N) (d.g.μ.restrict d.g.D) →
      ∀ p, ∫ a in d.g.D, G a p * conj (φ a) ∂d.g.μ = 0
end S
def S.EigenCochainExists : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ) (d : LatticeDatumChoices E n) (l : AlgebraicWeight₂ (A0 E n))
  (μ : Measure (GC (n + 1))), μ.IsHaarMeasure → UnitaryLift.Unr E →
  ∀ J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w), TwistedTraceFormula.IsLevel J →
  ∀ Q zQ, S.CoefficientKernelHypotheses l μ Q zQ →
  ∀ (V : Finset (Pl E)), (∀ w ∈ V, AutomorphicTensorProduct.Split w) → (∀ w ∈ V, J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1))) →
  ∀ Kq Kz, S.IsGelfandKernelOperatorPair d l μ Q zQ Kq Kz →
  ∀ x ∈ S.JointApproxPointSpectrum (S.IsNoncuspidalInvariantCochain d l J) (S.HeckeKernelFamily d l J V Kq Kz), (∀ i, x (Sum.inr (Sum.inl i)) ≠ 0) →
  ∀ ε : ℝ, 0 < ε → ∃ x' ∈ S.JointApproxPointSpectrum (S.IsNoncuspidalInvariantCochain d l J) (S.HeckeKernelFamily d l J V Kq Kz), (∀ j, ‖x' j - x j‖ < ε) ∧
    ∃ G, S.GeneralizedEigenCochain d l J V μ Q zQ x' G
def S.EigenCochainRegularity : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ) (d : LatticeDatumChoices E n) (l : AlgebraicWeight₂ (A0 E n))
  (μ : Measure (GC (n + 1))), μ.IsHaarMeasure → UnitaryLift.Unr E →
  ∀ J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w), TwistedTraceFormula.IsLevel J →
  ∀ Q zQ, S.CoefficientKernelHypotheses l μ Q zQ → ∃ dg : ℕ,
  ∀ (V : Finset (Pl E)), (∀ w ∈ V, AutomorphicTensorProduct.Split w) → (∀ w ∈ V, J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1))) →
  ∀ x' G, S.GeneralizedEigenCochain d l J V μ Q zQ x' G → (∀ i, x' (Sum.inr (Sum.inl i)) ≠ 0) →
    ∃ (F : AutomorphicRepresentationsGL.GA E (Fin (n + 1)) → ℂ) (c : Pl E → ℕ → ℂ), Hyp J F ∧ HUm F ∧ KTd dg F ∧
      (∀ v ∈ V, ∀ k ∈ Finset.Icc 1 (n + 1), ∀ a : AutomorphicRepresentationsGL.GA E (Fin (n + 1)),
        hR v k (fun y => F (a.1, y)) a.2 = c v k * F a) ∧
      (∀ p : V × Fin (n + 1), c p.1.1 (p.2 + 1) = x' (Sum.inl p)) ∧
      ∀ i h (k : Fin (n + 2)), k ≠ 0 → gelfandInvariantTrace (eH (if h then -Complex.I else Complex.I) (jP d i)) k F =
        (x' (Sum.inr (Sum.inr (i, h, k))) / x' (Sum.inr (Sum.inl i))) • F
end TwistedTraceFormula
end
end
section
open scoped InnerProductSpace NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter LocalHarmonicAnalysis
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
open UnitaryBaseChange UnitaryTraceFormula S
namespace S.PositiveLowerBound
theorem pos_lb {ι : Type} [Fintype ι] (f : ι → ℝ) (hf : ∀ i, 0 < f i) : ∃ δ > 0, ∀ i, δ ≤ f i := by
  rcases isEmpty_or_nonempty ι with h | h
  · exact ⟨1, one_pos, fun i => (IsEmpty.false i).elim⟩
  · obtain ⟨i0, -, hi0⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
    exact ⟨f i0, hf i0, fun i => hi0 i (Finset.mem_univ _)⟩
end S.PositiveLowerBound
theorem S.eigFn_of (hA : S.EigenCochainExists) (hB : S.EigenCochainRegularity) : S.EigFn := by
  intro E _ _ n d l μ hμ hU J hJ Q zQ hQ
  obtain ⟨dg, hdg⟩ := hB E n d l μ hμ hU J hJ Q zQ hQ
  refine ⟨dg, fun V hV1 hV2 Kq Kz hK x hx hx0 ε hε => ?_⟩
  obtain ⟨δ, hδ, hδx⟩ := S.PositiveLowerBound.pos_lb (fun i => ‖x (Sum.inr (Sum.inl i))‖) fun i => norm_pos_iff.2 (hx0 i)
  obtain ⟨x', hx', hxx, G, hG⟩ := hA E n d l μ hμ hU J hJ Q zQ hQ V hV1 hV2 Kq Kz hK x hx hx0 (min ε δ)
    (lt_min hε hδ)
  refine ⟨x', hx', fun j => (hxx j).trans_le (min_le_left _ _), ?_⟩
  refine hdg V hV1 hV2 x' G hG fun i h0 => ?_
  have h1 := hxx (Sum.inr (Sum.inl i))
  rw [h0, zero_sub, norm_neg] at h1
  exact lt_irrefl _ ((hδx i).trans_lt (h1.trans_le (min_le_right _ _)))
end TwistedTraceFormula
end
end
section
open scoped InnerProductSpace NumberField Matrix Topology Classical Matrix.Norms.Operator ComplexConjugate
open NumberField MeasureTheory Filter LocalHarmonicAnalysis
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
open UnitaryBaseChange UnitaryTraceFormula S SymplecticTransfer EisensteinContinuation.N
attribute [local instance] complexPlaceLinearOrder
namespace S
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ}
abbrev IxR (l : AlgebraicWeight₂ (A0 E n)) : Type := IxC E n (fun i => Fin (l.d i) × Fin (l.d i))
structure Hy (d : LatticeDatumChoices E n) (l : AlgebraicWeight₂ (A0 E n)) (J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w)) (V : Finset (Pl E))
    (μ : Measure (GC (n + 1))) (Q : ∀ i, GC (n + 1) → CochainMatrix (n + 1) (Fin (l.d i) × Fin (l.d i)))
    (zQ : ∀ i, Bool → ℕ → GC (n + 1) → CochainMatrix (n + 1) (Fin (l.d i) × Fin (l.d i))) : Prop where
  haar : μ.IsHaarMeasure
  unr : UnitaryLift.Unr E
  lev : TwistedTraceFormula.IsLevel J
  qz : CoefficientKernelHypotheses l μ Q zQ
  split : ∀ w ∈ V, AutomorphicTensorProduct.Split w
  max : ∀ w ∈ V, J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1))
structure PointwiseEigenfunctionData (d : LatticeDatumChoices E n) (l : AlgebraicWeight₂ (A0 E n)) (J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w)) (V : Finset (Pl E))
    (μ : Measure (GC (n + 1))) (Q : ∀ i, GC (n + 1) → CochainMatrix (n + 1) (Fin (l.d i) × Fin (l.d i)))
    (zQ : ∀ i, Bool → ℕ → GC (n + 1) → CochainMatrix (n + 1) (Fin (l.d i) × Fin (l.d i)))
    (x' : (V × Fin (n + 1)) ⊕ ((A0 E n).I ⊕ ((A0 E n).I × Bool × Fin (n + 2))) → ℂ)
    (G : d.g.H → IxR l → ℂ) : Prop where
  cont : ∀ p, Continuous fun a => G a p
  ne : ∃ a p, G a p ≠ 0
  linv : ∀ γ ∈ d.g.Γ, ∀ a, G (γ * a) = G a
  eig : ∀ j a p, PointwiseOperatorFamily d l J V μ Q zQ j G a p = x' j * G a p
  coK : ∀ i, ∀ g ∈ (SymmetricComplexGL (n + 1)).K, ∀ a p,
    ∑ q, kA (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) g (p i) q * G (a * jP d i g) (Function.update p i q) = G a p
  jinv : ∀ j : SimpleTraceFormula.GF E (n + 1), (∀ w : Pl E, SimpleTraceFormula.cp w j ∈ J w) →
    ∀ a, G (a * UnitaryBaseChange.Glob.j2 d.g ((e0 E (n + 1)).symm j)) = G a
  grow : ∃ N : ℕ, Integrable (fun a => (∑ p, ‖G a p‖ ^ 2) / htG d a ^ N) (d.g.μ.restrict d.g.D) ∧
    ∀ φ ∈ C2S d.g.Γ d.g.μ d.g.D ∅, Cuspidal d.g.Γ d.g.𝒩 φ →
      Integrable (fun a => ‖φ a‖ ^ 2 * htG d a ^ N) (d.g.μ.restrict d.g.D) →
      ∀ p, ∫ a in d.g.D, G a p * conj (φ a) ∂d.g.μ = 0
end S
def S.RegV1 : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ) (d : LatticeDatumChoices E n) (l : AlgebraicWeight₂ (A0 E n))
  (J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w)) (V : Finset (Pl E)) (μ : Measure (GC (n + 1))) (Q zQ x' G),
  S.Hy d l J V μ Q zQ → S.GeneralizedEigenCochain d l J V μ Q zQ x' G → (∀ i, x' (Sum.inr (Sum.inl i)) ≠ 0) →
  ∃ G' : d.g.H → S.IxR l → ℂ, (∀ p, Continuous fun a => G' a p) ∧ ∀ᵐ a ∂d.g.μ, G' a = G a
def S.EigencochainPointwiseEquation : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ) (d : LatticeDatumChoices E n) (l : AlgebraicWeight₂ (A0 E n))
  (J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w)) (V : Finset (Pl E)) (μ : Measure (GC (n + 1))) (Q zQ x' G)
  (G' : d.g.H → S.IxR l → ℂ), S.Hy d l J V μ Q zQ → S.GeneralizedEigenCochain d l J V μ Q zQ x' G →
  (∀ p, Continuous fun a => G' a p) → (∀ᵐ a ∂d.g.μ, G' a = G a) → S.PointwiseEigenfunctionData d l J V μ Q zQ x' G'
def S.EigencochainModerateGrowth : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ) (d : LatticeDatumChoices E n) (l : AlgebraicWeight₂ (A0 E n))
  (J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w)) (V : Finset (Pl E)) (μ : Measure (GC (n + 1))) (Q zQ x' G),
  S.Hy d l J V μ Q zQ → S.PointwiseEigenfunctionData d l J V μ Q zQ x' G → (∀ i, x' (Sum.inr (Sum.inl i)) ≠ 0) →
  ∀ p, UnitaryConverseTheorem.HasLocallyUniformModerateGrowth (K := E) (n := n + 1) fun a => G a p
def S.EigencochainUniformModerateGrowth : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ) (d : LatticeDatumChoices E n) (l : AlgebraicWeight₂ (A0 E n))
  (J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w)) (V : Finset (Pl E)) (μ : Measure (GC (n + 1))) (Q zQ x' G),
  S.Hy d l J V μ Q zQ → S.PointwiseEigenfunctionData d l J V μ Q zQ x' G → (∀ i, x' (Sum.inr (Sum.inl i)) ≠ 0) →
  (∀ p, UnitaryConverseTheorem.HasLocallyUniformModerateGrowth (K := E) (n := n + 1) fun a => G a p) → ∀ p, UnitaryConverseTheorem.A.Sm fun g => G (LocalHarmonicAnalysis.FlathNumberField.tG g) p
def S.EigencochainComplexPlaceSmoothness : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ) (d : LatticeDatumChoices E n) (l : AlgebraicWeight₂ (A0 E n))
  (J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w)) (V : Finset (Pl E)) (μ : Measure (GC (n + 1))) (Q zQ x' G),
  S.Hy d l J V μ Q zQ → S.PointwiseEigenfunctionData d l J V μ Q zQ x' G → (∀ i, x' (Sum.inr (Sum.inl i)) ≠ 0) →
  ∀ p (w : AutomorphicRepresentationsGL.CP E) (a : AutomorphicRepresentationsGL.GA E (Fin (n + 1))), AutomorphicRepresentationsGL.SmoothG fun g : GL (Fin (n + 1)) ℂ => G (a * AutomorphicRepresentationsGL.jC w g) p
def S.EigencochainArchimedeanKType : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ) (d : LatticeDatumChoices E n) (l : AlgebraicWeight₂ (A0 E n)),
  ∃ dg : ℕ, ∀ G : d.g.H → S.IxR l → ℂ, (∀ i, ∀ g ∈ (SymmetricComplexGL (n + 1)).K, ∀ a p,
    ∑ q, kA (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) g (p i) q * G (a * jP d i g) (Function.update p i q) = G a p) →
    ∀ p, KTd dg (fun a => G a p) ∧ AutomorphicRepresentationsGL.IsRightTranslationFinite (ArchimedeanMaximalCompactSet E (n + 1)) (fun a => G a p)
def S.PointwiseHeckeOperatorIdentity : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ) (d : LatticeDatumChoices E n)
  (J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w)) (V : Finset (Pl E)), TwistedTraceFormula.IsLevel J →
  (∀ w ∈ V, AutomorphicTensorProduct.Split w) → (∀ w ∈ V, J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1))) → ∀ {ι : Type} (G : d.g.H → ι → ℂ),
  (∀ p, Continuous fun a => G a p) →
  (∀ j : SimpleTraceFormula.GF E (n + 1), (∀ w : Pl E, SimpleTraceFormula.cp w j ∈ J w) → ∀ a, G (a * UnitaryBaseChange.Glob.j2 d.g ((e0 E (n + 1)).symm j)) = G a) →
  ∀ (v : V) (k : Fin (n + 1)) (a : AutomorphicRepresentationsGL.GA E (Fin (n + 1))) (p : ι),
    hR v.1 (k + 1) (fun y => G (a.1, y) p) a.2 = S.opFinF d (hkP d J V (MvPolynomial.X (v, k))) G a p
def S.PointwiseGelfandIdentity : Prop := ∀ (N : ℕ) (δ : Type) [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ) (μ : Measure (GC N)),
  μ.IsHaarMeasure → ∀ (Qk zk : GC N → CochainMatrix N δ), Ker w Qk → Ker w zk → ∀ (h : Bool) (k : ℕ), k ≠ 0 →
  (∀ (π : UnitaryContinuousRep (GC N)) (x : CH π δ), x ∈ CoK w π → opF μ π zk x = zC π h false k (opF μ π Qk x)) →
  ∀ f : GC N → CochainIndex N δ → ℂ, (∀ q, Continuous fun y => f y q) →
  (∀ g ∈ (SymmetricComplexGL N).K, ∀ y p, ∑ q, kA w g p q * f (y * g) q = f y p) → ∀ y p,
    ∫ x, ∑ q, zk x p q * f (y * x) q ∂μ =
      S.gelfandInvariantTrace (S.eH (if h then -Complex.I else Complex.I) (MonoidHom.id (GC N))) k
        (fun y' => ∫ x, ∑ q, Qk x p q * f (y' * x) q ∂μ) y
def S.EigencochainGelfandInvariants : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ) (d : LatticeDatumChoices E n) (l : AlgebraicWeight₂ (A0 E n))
  (J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w)) (V : Finset (Pl E)) (μ : Measure (GC (n + 1))) (Q zQ x' G),
  S.Hy d l J V μ Q zQ → S.PointwiseEigenfunctionData d l J V μ Q zQ x' G → (∀ i, x' (Sum.inr (Sum.inl i)) ≠ 0) →
  ∀ p i h (k : Fin (n + 2)), k ≠ 0 → S.gelfandInvariantTrace (S.eH (if h then -Complex.I else Complex.I) (jP d i)) k (fun a => G a p) =
    (x' (Sum.inr (Sum.inr (i, h, k))) / x' (Sum.inr (Sum.inl i))) • (fun a => G a p)
def S.SplitCentreActsByCharacter : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ) (d : LatticeDatumChoices E n)
  (F : AutomorphicRepresentationsGL.GA E (Fin (n + 1)) → ℂ), UnitaryConverseTheorem.A.Sm (fun g => F (LocalHarmonicAnalysis.FlathNumberField.tG g)) →
  (∀ (w : AutomorphicRepresentationsGL.CP E) (a : AutomorphicRepresentationsGL.GA E (Fin (n + 1))), AutomorphicRepresentationsGL.SmoothG fun g : GL (Fin (n + 1)) ℂ => F (a * AutomorphicRepresentationsGL.jC w g)) →
  (∀ i (h : Bool), ∃ c : ℂ, S.gelfandInvariantTrace (S.eH (if h then -Complex.I else Complex.I) (jP d i)) 1 F = c • F) →
  ∃ κ : ℂ, ∀ (t : ℝ) g, F (g * AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI t)) = Complex.exp (κ * t) * F g
def S.HeightHasAllMoments : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ) (d : LatticeDatumChoices E n) (N : ℕ),
  Integrable (fun a => S.htG d a ^ N) (d.g.μ.restrict d.g.D)
def S.EigenfunctionPairing : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ) (d : LatticeDatumChoices E n)
  (F : AutomorphicRepresentationsGL.GA E (Fin (n + 1)) → ℂ) (N : ℕ) (κ : ℂ), Continuous F → (∃ a, F a ≠ 0) →
  (∀ γ ∈ d.g.Γ, ∀ a, F (γ * a) = F a) → (∀ (t : ℝ) g, F (g * AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI t)) = Complex.exp (κ * t) * F g) →
  (∀ φ ∈ C2S d.g.Γ d.g.μ d.g.D ∅, Cuspidal d.g.Γ d.g.𝒩 φ →
    Integrable (fun a => ‖φ a‖ ^ 2 * S.htG d a ^ N) (d.g.μ.restrict d.g.D) → ∫ a in d.g.D, F a * conj (φ a) ∂d.g.μ = 0) →
  ∀ (μ₁ : Measure (AutomorphicRepresentationsGL.G1 E (Fin (n + 1)))) (D₁ : Set (AutomorphicRepresentationsGL.G1 E (Fin (n + 1)))), μ₁.IsHaarMeasure →
    SymplecticTransfer.IsSubgroupFundamentalDomain (AutomorphicRepresentationsGL.Γ1 E (Fin (n + 1))) D₁ μ₁ → ∀ φ : AutomorphicRepresentationsGL.G1 E (Fin (n + 1)) → ℂ, Continuous φ →
    (∀ γ ∈ AutomorphicRepresentationsGL.Γ1 E (Fin (n + 1)), ∀ g, φ (γ * g) = φ g) →
    SymplecticTransfer.Cuspidal (AutomorphicRepresentationsGL.Γ1 E (Fin (n + 1))) (AutomorphicRepresentationsGL.𝒩 E (Fin (n + 1))) φ →
    (∃ M, ∀ g, ‖φ g‖ ≤ M) →
    ∫ g in D₁, AutomorphicRepresentationsGL.res1 F g * conj (φ g) ∂μ₁ = 0
end TwistedTraceFormula
end
end
section
open scoped InnerProductSpace NumberField Matrix Topology Classical Matrix.Norms.Operator ComplexConjugate
open NumberField MeasureTheory Filter LocalHarmonicAnalysis
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
open UnitaryBaseChange UnitaryTraceFormula S SymplecticTransfer EisensteinContinuation.N
attribute [local instance] complexPlaceLinearOrder
theorem S.eigenCochainRegularity_of (h1 : S.RegV1) (h2 : S.EigencochainPointwiseEquation) (hM : S.EigencochainModerateGrowth) (hS : S.EigencochainUniformModerateGrowth) (hD : S.EigencochainComplexPlaceSmoothness) (hK : S.EigencochainArchimedeanKType)
    (hH : S.PointwiseHeckeOperatorIdentity) (hG : S.EigencochainGelfandInvariants) (hZ : S.SplitCentreActsByCharacter) (hP : S.EigenfunctionPairing) : S.EigenCochainRegularity := by
  intro E _ _ n d l μ hμ hU J hJ Q zQ hQ
  obtain ⟨dg, hdg⟩ := hK E n d l
  refine ⟨dg, fun V s1 s2 x' G gG hx => ?_⟩
  have hy : S.Hy d l J V μ Q zQ := ⟨hμ, hU, hJ, hQ, s1, s2⟩
  obtain ⟨G', c1, c2⟩ := h1 E n d l J V μ Q zQ x' G hy gG hx
  have rv := h2 E n d l J V μ Q zQ x' G G' hy gG c1 c2
  obtain ⟨a0, p0, hne⟩ := rv.ne
  have hm := hM E n d l J V μ Q zQ x' G' hy rv hx
  have hs := hS E n d l J V μ Q zQ x' G' hy rv hx hm
  have hd := hD E n d l J V μ Q zQ x' G' hy rv hx
  have hg := hG E n d l J V μ Q zQ x' G' hy rv hx
  have hk := hdg G' rv.coK p0
  obtain ⟨N, -, ho⟩ := rv.grow
  let c : Pl E → ℕ → ℂ := fun v k => if h : v ∈ V ∧ k - 1 < n + 1 then
    x' (Sum.inl (⟨v, h.1⟩, ⟨k - 1, h.2⟩)) else 0
  have hE1 : ∀ i (h : Bool), ∃ c : ℂ, S.gelfandInvariantTrace (S.eH (if h then -Complex.I else Complex.I) (jP d i)) 1 (fun a => G' a p0) =
      c • (fun a => G' a p0) := fun i h => ⟨_, by
    simpa using hg p0 i h 1 (by simp)⟩
  obtain ⟨κ, hκ⟩ := hZ E n d (fun a => G' a p0) (hs p0) (hd p0) hE1
  refine ⟨fun a => G' a p0, c, ⟨rv.cont p0, ⟨a0, hne⟩, hm p0, fun γ a => ?_, fun h hh a => ?_, hk.2,
    fun w => (IsEmpty.false w).elim, fun w a => hd p0 w a, ?_⟩, hs p0, hk.1, ?_, ?_, fun i h k hk0 => hg p0 i h k hk0⟩
  · exact congrFun (rv.linv _ (Subgroup.mem_sup_left ⟨γ, rfl⟩) a) p0
  · have e : UnitaryBaseChange.Glob.j2 d.g ((e0 E (n + 1)).symm h) = ((1, h) : AutomorphicRepresentationsGL.GA E (Fin (n + 1))) := by
      apply (UnitaryTraceFormula.eH E n).injective
      refine ((UnitaryTraceFormula.eH E n).apply_symm_apply _).trans ?_
      exact Prod.ext (by simp [UnitaryTraceFormula.adelicEquiv_fst]) (by simp [UnitaryTraceFormula.adelicEquiv_snd])
    have := congrFun (rv.jinv h hh a) p0
    rw [e] at this
    exact this
  · intro μ₁ D₁ m1 m2 φ f1 f2 f3 f4
    exact hP E n d (fun a => G' a p0) N κ (rv.cont p0) ⟨a0, hne⟩
      (fun γ hγ a => congrFun (rv.linv γ hγ a) p0) hκ (fun φ a b c => ho φ a b c p0) μ₁ D₁ m1 m2 φ f1 f3 f4 f2
  · intro v hv k hk a
    have hk' : k - 1 < n + 1 := by have := Finset.mem_Icc.1 hk; omega
    have e1 : k = ((⟨k - 1, hk'⟩ : Fin (n + 1)) : ℕ) + 1 := by have := Finset.mem_Icc.1 hk; simp; omega
    have e2 := hH E n d J V hJ s1 s2 G' c1 rv.jinv ⟨v, hv⟩ ⟨k - 1, hk'⟩ a p0
    have e3 := rv.eig (Sum.inl (⟨v, hv⟩, ⟨k - 1, hk'⟩)) a p0
    rw [← e1] at e2
    rw [e2]
    refine e3.trans ?_
    simp only [c, dif_pos (show v ∈ V ∧ k - 1 < n + 1 from ⟨hv, hk'⟩)]
  · intro p
    have hh : p.1.1 ∈ V ∧ (p.2 : ℕ) + 1 - 1 < n + 1 := ⟨p.1.2, by have := p.2.2; omega⟩
    simp only [c, dif_pos hh]
    congr 3
end TwistedTraceFormula
end
end
section
open scoped Matrix ComplexConjugate Kronecker
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.S.PolynomialDegreeBounds
variable {T σ : Type} {c : T → σ → ℂ}
def IsPolynomialOfDegreeLE (c : T → σ → ℂ) (D : ℕ) (f : T → ℂ) : Prop :=
  ∃ P : MvPolynomial σ ℂ, P.totalDegree ≤ D ∧ ∀ t, f t = MvPolynomial.eval (c t) P
theorem IsPolynomialOfDegreeLE.mono {D D' : ℕ} {f : T → ℂ} (h : IsPolynomialOfDegreeLE c D f) (e : D ≤ D') : IsPolynomialOfDegreeLE c D' f :=
  let ⟨P, a, b⟩ := h; ⟨P, a.trans e, b⟩
theorem IsPolynomialOfDegreeLE.const (z : ℂ) (D : ℕ) : IsPolynomialOfDegreeLE c D fun _ => z :=
  ⟨MvPolynomial.C z, by simp, by simp⟩
theorem IsPolynomialOfDegreeLE.var (s : σ) : IsPolynomialOfDegreeLE c 1 fun t => c t s :=
  ⟨MvPolynomial.X s, by
    classical
    exact (MvPolynomial.totalDegree_X s).le, by simp⟩
theorem IsPolynomialOfDegreeLE.add {D : ℕ} {f g : T → ℂ} (hf : IsPolynomialOfDegreeLE c D f) (hg : IsPolynomialOfDegreeLE c D g) : IsPolynomialOfDegreeLE c D fun t => f t + g t := by
  obtain ⟨P, a, b⟩ := hf
  obtain ⟨P', a', b'⟩ := hg
  exact ⟨P + P', (MvPolynomial.totalDegree_add _ _).trans (max_le a a'), fun t => by simp [b, b']⟩
theorem IsPolynomialOfDegreeLE.mul {D D' : ℕ} {f g : T → ℂ} (hf : IsPolynomialOfDegreeLE c D f) (hg : IsPolynomialOfDegreeLE c D' g) : IsPolynomialOfDegreeLE c (D + D') fun t => f t * g t := by
  obtain ⟨P, a, b⟩ := hf
  obtain ⟨P', a', b'⟩ := hg
  exact ⟨P * P', (MvPolynomial.totalDegree_mul _ _).trans (add_le_add a a'), fun t => by simp [b, b']⟩
theorem IsPolynomialOfDegreeLE.isPolynomialOfDegreeLE_const_mul {D : ℕ} {f : T → ℂ} (z : ℂ) (hf : IsPolynomialOfDegreeLE c D f) : IsPolynomialOfDegreeLE c D fun t => z * f t := by
  simpa using (IsPolynomialOfDegreeLE.const (c := c) z 0).mul hf
theorem IsPolynomialOfDegreeLE.sum {ι : Type} {D : ℕ} (s : Finset ι) {f : ι → T → ℂ} (h : ∀ i ∈ s, IsPolynomialOfDegreeLE c D (f i)) :
    IsPolynomialOfDegreeLE c D fun t => ∑ i ∈ s, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsPolynomialOfDegreeLE.const (c := c) 0 D
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
theorem IsPolynomialOfDegreeLE.prod {ι : Type} (s : Finset ι) {D : ι → ℕ} {f : ι → T → ℂ} (h : ∀ i ∈ s, IsPolynomialOfDegreeLE c (D i) (f i)) :
    IsPolynomialOfDegreeLE c (∑ i ∈ s, D i) fun t => ∏ i ∈ s, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsPolynomialOfDegreeLE.const (c := c) 1 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
theorem IsPolynomialOfDegreeLE.pow {D : ℕ} {f : T → ℂ} (hf : IsPolynomialOfDegreeLE c D f) (m : ℕ) : IsPolynomialOfDegreeLE c (m * D) fun t => f t ^ m := by
  simpa using IsPolynomialOfDegreeLE.prod (c := c) (Finset.range m) (D := fun _ => D) (f := fun _ => f) fun _ _ => hf
theorem IsPolynomialOfDegreeLE.subst {τ : Type} (P : MvPolynomial τ ℂ) {f : τ → T → ℂ} {e : ℕ} (h : ∀ s, IsPolynomialOfDegreeLE c e (f s)) :
    IsPolynomialOfDegreeLE c (P.totalDegree * e) fun t => MvPolynomial.eval (fun s => f s t) P := by
  classical
  simp only [MvPolynomial.eval_eq]
  refine IsPolynomialOfDegreeLE.sum _ fun m hm => IsPolynomialOfDegreeLE.isPolynomialOfDegreeLE_const_mul _ ?_
  have h1 := IsPolynomialOfDegreeLE.prod (c := c) m.support (D := fun s => m s * e) (f := fun s t => f s t ^ m s)
    fun s _ => (h s).pow (m s)
  refine h1.mono ?_
  rw [← Finset.sum_mul]
  exact Nat.mul_le_mul_right _ (MvPolynomial.le_totalDegree hm)
theorem IsPolynomialOfDegreeLE.det {m : Type} [Fintype m] [DecidableEq m] {M : T → Matrix m m ℂ} {e : ℕ}
    (h : ∀ a b, IsPolynomialOfDegreeLE c e fun t => M t a b) : IsPolynomialOfDegreeLE c (Fintype.card m * e) fun t => (M t).det := by
  simp only [Matrix.det_apply]
  refine IsPolynomialOfDegreeLE.sum _ fun s _ => ?_
  have h1 := IsPolynomialOfDegreeLE.prod (c := c) (Finset.univ : Finset m) (D := fun _ => e) (f := fun i t => M t (s i) i)
    fun i _ => h _ _
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at h1
  rcases Int.units_eq_one_or (Equiv.Perm.sign s) with e1 | e1
  · simpa [e1] using h1
  · simpa [e1] using IsPolynomialOfDegreeLE.isPolynomialOfDegreeLE_const_mul (-1) h1
theorem IsPolynomialOfDegreeLE.tr {m : Type} [Fintype m] [DecidableEq m] (M₁ M₂ : Matrix m m ℂ) {f g : T → Matrix m m ℂ}
    (hf : ∀ a b, IsPolynomialOfDegreeLE c 1 fun t => f t a b) (hg : ∀ a b, IsPolynomialOfDegreeLE c 1 fun t => g t a b) :
    IsPolynomialOfDegreeLE c 2 fun t => (M₁ * (f t * M₂ * g t)).trace := by
  have e : ∀ t, (M₁ * (f t * M₂ * g t)).trace =
      ∑ a, ∑ b, ∑ x, ∑ y, M₁ a b * M₂ x y * (f t b x * g t y a) := fun t => by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  simp only [e]
  exact IsPolynomialOfDegreeLE.sum _ fun a _ => IsPolynomialOfDegreeLE.sum _ fun b _ => IsPolynomialOfDegreeLE.sum _ fun x _ => IsPolynomialOfDegreeLE.sum _ fun y _ =>
    IsPolynomialOfDegreeLE.isPolynomialOfDegreeLE_const_mul _ ((hf b x).mul (hg y a))
end TwistedTraceFormula.S.PolynomialDegreeBounds
end
end
section
open scoped Matrix ComplexConjugate Kronecker Matrix.Norms.Operator
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.S.PolynomialDegreeBounds
open UnitaryBaseChange
variable {T σ : Type} {c : T → σ → ℂ} {N : ℕ}
structure IsLinearCompactParametrisation (c : T → σ → ℂ) (Z : T → GC N) : Prop where
  mem : ∀ t, Z t ∈ (SymmetricComplexGL N).K
  e1 : ∀ a b, IsPolynomialOfDegreeLE c 1 fun t => (Z t).val a b
  e2 : ∀ a b, IsPolynomialOfDegreeLE c 1 fun t => conj ((Z t).val a b)
  e3 : ∀ a b, IsPolynomialOfDegreeLE c 1 fun t => ((Z t)⁻¹).val a b
  e4 : ∀ a b, IsPolynomialOfDegreeLE c 1 fun t => conj (((Z t)⁻¹).val a b)
theorem conj_tr {m : Type} [Fintype m] (X : Matrix m m ℂ) : conj X.trace = (X.map (starRingEnd ℂ)).trace := by
  simp [Matrix.trace, map_sum]
theorem PD_two_adp {Z : T → GC N} (h : IsLinearCompactParametrisation c Z) (i j : Sy.ιP N) :
    IsPolynomialOfDegreeLE c 2 fun t => ((Sy.adp (Z t) i j : ℝ) : ℂ) := by
  have h1 := IsPolynomialOfDegreeLE.tr (c := c) (Sy.HermitianBasisMatrix₂ i)ᴴ (Sy.HermitianBasisMatrix₂ j) (f := fun t => (Z t).val) (g := fun t => ((Z t)⁻¹).val) h.e1 h.e3
  have h2 := IsPolynomialOfDegreeLE.tr (c := c) ((Sy.HermitianBasisMatrix₂ i)ᴴ.map (starRingEnd ℂ)) ((Sy.HermitianBasisMatrix₂ j).map (starRingEnd ℂ))
    (f := fun t => (Z t).val.map (starRingEnd ℂ)) (g := fun t => ((Z t)⁻¹).val.map (starRingEnd ℂ)) h.e2 h.e4
  have h3 := IsPolynomialOfDegreeLE.isPolynomialOfDegreeLE_const_mul (1 / 2) (h1.add h2)
  refine (IsPolynomialOfDegreeLE.mono h3 le_rfl |> fun ⟨P, a, b⟩ => ⟨P, a, fun t => ?_⟩)
  rw [← b t]
  show (((((Sy.HermitianBasisMatrix₂ i)ᴴ * ((Z t).val * Sy.HermitianBasisMatrix₂ j * ((Z t)⁻¹).val)).trace).re : ℝ) : ℂ) = _
  rw [Complex.re_eq_add_conj, conj_tr]
  simp only [Matrix.map_mul]
  ring
theorem isPolynomialOfDegreeLE_exteriorPower_adjoint {Z : T → GC N} (h : IsLinearCompactParametrisation c Z) (S S' : Finset (Sy.ιP N)) :
    IsPolynomialOfDegreeLE c (Fintype.card (Sy.ιP N) * 2) fun t => (Lam (Sy.adp (Z t))).map Complex.ofReal S S' := by
  by_cases hc : S'.card = S.card
  · have h1 := IsPolynomialOfDegreeLE.det (c := c) (M := fun t => ((Sy.adp (Z t)).submatrix (S.orderEmbOfFin rfl) (S'.orderEmbOfFin hc)).map
      Complex.ofRealHom) (e := 2) fun a b => PD_two_adp h _ _
    refine (h1.mono ?_ |> fun ⟨P, a, b⟩ => ⟨P, a, fun t => ?_⟩)
    · simpa using Nat.mul_le_mul_right 2 (Finset.card_le_univ S)
    · rw [← b t]
      simp only [Matrix.map_apply, Lam, of_apply, dif_pos hc]
      exact Complex.ofRealHom.map_det _
  · refine ⟨0, by simp, fun t => ?_⟩
    simp [Matrix.map_apply, Lam, of_apply, dif_neg hc]
theorem exists_isPolynomialOfDegreeLE_highestWeight_entries {n d : ℕ} {a : Fin n → ℤ} {ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ} (h : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) :
    ∃ D : ℕ, ∀ (T σ : Type) (c : T → σ → ℂ) (Z : T → GC n), IsLinearCompactParametrisation c Z → ∀ i j, IsPolynomialOfDegreeLE c D fun t => ξ (Z t) i j := by
  obtain ⟨⟨M, P, hP⟩, -⟩ := h
  refine ⟨(∑ i, ∑ j, (P i j).totalDegree) + M * (Fintype.card (Fin n) * 1), fun T σ c Z hZ i j => ?_⟩
  have h1 := IsPolynomialOfDegreeLE.subst (c := c) (P i j) (f := fun p t => (Z t).val p.1 p.2) (e := 1) fun p => hZ.e1 _ _
  have h2 := (IsPolynomialOfDegreeLE.det (c := c) (M := fun t => ((Z t)⁻¹).val) (e := 1) hZ.e3).pow M
  have h3 := h1.mul h2
  refine (h3.mono ?_ |> fun ⟨Q, a, b⟩ => ⟨Q, a, fun t => ?_⟩)
  · refine Nat.add_le_add_right ?_ _
    rw [mul_one]
    exact (Finset.single_le_sum (f := fun j => (P i j).totalDegree) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, (P i j).totalDegree) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  · rw [← b t]
    show ξ (Z t) i j = (MvPolynomial.eval fun s => (Z t).val s.1 s.2) (P i j) * ((Z t)⁻¹).val.det ^ M
    rw [← hP (Z t) i j]
    have e : (Z t).val.det * ((Z t)⁻¹).val.det = 1 := by
      rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel]; simp
    rw [mul_assoc, ← mul_pow, e, one_pow, mul_one]
theorem exists_PD_kA {n d : ℕ} {a : Fin n → ℤ} {ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ} (h : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) :
    ∃ D : ℕ, ∀ (T σ : Type) (c : T → σ → ℂ) (Z : T → GC n), IsLinearCompactParametrisation c Z → ∀ P Q,
      IsPolynomialOfDegreeLE c D fun t => kA (Wt.generalLinearCoefficientSystem h) (Z t) P Q := by
  obtain ⟨D, hD⟩ := exists_isPolynomialOfDegreeLE_highestWeight_entries (Wt.isHW_xiU h)
  refine ⟨Fintype.card (Sy.ιP n) * 2 + (D + D), fun T σ c Z hZ P Q => ?_⟩
  have h1 := (isPolynomialOfDegreeLE_exteriorPower_adjoint hZ P.1 Q.1).mul ((hD T σ c Z hZ P.2.1 Q.2.1).mul (hD T σ c Z hZ P.2.2 Q.2.2))
  refine (h1 |> fun ⟨R, a, b⟩ => ⟨R, a, fun t => ?_⟩)
  rw [← b t]
  have e : Sy.cartanInvolutionGL (Z t) = Z t := Sy.cTu_K (hZ.mem t)
  simp only [kA, Wt.generalLinearCoefficientSystem_W, Wt.Wm_eq_kronecker, e, Matrix.kroneckerMap_apply]
  rfl
end TwistedTraceFormula.S.PolynomialDegreeBounds
end
end
section
open scoped Matrix ComplexConjugate Kronecker Matrix.Norms.Operator Classical
open Matrix NumberField
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
open UnitaryBaseChange UnitaryTraceFormula S SymplecticTransfer EisensteinContinuation.N
attribute [local instance] complexPlaceLinearOrder
namespace S.PolynomialDegreeBounds
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ}
def cK (E : CharactersWithLocalConditions.Fld) [NumberField E] (n : ℕ) : CasimirFiniteness.ArchimedeanMaximalCompact₃ E (n + 1) → KX E (n + 1) → ℂ := fun k x => (kx k.1 x : ℂ)
theorem isPolynomialOfDegreeLE_entry (w : AutomorphicRepresentationsGL.CP E) (a b : Fin (n + 1)) : IsPolynomialOfDegreeLE (cK E n) 1 fun k => (k.1.1.2 w).val a b := by
  have h := (IsPolynomialOfDegreeLE.var (c := cK E n) (.inr (w, a, b, false))).add
    (IsPolynomialOfDegreeLE.isPolynomialOfDegreeLE_const_mul Complex.I (IsPolynomialOfDegreeLE.var (c := cK E n) (.inr (w, a, b, true))))
  obtain ⟨P, p1, p2⟩ := h
  refine ⟨P, p1, fun k => ?_⟩
  rw [← p2 k]
  simp only [cK, kx]
  rw [mul_comm]
  exact (Complex.re_add_im _).symm
theorem isPolynomialOfDegreeLE_conj_entry (w : AutomorphicRepresentationsGL.CP E) (a b : Fin (n + 1)) : IsPolynomialOfDegreeLE (cK E n) 1 fun k => conj ((k.1.1.2 w).val a b) := by
  have h := (IsPolynomialOfDegreeLE.var (c := cK E n) (.inr (w, a, b, false))).add
    (IsPolynomialOfDegreeLE.isPolynomialOfDegreeLE_const_mul (-Complex.I) (IsPolynomialOfDegreeLE.var (c := cK E n) (.inr (w, a, b, true))))
  obtain ⟨P, p1, p2⟩ := h
  refine ⟨P, p1, fun k => ?_⟩
  rw [← p2 k]
  simp only [cK, kx]
  apply Complex.ext <;> simp
def kc (k : CasimirFiniteness.ArchimedeanMaximalCompact₃ E (n + 1)) (i : (A0 E n).I) : GC (n + 1) := UnitaryBaseChange.MatrixLatticeDatum.eI (A0 E n) 1 k.1.1 i
theorem compactComponent_eq (k : CasimirFiniteness.ArchimedeanMaximalCompact₃ E (n + 1)) (i : (A0 E n).I) :
    kc k i = UnitaryBaseChange.MatrixLatticeDatum.sw (A0 E n) i (k.1.1.2 (UnitaryBaseChange.MatrixLatticeDatum.wI (A0 E n) i)) := by
  simp [kc, UnitaryBaseChange.MatrixLatticeDatum.archCoordinates_apply]
theorem compactComponent_val_apply (k : CasimirFiniteness.ArchimedeanMaximalCompact₃ E (n + 1)) (i : (A0 E n).I) (a b : Fin (n + 1)) :
    (kc k i).val a b = if (A0 E n).φ i = AutomorphicRepresentationsGL.coE (UnitaryBaseChange.MatrixLatticeDatum.wI (A0 E n) i) then
      (k.1.1.2 (UnitaryBaseChange.MatrixLatticeDatum.wI (A0 E n) i)).val a b else conj ((k.1.1.2 (UnitaryBaseChange.MatrixLatticeDatum.wI (A0 E n) i)).val a b) := by
  rw [compactComponent_eq]
  unfold UnitaryBaseChange.MatrixLatticeDatum.sw
  split_ifs <;> simp [UnitaryBaseChange.MatrixLatticeDatum.cj]
theorem kc1 (i : (A0 E n).I) (a b : Fin (n + 1)) : IsPolynomialOfDegreeLE (cK E n) 1 fun k => (kc k i).val a b := by
  simp only [compactComponent_val_apply]
  split_ifs
  exacts [isPolynomialOfDegreeLE_entry _ a b, isPolynomialOfDegreeLE_conj_entry _ a b]
theorem kc2 (i : (A0 E n).I) (a b : Fin (n + 1)) : IsPolynomialOfDegreeLE (cK E n) 1 fun k => conj ((kc k i).val a b) := by
  simp only [compactComponent_val_apply]
  split_ifs
  · exact isPolynomialOfDegreeLE_conj_entry _ a b
  · simpa using isPolynomialOfDegreeLE_entry _ a b
theorem compactComponent_mem (k : CasimirFiniteness.ArchimedeanMaximalCompact₃ E (n + 1)) (i : (A0 E n).I) : kc k i ∈ (SymmetricComplexGL (n + 1)).K := by
  have h : k.1.1.2 (UnitaryBaseChange.MatrixLatticeDatum.wI (A0 E n) i) ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin (n + 1)) := k.2.2.1 _
  show kc k i ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin (n + 1))
  rw [AutomorphicRepresentationsGL.Loc.mem_unitaryMaximalCompact] at h ⊢
  rw [compactComponent_eq]
  unfold UnitaryBaseChange.MatrixLatticeDatum.sw
  split_ifs
  · exact h
  · set M := (k.1.1.2 (UnitaryBaseChange.MatrixLatticeDatum.wI (A0 E n) i)).val with hM
    show (M.map (starRingEnd ℂ))ᴴ * M.map (starRingEnd ℂ) = 1
    have e : (M.map (starRingEnd ℂ))ᴴ = Mᴴ.map (starRingEnd ℂ) := by
      ext a b; simp [Matrix.conjTranspose_apply]
    rw [e, ← Matrix.map_mul, h, Matrix.map_one _ (map_zero _) (map_one _)]
theorem cd (i : (A0 E n).I) : IsLinearCompactParametrisation (cK E n) fun k => (kc k i)⁻¹ := by
  have hi : ∀ k a b, ((kc k i)⁻¹).val a b = conj ((kc k i).val b a) := fun k a b => by
    rw [C.MatrixEntryBounds₄.inv_eq_conjTranspose_of_mem_KU (compactComponent_mem k i)]; rfl
  refine ⟨fun k => inv_mem (compactComponent_mem k i), fun a b => ?_, fun a b => ?_, fun a b => ?_, fun a b => ?_⟩
  · simpa only [hi] using kc2 i b a
  · simpa only [hi, Complex.conj_conj] using kc1 i b a
  · simpa only [inv_inv] using kc1 i a b
  · simpa only [inv_inv] using kc2 i a b
def yS (S : Finset (A0 E n).I) (k : CasimirFiniteness.ArchimedeanMaximalCompact₃ E (n + 1)) : (A0 E n).ArchimedeanGLProduct := fun i => if i ∈ S then kc k i else 1
theorem partialProduct_empty (k : CasimirFiniteness.ArchimedeanMaximalCompact₃ E (n + 1)) : yS ∅ k = 1 := funext fun i => by simp [yS]
theorem partialProduct_insert {S : Finset (A0 E n).I} {i : (A0 E n).I} (hi : i ∉ S) (k : CasimirFiniteness.ArchimedeanMaximalCompact₃ E (n + 1)) :
    yS (insert i S) k = yS S k * Pi.mulSingle i (kc k i) := by
  funext j
  by_cases e : j = i
  · subst e; simp [yS, hi]
  · simp [yS, e]
theorem j1_univ (d : LatticeDatumChoices E n) (k : CasimirFiniteness.ArchimedeanMaximalCompact₃ E (n + 1)) : UnitaryBaseChange.Glob.j1 d.g (yS Finset.univ k) = k.1 := by
  apply (UnitaryTraceFormula.eH E n).injective
  refine ((UnitaryTraceFormula.eH E n).apply_symm_apply _).trans ?_
  refine Prod.ext ?_ ?_
  · funext i; simp [yS, kc, UnitaryTraceFormula.adelicEquiv_fst]
  · have : k.1.2 = 1 := k.2.2.2
    simp [UnitaryTraceFormula.adelicEquiv_snd, this]
theorem step (d : LatticeDatumChoices E n) (l : AlgebraicWeight₂ (A0 E n)) (Dk : (A0 E n).I → ℕ) (hD : ∀ i, ∀ P Q,
      IsPolynomialOfDegreeLE (cK E n) (Dk i) fun k => kA (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) (kc k i)⁻¹ P Q)
    (G : d.g.H → IxR l → ℂ) (hG : ∀ i, ∀ g ∈ (SymmetricComplexGL (n + 1)).K, ∀ a p,
      ∑ q, kA (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) g (p i) q * G (a * jP d i g) (Function.update p i q) = G a p)
    (S : Finset (A0 E n).I) : ∀ a p, IsPolynomialOfDegreeLE (cK E n) (∑ i ∈ S, Dk i) fun k => G (a * UnitaryBaseChange.Glob.j1 d.g (yS S k)) p := by
  induction S using Finset.induction_on with
  | empty => intro a p; simpa [partialProduct_empty] using IsPolynomialOfDegreeLE.const (c := cK E n) (G a p) 0
  | insert i S hi ih =>
    intro a p
    rw [Finset.sum_insert hi]
    have e : ∀ k, G (a * UnitaryBaseChange.Glob.j1 d.g (yS (insert i S) k)) p = ∑ q, kA (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) (kc k i)⁻¹ (p i) q *
        G (a * UnitaryBaseChange.Glob.j1 d.g (yS S k)) (Function.update p i q) := fun k => by
      have h := hG i _ (inv_mem (compactComponent_mem k i)) (a * UnitaryBaseChange.Glob.j1 d.g (yS (insert i S) k)) p
      rw [← h]
      refine Finset.sum_congr rfl fun q _ => ?_
      congr 2
      rw [partialProduct_insert hi, map_mul, mul_assoc, mul_assoc]
      congr 1
      show UnitaryBaseChange.Glob.j1 d.g (yS S k) * (jP d i (kc k i) * jP d i (kc k i)⁻¹) = _
      rw [← map_mul, mul_inv_cancel, map_one, mul_one]
    simp only [e]
    exact IsPolynomialOfDegreeLE.sum _ fun q _ => (hD i _ _).mul (ih a _)
end S.PolynomialDegreeBounds
open S.PolynomialDegreeBounds in
theorem S.regK : S.EigencochainArchimedeanKType := by
  intro E _ _ n d l
  choose Dk hD using fun i => exists_PD_kA (l.hw i)
  refine ⟨∑ i, Dk i, fun G hG p => ?_⟩
  have hP : KTd (∑ i, Dk i) fun a => G a p := fun a => by
    obtain ⟨P, p1, p2⟩ := step d l Dk (fun i => hD i _ _ _ _ (cd i)) G hG Finset.univ a p
    refine ⟨P, p1, fun k hk => ?_⟩
    exact (congrArg (fun z => G (a * z) p) (j1_univ d ⟨k, hk⟩)).symm.trans (p2 ⟨k, hk⟩)
  refine ⟨hP, ?_⟩
  obtain ⟨s, e, -, h2⟩ := CasimirFiniteness.exists_finset_kType_interpolation E (n + 1) (∑ i, Dk i)
  have hf : Set.Finite ((fun x : CasimirFiniteness.ArchimedeanMaximalCompact₃ E (n + 1) => SymplecticTransfer.rt x.1 fun a => G a p) '' (s : Set (CasimirFiniteness.ArchimedeanMaximalCompact₃ E (n + 1)))) :=
    s.finite_toSet.image _
  have := FiniteDimensional.span_of_finite ℂ hf
  unfold AutomorphicRepresentationsGL.IsRightTranslationFinite
  refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ ((fun x : CasimirFiniteness.ArchimedeanMaximalCompact₃ E (n + 1) => SymplecticTransfer.rt x.1 fun a => G a p) '' (s : Set (CasimirFiniteness.ArchimedeanMaximalCompact₃ E (n + 1))))) (Submodule.span_le.2 ?_)
  rintro _ ⟨k, hk, rfl⟩
  have e1 : SymplecticTransfer.rt k (fun a => G a p) = ∑ x ∈ s, e x ⟨k, hk⟩ • SymplecticTransfer.rt x.1 fun a => G a p := by
    funext a
    have t := h2 (fun a => G a p) hP a ⟨k, hk⟩
    simpa [SymplecticTransfer.rt, Finset.sum_apply] using t
  show SymplecticTransfer.rt k (fun a => G a p) ∈ _
  rw [e1]
  exact Submodule.sum_mem _ fun x hx => Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, hx, rfl⟩)
end TwistedTraceFormula
end
end
section
open scoped InnerProductSpace NumberField Matrix Topology Classical Matrix.Norms.Operator ComplexConjugate
open NumberField MeasureTheory Filter LocalHarmonicAnalysis
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
open UnitaryBaseChange UnitaryTraceFormula S SymplecticTransfer EisensteinContinuation.N
attribute [local instance] complexPlaceLinearOrder
namespace S
namespace HeightPositivity
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} (d : LatticeDatumChoices E n)
theorem qv_nonneg₂ (a : d.g.H) (i : Fin ((n + 1) / 2)) : 0 ≤ C.halfPolygonVector C.deg2 (N := n + 1) a i := by
  have hi : (i : ℕ) + 1 ≤ n + 1 := by have := i.2; omega
  exact add_nonneg (C.Cl.pol_nonneg _ _ hi) (C.Cl.pol_nonneg _ _ (by omega))
theorem ht_one (a : d.g.H) : 1 ≤ htG d a := by
  have : 0 ≤ ∑ i, C.halfPolygonVector C.deg2 (N := n + 1) a i := Finset.sum_nonneg fun i _ => qv_nonneg₂ d a i
  unfold htG
  linarith
theorem ht_pos (a : d.g.H) : 0 < htG d a := lt_of_lt_of_le one_pos (ht_one d a)
theorem qv_of_mem_Gam {γ : AutomorphicRepresentationsGL.GA E (Fin (n + 1))} (hγ : γ ∈ SimpleTraceFormula.Gam E (n + 1) (Real.log 2)) (a : AutomorphicRepresentationsGL.GA E (Fin (n + 1)))
    (i : Fin ((n + 1) / 2)) : C.halfPolygonVector C.deg2 (N := n + 1) (γ * a) i = C.halfPolygonVector C.deg2 (N := n + 1) a i := by
  have s := C.FiniteTestFunction₂.gam_le (E := E) C.deg2 (by omega : 1 ≤ n + 1) hγ
  have hi : (i : ℕ) + 1 ≤ n + 1 := by have := i.2; omega
  unfold C.halfPolygonVector
  rw [s a _ hi, s a (n + 1 - ((i : ℕ) + 1)) (by omega)]
theorem ht_gam {γ : d.g.H} (hγ : γ ∈ d.g.Γ) (a : d.g.H) : htG d (γ * a) = htG d a := by
  have e : ∀ i, C.halfPolygonVector C.deg2 (N := n + 1) (γ * a) i = C.halfPolygonVector C.deg2 (N := n + 1) a i := fun i =>
    qv_of_mem_Gam (E := E) (n := n) (γ := γ) hγ a i
  exact congrArg (fun t => 1 + t) (Finset.sum_congr rfl fun i _ => e i)
theorem ht_ratio {Ω : Set d.g.H} (hΩ : IsCompact Ω) : ∃ c : ℝ, 1 ≤ c ∧ ∀ z ∈ Ω, ∀ y, htG d y ≤ c * htG d (y * z) ∧
    htG d (y * z) ≤ c * htG d y := by
  have hS : IsCompact (Ω ∪ Ω⁻¹) := hΩ.union hΩ.inv
  obtain ⟨B, hB, hb⟩ := C.Ch.lip_cpt C.deg1 (K := E) (N := n + 1) hS
  have cl : ∀ z ∈ Ω, ∀ y : d.g.H, C.FundamentalDomainFolding.Cl (E := E) (N := n + 1) y (y * z) B := fun z hz y W => by
    have a1 := hb z (Or.inl hz) y W
    have a2 := hb z⁻¹ (Or.inr (by simpa using hz)) (y * z) W
    rw [mul_inv_cancel_right] at a2
    rw [abs_le]
    constructor <;> linarith
  set c₀ : ℝ := (Fintype.card (Fin ((n + 1) / 2)) : ℝ) * (4 * B * ((n + 1 : ℕ) : ℝ)) with hc₀
  have hc0 : 0 ≤ c₀ := by positivity
  have key : ∀ z ∈ Ω, ∀ y : d.g.H, |htG d (y * z) - htG d y| ≤ c₀ := fun z hz y => by
    have e : htG d (y * z) - htG d y =
        ∑ i, (C.halfPolygonVector C.deg2 (N := n + 1) (y * z) i - C.halfPolygonVector C.deg2 (N := n + 1) y i) := by
      simp only [htG, Finset.sum_sub_distrib]; ring
    rw [e]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (4 * B * ((n + 1 : ℕ) : ℝ)) fun i _ => ?_).trans (le_of_eq ?_)
    · exact (cl z hz y).abs_halfPolygonVector_sub_le hB i
    · simp [hc₀]
  refine ⟨1 + c₀, by linarith, fun z hz y => ?_⟩
  have h1 := abs_le.1 (key z hz y)
  have o1 := ht_one d y
  have o2 := ht_one d (y * z)
  constructor <;> nlinarith
end HeightPositivity
end S
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module Filter Topology
open AdelicSymplecticBasics (Pl Fv toV)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.ArchimedeanDiagonalIntegration
open TwistedTraceFormula.C TwistedTraceFormula.C.FundamentalDomainFolding
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}
theorem lip0 (x : AdelicGeneralLinear E N) : 0 ≤ lip x := (deg1 E N x).2.2.2.2.1
theorem cl_of (x z : AdelicGeneralLinear E N) {c : ℝ} (h1 : lip z ≤ c) (h2 : lip z⁻¹ ≤ c) : Cl x (x * z) c := fun W => by
  have a := (deg1 E N x).2.2.2.1 z W
  have b := (deg1 E N (x * z)).2.2.2.1 z⁻¹ W
  rw [mul_inv_cancel_right] at b
  have r : (0 : ℝ) ≤ finrank E W := by positivity
  have p1 := mul_le_mul_of_nonneg_left h1 r
  have p2 := mul_le_mul_of_nonneg_left h2 r
  rw [abs_le]
  constructor <;> nlinarith
theorem cl_trans {x y z : AdelicGeneralLinear E N} {c c' : ℝ} (h : Cl x y c) (h' : Cl y z c') : Cl x z (c + c') := fun W => by
  have a := abs_le.1 (h W)
  have b := abs_le.1 (h' W)
  rw [abs_le]
  constructor <;> nlinarith [a.1, a.2, b.1, b.2]
theorem cl_mono {x y : AdelicGeneralLinear E N} {c c' : ℝ} (h : Cl x y c) (hc : c ≤ c') : Cl x y c' := fun W =>
  (h W).trans (mul_le_mul_of_nonneg_right hc (by positivity))
set_option synthInstance.maxHeartbeats 400000 in
theorem cl_cpt {Z : Set (AdelicGeneralLinear E N)} (hZ : IsCompact Z) : ∃ c : ℝ, 0 ≤ c ∧ ∀ z ∈ Z, ∀ x : AdelicGeneralLinear E N, Cl x (x * z) c := by
  refine hZ.induction_on (p := fun S => ∃ c : ℝ, 0 ≤ c ∧ ∀ z ∈ S, ∀ x : AdelicGeneralLinear E N, Cl x (x * z) c)
    ⟨0, le_rfl, by simp⟩ (fun s t h ⟨c, c0, hc⟩ => ⟨c, c0, fun z hz => hc z (h hz)⟩)
    (fun s t ⟨c, c0, hc⟩ ⟨c', c0', hc'⟩ => ⟨max c c', le_max_of_le_left c0, fun z hz x => hz.elim
      (fun h => cl_mono (hc z h x) (le_max_left _ _)) fun h => cl_mono (hc' z h x) (le_max_right _ _)⟩) fun z0 _ => ?_
  obtain ⟨C, hC⟩ := exists_eventually_lip_le E N
  have t : Tendsto (fun z : AdelicGeneralLinear E N => z0⁻¹ * z) (𝓝 z0) (𝓝 1) := by
    have : Continuous fun z : AdelicGeneralLinear E N => z0⁻¹ * z := continuous_const.mul continuous_id
    simpa using this.tendsto z0
  have C0 : 0 ≤ C := (lip0 _).trans hC.self_of_nhds.1
  refine ⟨_, mem_nhdsWithin_of_mem_nhds (t.eventually hC), lip z0 + lip z0⁻¹ + C, by positivity [lip0 z0, lip0 z0⁻¹], fun z hz x => ?_⟩
  have a := cl_of x z0 (c := lip z0 + lip z0⁻¹) (by linarith [lip0 z0⁻¹]) (by linarith [lip0 z0])
  have b := cl_of (x * z0) (z0⁻¹ * z) hz.1 hz.2
  have := cl_trans a b
  simpa [mul_assoc] using this
variable (E) in
def cD : ℝ := Fintype.card (AutomorphicRepresentationsGL.RP E) + 2 * Fintype.card (AutomorphicRepresentationsGL.CP E)
theorem max_zero_log_mul_le {y T : ℝ} (hN : 1 ≤ N) (h0 : 0 ≤ y) (h : y ≤ Real.exp T) (hT : 0 ≤ T) :
    max 0 (Real.log (N * y)) ≤ Real.log N + T := by
  have n0 : (0 : ℝ) < N := by positivity
  have l0 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  refine max_le (by positivity) ?_
  rcases h0.eq_or_lt with rfl | h1
  · simp; positivity
  · rw [Real.log_mul n0.ne' h1.ne']
    have := Real.log_le_log h1 h
    rw [Real.log_exp] at this
    linarith
open LocalHarmonicAnalysis.FlathNumberField in
def dz (s : Fin N → ℝ) : AdelicGeneralLinear E N := tG (aT s : GL (Fin N) (AdeleRingProduct E))
open LocalHarmonicAnalysis.FlathNumberField in
theorem realDiagonalElement_inv (s : Fin N → ℝ) : (dz (E := E) s)⁻¹ = dz (-s) := by
  have : jG ((dz (E := E) s)⁻¹) = aT (-s) := by rw [map_inv, dz, jG_tG_eq_self, aT_inv]
  rw [← tG_jG_eq_self ((dz (E := E) s)⁻¹), this]; rfl
open LocalHarmonicAnalysis.FlathNumberField in
theorem realDiagonalElement_snd (s : Fin N → ℝ) : (dz (E := E) s).2 = 1 := by
  refine Units.ext (Matrix.ext fun a b => ?_)
  show ((aT s : GL (Fin N) (AdeleRingProduct E)).val a b).2 = (1 : Matrix (Fin N) (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) a b
  by_cases h : a = b
  · subst h; simp [aT, LocalHarmonicAnalysis.Red.dU, eU, eA]
  · simp [aT, LocalHarmonicAnalysis.Red.dU, h]
open LocalHarmonicAnalysis.FlathNumberField in
theorem realDiagonalElement_real (s : Fin N → ℝ) (w a b) : ((dz (E := E) s).1.1 w).val a b = if a = b then Real.exp (s a) else 0 := by
  show eR w ((aT s : GL (Fin N) (AdeleRingProduct E)).val a b) = _
  by_cases h : a = b
  · subst h; simp [aT, LocalHarmonicAnalysis.Red.dU, eU, eA, eR]
  · simp [aT, LocalHarmonicAnalysis.Red.dU, h]
open LocalHarmonicAnalysis.FlathNumberField in
theorem realDiagonalElement_complex (s : Fin N → ℝ) (w a b) : ((dz (E := E) s).1.2 w).val a b = if a = b then (Real.exp (s a) : ℂ) else 0 := by
  show eC w ((aT s : GL (Fin N) (AdeleRingProduct E)).val a b) = _
  by_cases h : a = b
  · subst h; simp [aT, LocalHarmonicAnalysis.Red.dU, eU, eA, eC]
  · simp [aT, LocalHarmonicAnalysis.Red.dU, h]
theorem s_le (s : Fin N → ℝ) (a) : s a ≤ ∑ i, |s i| :=
  (le_abs_self _).trans (Finset.single_le_sum (f := fun i => |s i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a))
theorem lipschitz_size_realDiagonalElement (hN : 1 ≤ N) (s : Fin N → ℝ) : lip (dz (E := E) s) ≤ cD E * (Real.log N + ∑ i, |s i|) := by
  set T := ∑ i, |s i|
  have T0 : 0 ≤ T := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have T1 : ∑ i, |(-s) i| = T := by simp [T]
  have l0 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have hR : ∀ w, max 0 (Real.log (N * mxE ((dz (E := E) s).1.1 w)⁻¹.val)) ≤ Real.log N + T := fun w => by
    have e : ((dz (E := E) s).1.1 w)⁻¹ = (dz (E := E) (-s)).1.1 w := by rw [← realDiagonalElement_inv]; rfl
    refine max_zero_log_mul_le hN (MatrixEntryBounds₄.zero_le_maxEntryNorm _) (MatrixEntryBounds₄.maxEntryNorm_le₃ (Real.exp_pos _).le fun a b => ?_) T0
    rw [e, realDiagonalElement_real]
    split_ifs with h
    · rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact Real.exp_le_exp.2 (T1 ▸ s_le _ a)
    · simp [(Real.exp_pos _).le]
  have hC : ∀ w, 2 * max 0 (Real.log (N * mxE ((dz (E := E) s).1.2 w)⁻¹.val)) ≤ 2 * (Real.log N + T) := fun w => by
    have e : ((dz (E := E) s).1.2 w)⁻¹ = (dz (E := E) (-s)).1.2 w := by rw [← realDiagonalElement_inv]; rfl
    refine mul_le_mul_of_nonneg_left (max_zero_log_mul_le hN (MatrixEntryBounds₄.zero_le_maxEntryNorm _) (MatrixEntryBounds₄.maxEntryNorm_le₃ (Real.exp_pos _).le fun a b => ?_) T0) (by norm_num)
    rw [e, realDiagonalElement_complex]
    split_ifs with h
    · rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]; exact Real.exp_le_exp.2 (T1 ▸ s_le _ a)
    · simp [(Real.exp_pos _).le]
  have hF : ∀ v : Pl E, max 0 (Real.log (mxE ((GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) (dz (E := E) s).2)⁻¹).val)) = 0 := fun v => by
    rw [realDiagonalElement_snd, map_one, inv_one]
    refine max_eq_left (Real.log_nonpos (MatrixEntryBounds₄.zero_le_maxEntryNorm _) (MatrixEntryBounds₄.maxEntryNorm_le₃ zero_le_one fun a b => ?_))
    by_cases h : a = b
    · subst h; simp
    · simp [h]
  unfold lip
  simp only [hF, finsum_zero, add_zero]
  have a1 := Finset.sum_le_card_nsmul Finset.univ _ _ fun w _ => hR w
  have a2 := Finset.sum_le_card_nsmul Finset.univ _ _ fun w _ => hC w
  simp only [nsmul_eq_mul, Finset.card_univ] at a1 a2
  unfold cD
  nlinarith
theorem qv_dz_mul_le {Z : Set (AdelicGeneralLinear E N)} (hZ : IsCompact Z) (hN : 1 ≤ N) : ∃ B₀ B₁ : ℝ, 0 ≤ B₁ ∧ ∀ (s : Fin N → ℝ), ∀ z ∈ Z, ∀ i,
    halfPolygonVector deg2 (dz s * z) i ≤ B₀ + B₁ * ∑ i, |s i| := by
  obtain ⟨c, c0, hc⟩ := cl_cpt hZ
  have d0 : 0 ≤ cD E := by unfold cD; positivity
  refine ⟨(⨆ i, halfPolygonVector deg2 (1 : AdelicGeneralLinear E N) i) + 4 * c * N + 8 * cD E * Real.log N * N, 8 * cD E * N, by positivity, fun s z hz i => ?_⟩
  have a := abs_le.1 ((hc z hz (dz s)).abs_halfPolygonVector_sub_le (h2 := deg2) c0 i)
  have l1 := lipschitz_size_realDiagonalElement (E := E) hN s
  have l2 := lipschitz_size_realDiagonalElement (E := E) hN (-s)
  rw [← realDiagonalElement_inv] at l2
  have T1 : ∑ i, |(-s) i| = ∑ i, |s i| := by simp
  rw [T1] at l2
  have b := cl_of (1 : AdelicGeneralLinear E N) (dz s) (c := lip (dz s) + lip (dz s)⁻¹) (by linarith [lip0 (dz (E := E) s)⁻¹]) (by linarith [lip0 (dz (E := E) s)])
  rw [one_mul] at b
  have b2 := abs_le.1 (b.abs_halfPolygonVector_sub_le (h2 := deg2) (add_nonneg (lip0 _) (lip0 _)) i)
  have q1 : halfPolygonVector deg2 (1 : AdelicGeneralLinear E N) i ≤ ⨆ i, halfPolygonVector deg2 (1 : AdelicGeneralLinear E N) i := le_ciSup (Set.finite_range _).bddAbove i
  have n0 : (0 : ℝ) ≤ N := by positivity
  nlinarith [mul_le_mul_of_nonneg_right (add_le_add l1 l2) n0]
theorem pow_exp (B₀ B₁ : ℝ) {κ : ℝ} (hκ : 0 < κ) (h1 : 0 ≤ B₁) (m : ℕ) : ∃ M : ℝ, ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → y ≤ B₀ + B₁ * x →
    y ^ m ≤ M * Real.exp (κ * x) := by
  set L := |B₀| + B₁ / κ
  have L0 : 0 ≤ L := by positivity
  refine ⟨L ^ m * (m.factorial * Real.exp 1), fun x y x0 y0 h => ?_⟩
  have a : y ≤ L * (1 + κ * x) := h.trans (by
    have : L * (1 + κ * x) = |B₀| + |B₀| * κ * x + B₁ / κ + B₁ * x := by
      simp only [L]; field_simp; ring
    rw [this]
    have p := mul_nonneg (mul_nonneg (abs_nonneg B₀) hκ.le) x0
    have q := div_nonneg h1 hκ.le
    linarith [le_abs_self B₀])
  have b : (1 + κ * x) ^ m ≤ m.factorial * Real.exp (1 + κ * x) := by
    have := Real.pow_div_factorial_le_exp (1 + κ * x) (by positivity) m
    rwa [div_le_iff₀' (by positivity)] at this
  calc y ^ m ≤ (L * (1 + κ * x)) ^ m := pow_le_pow_left₀ y0 a m
    _ = L ^ m * (1 + κ * x) ^ m := mul_pow _ _ _
    _ ≤ L ^ m * (m.factorial * Real.exp (1 + κ * x)) := mul_le_mul_of_nonneg_left b (by positivity)
    _ = _ := by rw [Real.exp_add]; ring
end UnitaryTraceFormula.ArchimedeanDiagonalIntegration
end
end
