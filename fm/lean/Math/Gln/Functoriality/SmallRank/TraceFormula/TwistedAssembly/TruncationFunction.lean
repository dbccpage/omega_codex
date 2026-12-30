import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalSpectrum.Periodisation
import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.NormalisedPolygon
import Gln.Functoriality.SmallRank.Lattices.AdelicLatticeDegree.Duality
import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.EmptyLevel
import Gln.Functoriality.SmallRank.TraceFormula.TwistedUnfolding.WeightedIntegral
import Gln.Functoriality.SmallRank.TraceFormula.TwistedSpectralSide.NormalHeckeOperators
import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.ConeHomotopy
import Gln.Functoriality.SmallRank.TraceFormula.GlobalCochains.TraceIdentity
import Gln.Functoriality.SmallRank.TraceFormula.GlobalCochains.KernelCommutation
section
open NumberField Matrix Module MeasureTheory Filter Topology
open UnitaryBaseChange.MatrixLatticeDatum
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace TruncationThetaInvariance
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n N : ℕ}

theorem longestElement_mem_unitary : w0 ℂ N ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin N) := by
  refine Subgroup.subset_closure ?_
  show (w0 ℂ N).valᴴ * (w0 ℂ N).val = 1
  have e : (w0 ℂ N).valᴴ = (w0 ℂ N).val := by
    ext a b
    show star (ReversalMatrix₆ ℂ N b a) = ReversalMatrix₆ ℂ N a b
    have c : (b = a.rev) ↔ (a = b.rev) := ⟨fun h => by rw [h, Fin.rev_rev], fun h => by rw [h, Fin.rev_rev]⟩
    simp only [ReversalMatrix₆, Matrix.submatrix_apply, id, Matrix.one_apply, eq_comm]
    split_ifs with h1 h2 h2
    · simp
    · exact absurd (c.1 h1) h2
    · exact absurd (c.2 h2) h1
    · simp
  rw [e]
  exact congrArg Units.val (w0_mul_self (R := ℂ) (N := N))

theorem rr0_mem_KA : UnitaryTraceFormula.MatrixAlgebraLatticeDatum.rr0 E n ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic E (n + 1) :=
  Subgroup.subset_closure ⟨fun w => (FundamentalDomainFolding.no_real w).elim, fun w => by
    rw [EmptyLevelBound.rr0_complexPlace_eq_w0]; exact longestElement_mem_unitary, fun v => by
    rw [EmptyLevelBound.finitePart_eq_antidiagonal]; exact AutomorphicRepresentationsGL.Loc.mem_Kf.1 EmptyLevelBound.w0_KF v⟩

theorem perp_bot : antidiagonalPerp (⊥ : Submodule E (Fin N → E)) = ⊤ :=
  eq_top_iff.2 fun v _ w hw => by
    rw [(Submodule.mem_bot E).1 hw]
    simp

theorem degree_twistInvolution_top (h : DegreeSupermodularNorthcott) (x : AutomorphicRepresentationsGL.GA E (Fin N)) : deg (thJ x) ⊤ = - deg x ⊤ := by
  have a := dual E N x ⊥
  rw [perp_bot, (h E N x).1] at a
  linarith

theorem polygon_twistInvolution (h : DegreeSupermodularNorthcott) (hN : 1 ≤ N) (x : AutomorphicRepresentationsGL.GA E (Fin N)) {k : ℕ} (hk : k ≤ N) :
    pol h (thJ x) k = pol h x (N - k) := by
  have hd : Dual (adelicDegreeFunction h x) (adelicDegreeFunction h (thJ x)) antidiagonalPerp :=
    ⟨AntidiagonalForm.antidiagonalPerp_antidiagonalPerp, fun W W' => AntidiagonalForm.antidiagonalPerp_antitone, AntidiagonalForm.finrank_antidiagonalPerp_add_finrank, fun W => dual E N x W⟩
  have fr : finrank E (Fin N → E) = N := Module.finrank_fin_fun E
  have p := MaximalDegreePolygon.p_dual hd (k := k) (by rw [fr]; exact hk)
  rw [fr] at p
  unfold pol
  rw [p, degree_twistInvolution_top h x]
  show _ - deg x ⊤ - _ = _
  have n0 : (N : ℝ) ≠ 0 := by positivity
  rw [Nat.cast_sub hk]
  field_simp
  ring

theorem polygon_hermitianTwist (h : DegreeSupermodularNorthcott) (x : AutomorphicRepresentationsGL.GA E (Fin (n + 1))) {k : ℕ} (hk : k ≤ n + 1) :
    pol h (UnitaryTraceFormula.thH E n x) k = pol h x (n + 1 - k) := by
  rw [EmptyLevelBound.hermitianInvolution_eq_conj, WeightedUnfolding.pol_K deg1 h _ (inv_mem rr0_mem_KA)]
  show pol h (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ (w0 E (n + 1)) * thJ x) k = _
  rw [FiniteTestFunction₂.pol_rat h _ _ hk, polygon_twistInvolution h (by omega) x hk]

theorem qv_thH_eq (h : DegreeSupermodularNorthcott) (x : AutomorphicRepresentationsGL.GA E (Fin (n + 1))) (i : Fin ((n + 1) / 2)) :
    halfPolygonVector h (UnitaryTraceFormula.thH E n x) i = halfPolygonVector h x i := by
  have hi := i.2
  unfold halfPolygonVector
  rw [polygon_hermitianTwist h x (by omega), polygon_hermitianTwist h x (by omega), show n + 1 - (n + 1 - ((i : ℕ) + 1)) = (i : ℕ) + 1 by omega]
  ring

theorem truncationFunction_hermitianTwist (h : DegreeSupermodularNorthcott) (χ : ℝ → ℝ) (T : ℝ) (x : AutomorphicRepresentationsGL.GA E (Fin (n + 1))) :
    FT h χ T (UnitaryTraceFormula.thH E n x) = FT h χ T x := by
  unfold FT
  exact Finset.prod_congr rfl fun i _ => by rw [qv_thH_eq]

end TruncationThetaInvariance
end C
namespace S
open UnitaryBaseChange UnitaryTraceFormula
attribute [local instance] complexPlaceLinearOrder
theorem truncationFunctionFacts_holds : TruncationFunctionFacts := by
  intro E _ _ n d h2 χ hχ T hT
  have fp := C.truncationInvariantCompactSupport_holds E n h2 χ hχ T (by linarith)
  obtain ⟨h1, h2', h3, Ω, hΩ, h4⟩ := fp
  exact ⟨fun x => (h3 x).1, fun x => (h3 x).2, h2', h1, fun x => C.TruncationThetaInvariance.truncationFunction_hermitianTwist h2 χ T x, Ω, hΩ, h4⟩
end S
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
attribute [local instance] complexPlaceLinearOrder
namespace S
theorem kernelTestFunctionFacts_holds : KernelTestFunctionFacts := by
  intro E _ _ n d l μ hμ _ _ J _ V u φ _ _ _ _ hφ P c S Φ' Φ'' ηS a hS h' h''
  have := hμ
  have := BumpSmoothing.gc_right μ
  have := d.lgF
  have := d.hf
  have lccE : ∀ {f : SimpleTraceFormula.GF E (n + 1) → ℂ}, SimpleTraceFormula.IsLocallyConstantCompactSupport₂ f → SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (f ∘ e0 E (n + 1)) := fun h =>
    ⟨h.1.comp_continuous (e0 E (n + 1)).continuous, h.2.comp_homeomorph (e0 E (n + 1)).toHomeomorph⟩
  have lccH : ∀ m : ℕ, SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (hP V (P ^ m) φ) := fun m => by
    obtain ⟨ι, f, cc, b, h⟩ := TwistedTraceFormula.S.CompactIdempotent.hP_tr (P ^ m)
    rw [h]
    have := (HeckeMultiplicativity₂.LC (SimpleTraceFormula.GF E (n + 1))).sum_mem (t := Finset.univ)
      (f := fun i => cc i • fun y => φ (y * b i)) fun i _ => (HeckeMultiplicativity₂.LC _).smul_mem _ (HeckeMultiplicativity₂.locallyConstantCompact_comp_mul_right hφ.testFnLocallyConstantCompactSupport _)
    have e : (fun y => ∑ i, cc i * φ (y * b i)) = ∑ i, cc i • fun y => φ (y * b i) := by
      funext y
      simp [Finset.sum_apply]
    rw [e]
    exact this
  refine ⟨lccE hφ.testFnLocallyConstantCompactSupport, fun m => ?_⟩
  have hI : ∀ i, IsHomotopicToOne (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) μ ((fun A' => kernelConvolution₂ μ (S i) A')^[a * m] (S i)) := fun i =>
    HomotopyToIdentity.ht1_iter μ ⟨(hS i).2.1, (hS i).2.2.1⟩ _
  have hC : ∀ i, IsHomotopicToOne (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) μ (kernelConvolution₂ μ ((fun A' => kernelConvolution₂ μ (S i) A')^[a * m] (S i)) (Φ'' i)) := fun i =>
    HomotopyToIdentity.ht1_conv μ (hI i) (h'' i)
  exact ⟨fun i => (hC i).1.1, lccE (lccH m), lccH m, fun i => HomotopyToIdentity.ht1_conv μ (h' i) (hC i)⟩
end S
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
attribute [local instance] complexPlaceLinearOrder
namespace S
theorem of_heckeConvolutionIdentity (hH : HeckeConvolutionIdentity) : C4G :=
  c4G_of UnitaryTraceFormula.InvariantMultiplierCommutation.twistingIsometryFacts' squareRootMultiplicationOperators₂ truncationFunctionFacts_holds supertraceAdjointFacts_holds kernelTestFunctionFacts_holds boundedOperatorCommutations_holds hH
end S
end TwistedTraceFormula
end
end
