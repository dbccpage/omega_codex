import Gln.Functoriality.SmallRank.LieTheory.PerelomovPopov.GelfandWords
import Gln.Functoriality.SmallRank.TraceFormula.GlobalCochains.BoundedOperators
import Gln.Functoriality.SmallRank.TraceFormula.GlobalCochains.ApproximateIdentity
import Gln.Functoriality.SmallRank.TraceFormula.TwistedSpectralSide.CuspidalData
import Gln.Functoriality.SmallRank.LFunctions.Asai.DualsAndTwists
import Gln.Functoriality.SmallRank.LFunctions.Asai.TensorProductMain
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.Parameters
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanTemperedness.HeckeInfinityType
import Mathlib
import Gln.Functoriality.SmallRank.TraceFormula.TwistedSpectralSide.DeterminantTwists
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.HeckePolynomialLimits
import Gln.Functoriality.SmallRank.Assembly.SimpleTraceFormula.BaseChangeIdentity
import Gln.Functoriality.SmallRank.TraceFormula.MatrixLatticeDatum.CuspidalClosure
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalSpectrum.Main
import Gln.Functoriality.SmallRank.TraceFormula.GlobalCochains.CommutingFamily
import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.InvariantFamilies
import Gln.Functoriality.SmallRank.TraceFormula.TwistedSpectralSide.IteratedConstantTerms
import Gln.Functoriality.SmallRank.Adeles.ReductionTheory.ProductFormulaRings
import Gln.Functoriality.SmallRank.TraceFormula.TwistedSpectralSide.LocalInduction
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.RealStandardModules
import Gln.Functoriality.SmallRank.TraceFormula.GlobalCochains.KernelEntries
import Gln.Functoriality.SmallRank.RealGroups.SymmetricSpaces.Products
import Gln.Functoriality.SmallRank.TraceFormula.GlobalCochains.DiagonalBlockSum
import Gln.Functoriality.SmallRank.RealGroups.UnitaryCohomology.ProductLaplacians
import Gln.Functoriality.SmallRank.TraceFormula.GlobalCochains.CuspidalTrace
import Gln.Functoriality.SmallRank.TraceFormula.GeneralisedEigenfunctions.PointwiseOperators
import Gln.Functoriality.SmallRank.TraceFormula.TwistedSpectralSide.NormalHeckeOperators
import Gln.Functoriality.SmallRank.LieTheory.PerelomovPopov.GeneratingIdentity
import Gln.Functoriality.SmallRank.LieTheory.PerelomovPopov.Injectivity
import Gln.Functoriality.SmallRank.LieTheory.PerelomovPopov.LeviCentre
import Gln.Functoriality.SmallRank.TraceFormula.GeneralisedEigenfunctions.Reduction
import Gln.Functoriality.SmallRank.TraceFormula.TwistedSpectralSide.SpectralBound
import Gln.Functoriality.SmallRank.TraceFormula.GlobalCochains.TraceIdentity
import Gln.Functoriality.SmallRank.TraceFormula.TwistedSpectralSide.FixedVectors
import Gln.Functoriality.SmallRank.HarmonicAnalysis.Regularity.ArchimedeanChains
import Gln.Functoriality.SmallRank.HarmonicAnalysis.HilbertSchmidt.TruncatedBound
import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.CountingBound
import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.NormalisedPolygon
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalSpectrum.Periodisation
import Gln.Functoriality.SmallRank.TraceFormula.SpectralSeparation.TraceCalculus
import Gln.Functoriality.SmallRank.LieTheory.PerelomovPopov.EmptyWord
import Gln.Functoriality.SmallRank.HarmonicAnalysis.Regularity.ConvolutionDerivatives
import Gln.Functoriality.SmallRank.HarmonicAnalysis.HilbertSchmidt.WeightedCountingBound
import Gln.Functoriality.SmallRank.HarmonicAnalysis.Regularity.Smoothing
import Gln.Functoriality.SmallRank.HarmonicAnalysis.Regularity.MeanValueInequality
import Gln.Functoriality.SmallRank.Adeles.WeightedCovolume.HeightMoments
import Gln.Functoriality.SmallRank.TraceFormula.TwistedAssembly.TruncationFunction
import Gln.Functoriality.SmallRank.TraceFormula.GeneralisedEigenfunctions.TraceFunctional
import Gln.Functoriality.SmallRank.Analysis.SpectralTheory.CommutingNormalOperators
import Gln.Functoriality.SmallRank.HeckeAlgebras.SphericalOperators.GelfandTrick
import Gln.Functoriality.SmallRank.TraceFormula.GeneralisedEigenfunctions.HeckeOperators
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

set_option maxHeartbeats 4000000 in
theorem S.eigAt_of (hO : S.PlaceKernelOperatorBounded) (hSQ : S.SpectralGelfandKernelExists) (hI2 : S.InvSub2) (hJ : S.JointSpectrumExtends) (hEF : S.EigFn)
    (hIN : S.InfNear) : S.EigAt := by
  intro E _ _ n d l μ hμ hU J hJl
  have hq := fun i : (A0 E n).I => hSQ (n + 1) (Fin (l.d i) × Fin (l.d i)) (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) μ hμ
  choose Q zQ hQK hQs hzK hzr hcl using hq
  have hQZ : S.CoefficientKernelHypotheses l μ Q zQ := ⟨hQK, hQs, hzK, hzr⟩
  have hkq := fun i => hO E n d (fun i => Fin (l.d i) × Fin (l.d i)) μ hμ i (Q i) (S.ker_int (hQK i) hμ)
  choose Kq hKq using hkq
  have hkz := fun ihk : (A0 E n).I × Bool × Fin (n + 2) => hO E n d (fun i => Fin (l.d i) × Fin (l.d i)) μ hμ
    ihk.1 (zQ ihk.1 ihk.2.1 ihk.2.2) (S.ker_int (hzK _ _ _) hμ)
  choose Kz hKz using hkz
  have hKQZ : S.IsGelfandKernelOperatorPair d l μ Q zQ Kq Kz := ⟨hKq, fun i h k c => hKz (i, h, k) c⟩
  obtain ⟨dg, hEF'⟩ := hEF E n d l μ hμ hU J hJl Q zQ hQZ
  refine ⟨dg, fun V hV hVJ R hRR η hη => ?_⟩
  obtain ⟨ρI, hρI, hInf⟩ := hIN E n d l J dg hJl η hη
  have hc2 := fun i => hcl i (ρI / 8) (by positivity)
  choose ρs hρs hcl' using hc2
  obtain ⟨ρ, hρ, hρle⟩ := S.PositiveMinimumRatio.pos_min ρs hρs
  refine ⟨ρ, hρ, fun y hy hre => ?_⟩
  obtain ⟨𝒞, hmem, hcl𝒞, hcm, hinv, hinv'⟩ := hI2 E n d l μ hμ hU J hJl V hV hVJ R hRR Q zQ hQZ Kq Kz hKQZ
  have hpl : ∀ i (a b : ℂ) (z : Bool → Fin (n + 2) → ℂ), (∀ ε > 0, ∃ v, S.IsNoncuspidalInvariantCochain d l J v ∧ ‖v‖ = 1 ∧
      ‖R i v - a • v‖ + ‖Kq i v - b • v‖ + ∑ h, ∑ k, ‖Kz (i, h, k) v - z h k • v‖ < ε) → 1 - ρ ≤ a.re →
      1 / 2 ≤ ‖b‖ ∧ ∀ h k, ‖z h k - cW (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) h false k * b‖ ≤ ρI / 8 := by
    intro i a b z happ hre'
    obtain ⟨π, e, R', hint, hcok, hres, hRe⟩ := hRR i
    refine hcl' i π R' hres a b z (fun ε hε => ?_) (by linarith [hρle i])
    obtain ⟨v, hv, hv1, hv2⟩ := happ ε hε
    refine ⟨e v, (hcok v).1 (hv.1 i), by rw [LinearIsometryEquiv.norm_map, hv1], lt_of_le_of_lt (le_of_eq ?_) hv2⟩
    have nt : ∀ (u w : GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i))) (s : ℂ), ‖e u - s • e w‖ = ‖u - s • w‖ := by
      intro u w s; rw [← map_smul, ← map_sub, LinearIsometryEquiv.norm_map]
    have eR : R' (e v) = e (R i v) := by rw [hRe v, LinearIsometryEquiv.apply_symm_apply]
    have eQ : opF μ π (Q i) (e v) = e (Kq i v) := by rw [hKq, hint (Q i) (S.ker_int (hQK i) hμ) v]
    have eZ : ∀ h (k : Fin (n + 2)), opF μ π (zQ i h k) (e v) = e (Kz (i, h, k) v) := by
      intro h k; rw [hKz (i, h, k), hint _ (S.ker_int (hzK i h k) hμ) v]
    rw [eR, eQ, nt, nt]
    simp only [eZ, nt]
  obtain ⟨M, hMpos, hM⟩ : ∃ M : ℝ, 0 < M ∧ ∀ i h (k : Fin (n + 2)), ‖cW (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) h false k‖ + 1 ≤ M := by
    refine ⟨∑ ihk : (A0 E n).I × Bool × Fin (n + 2), ‖cW (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw ihk.1)) ihk.2.1 false ihk.2.2‖ + 1,
      by positivity, fun i h k => ?_⟩
    have := Finset.single_le_sum (f := fun ihk : (A0 E n).I × Bool × Fin (n + 2) =>
      ‖cW (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw ihk.1)) ihk.2.1 false ihk.2.2‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ (i, h, k))
    simp only at this
    linarith
  set ε : ℝ := min (1 / 4) (min (ρI / (8 * M)) η) with hε
  have hε0 : 0 < ε := by positivity
  have hε4 : ε ≤ 1 / 4 := min_le_left _ _
  have hεM : ε ≤ ρI / (8 * M) := (min_le_right _ _).trans (min_le_left _ _)
  have hεη : ε ≤ η := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨x', w, hw, hT, hZ⟩ := S.PositiveMinimumRatio.core (β := (AutomorphicRepresentationsGL.GA E (Fin (n + 1)) → ℂ) × (Pl E → ℕ → ℂ)) (n + 2) hJ
    (S.IsNoncuspidalInvariantCochain d l J) R (fun p => opFin d _ (hkP d J V (MvPolynomial.X p))) Kq Kz 𝒞 hmem hcl𝒞 hcm hinv hinv'
    (fun i h k => cW (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) h false k) ρ (ρI / 8) hpl
    (fun w x' => Hyp J w.1 ∧ HUm w.1 ∧ KTd dg w.1 ∧
      (∀ v ∈ V, ∀ k ∈ Finset.Icc 1 (n + 1), ∀ a : AutomorphicRepresentationsGL.GA E (Fin (n + 1)),
        hR v k (fun y => w.1 (a.1, y)) a.2 = w.2 v k * w.1 a) ∧
      (∀ p : V × Fin (n + 1), w.2 p.1.1 (p.2 + 1) = x' (Sum.inl p)) ∧
      ∀ i h (k : Fin (n + 2)), k ≠ 0 → gelfandInvariantTrace (eH (if h then -Complex.I else Complex.I) (jP d i)) k w.1 =
        (x' (Sum.inr (Sum.inr (i, h, k))) / x' (Sum.inr (Sum.inl i))) • w.1)
    (fun x hx hne ε' hε' => by
      obtain ⟨x', hx', hxx, F, c, h1, h2, h3, h4, h5, h6⟩ := hEF' V hV hVJ Kq Kz hKQZ x hx hne ε' hε'
      exact ⟨x', hx', hxx, (F, c), h1, h2, h3, h4, h5, h6⟩) y hy hre ε hε0 hε4
  obtain ⟨hw1, hw2, hw3, hw4, hw5, hw6⟩ := hw
  obtain ⟨lam, hAE, hlam⟩ := hInf w.1 hw1 hw2 hw3 (fun i h k hk => ⟨_, hw6 i h k hk, (hZ i h k).trans (by
    have a1 := hM i h k
    have a2 : ε * (8 * M) ≤ ρI := (le_div_iff₀ (by positivity)).1 hεM
    have a3 := norm_nonneg (cW (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) h false k)
    nlinarith)⟩)
  refine ⟨w.1, lam, w.2, hw1, hw2, hw3, hAE, hlam, hw4, fun p => ?_⟩
  rw [hw5 p, norm_sub_rev]
  exact (hT p).le.trans hεη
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

namespace S.SpectralLocalisationGeneral
theorem genC {H I P β : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Fintype I]
    [Fintype P] (hP : ApproximateIdentityCommutant.PseudoJointSpectrum) (C : H → Prop) (𝒞 : Submodule ℂ H) (hmem : ∀ u, u ∈ 𝒞 ↔ C u)
    (R : I → H →L[ℂ] H) (T : P → H →L[ℂ] H) (hcl : IsClosed (𝒞 : Set H))
    (hcn : ∀ i j, ∀ c ∈ 𝒞, Sum.elim R T i (Sum.elim R T j c) = Sum.elim R T j (Sum.elim R T i c) ∧
      Sum.elim R T i (star (Sum.elim R T j) c) = star (Sum.elim R T j) (Sum.elim R T i c))
    (hinv : ∀ i, ∀ c ∈ 𝒞, Sum.elim R T i c ∈ 𝒞) (hinv' : ∀ i, ∀ c ∈ 𝒞, star (Sum.elim R T i) c ∈ 𝒞)
    (G : ℝ → β → Prop) (hG : ∀ η η' w, η ≤ η' → G η w → G η' w) (val : β → P → ℂ)
    (hA : ∀ η : ℝ, 0 < η → ∃ ρ : ℝ, 0 < ρ ∧ ∀ y : I ⊕ P → ℂ,
      (∀ ε > 0, ∃ v, C v ∧ ‖v‖ = 1 ∧ ∑ i, ‖Sum.elim R T i v - y i • v‖ < ε) →
      (∀ i, 1 - ρ ≤ (y (Sum.inl i)).re) → ∃ w, G η w ∧ ∀ p, ‖y (Sum.inr p) - val w p‖ ≤ η)
    (η : ℝ) (hη : 0 < η) : ∃ r₁ δ₀ : ℝ, r₁ < 1 ∧ 0 < δ₀ ∧ ∀ (u : H) (r : I → ℝ) (t : P → ℂ), C u → ‖u‖ = 1 →
      (∀ i, r₁ ≤ r i) → ∑ i, ‖R i u - (r i : ℂ) • u‖ + ∑ p, ‖T p u - t p • u‖ ≤ δ₀ →
      ∃ w, G η w ∧ ∀ p, ‖t p - val w p‖ ≤ η := by
  obtain ⟨ρ, hρ, hA'⟩ := hA (η / 2) (by positivity)
  refine ⟨1 - ρ / 2, min (ρ / 2) (η / 2), by linarith, by positivity, fun u r t hu hn hr hres => ?_⟩
  obtain ⟨y, hy, hyx⟩ := hP H (I ⊕ P) 𝒞 (Sum.elim R T) hcl hcn hinv hinv' u ((hmem u).2 hu) hn
    (Sum.elim (fun i => (r i : ℂ)) t)
  have hsum : ∑ j, ‖Sum.elim R T j u - Sum.elim (fun i => (r i : ℂ)) t j • u‖ =
      ∑ i, ‖R i u - (r i : ℂ) • u‖ + ∑ p, ‖T p u - t p • u‖ := by
    rw [Fintype.sum_sum_type]; rfl
  have hd : ∀ j, ‖y j - Sum.elim (fun i => (r i : ℂ)) t j‖ ≤ min (ρ / 2) (η / 2) := fun j =>
    (hyx j).trans (hsum ▸ hres)
  have hre : ∀ i, 1 - ρ ≤ (y (Sum.inl i)).re := by
    intro i
    have h1 := hd (Sum.inl i)
    have h2 := min_le_left (ρ / 2) (η / 2)
    have h3 := Complex.abs_re_le_norm (y (Sum.inl i) - (r i : ℂ))
    have h4 := hr i
    simp only [Sum.elim_inl, Complex.sub_re, Complex.ofReal_re] at h1 h3
    have h5 := neg_abs_le ((y (Sum.inl i)).re - r i)
    linarith
  obtain ⟨w, hw, hv⟩ := hA' y (fun ε hε => by
      obtain ⟨v, hv, hv1, hv2⟩ := hy ε hε
      exact ⟨v, (hmem v).1 hv, hv1, hv2⟩) hre
  refine ⟨w, hG _ _ _ (by linarith) hw, fun p => ?_⟩
  have e1 := hd (Sum.inr p)
  have e2 := min_le_right (ρ / 2) (η / 2)
  simp only [Sum.elim_inr] at e1
  have e3 := norm_sub_le_norm_sub_add_norm_sub (t p) (y (Sum.inr p)) (val w p)
  rw [norm_sub_rev (t p) (y (Sum.inr p))] at e3
  linarith [hv p]
end S.SpectralLocalisationGeneral

set_option maxHeartbeats 1000000 in
theorem S.eigStep_of_pseudoJointSpectrum (hI : ApproximateIdentityCommutant.InvSubC) (hP : ApproximateIdentityCommutant.PseudoJointSpectrum) (hAt : S.EigAt) : S.EigStep := by
  intro E _ _ n d l μ hμ hU J hJ
  obtain ⟨dg, hA⟩ := hAt E n d l μ hμ hU J hJ
  refine ⟨dg, fun V hV hVJ R hRR η hη => ?_⟩
  obtain ⟨𝒞, hmem, hcl, hcn, hinv, hinv'⟩ := hI E n d l μ hμ hU J hJ V hV hVJ R hRR
  obtain ⟨r₁, δ₀, h1, h2, h3⟩ := S.SpectralLocalisationGeneral.genC
    (β := (AutomorphicRepresentationsGL.GA E (Fin (n + 1)) → ℂ) × ((E →+* ℂ) → Multiset ℂ) × (Pl E → ℕ → ℂ)) hP _ 𝒞 hmem R
    (fun p => opFin d _ (hkP d J V (MvPolynomial.X p))) hcl hcn hinv hinv'
    (fun η w => Hyp J w.1 ∧ HUm w.1 ∧ KTd dg w.1 ∧ (∀ τ, HasGelfandEigenvalues w.1 τ (w.2.1 τ)) ∧
      (∀ τ, ∃ x : Fin (n + 1) → ℂ, w.2.1 τ = Finset.univ.val.map x ∧
        ∀ i, ‖x i + ((l.a τ i : ℂ) + AutomorphicRepresentationsGL.rhoB (n + 1) i)‖ ≤ η) ∧
      (∀ v ∈ V, ∀ k ∈ Finset.Icc 1 (n + 1), ∀ a : AutomorphicRepresentationsGL.GA E (Fin (n + 1)),
        hR v k (fun x => w.1 (a.1, x)) a.2 = w.2.2 v k * w.1 a))
    (fun η η' w hle hw => ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, fun τ => by
      obtain ⟨x, hx, hxc⟩ := hw.2.2.2.2.1 τ
      exact ⟨x, hx, fun i => (hxc i).trans hle⟩, hw.2.2.2.2.2⟩)
    (fun w p => w.2.2 p.1.1 (p.2 + 1))
    (fun η hη => by
      obtain ⟨ρ, hρ, h⟩ := hA V hV hVJ R hRR η hη
      refine ⟨ρ, hρ, fun y hy hre => ?_⟩
      obtain ⟨F, lam, c, h1, h2, h3, h4, h5, h6, h7⟩ := h y hy hre
      exact ⟨(F, lam, c), ⟨h1, h2, h3, h4, h5, h6⟩, h7⟩) η hη
  refine ⟨r₁, δ₀, h1, h2, fun u r t a b c' e f g => ?_⟩
  obtain ⟨w, ⟨k1, k2, k3, k4, k5, k6⟩, k7⟩ := h3 u r t ⟨a, b, c'⟩ e f g
  exact ⟨w.1, w.2.1, w.2.2, k1, k2, k3, k4, k5, k6, k7⟩

end TwistedTraceFormula
end
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl)
set_option linter.unusedSectionVars false
noncomputable section
namespace TwistedTraceFormula.S
namespace IsobaricInfinityTypes
variable {K : CharactersWithLocalConditions.Fld} [NumberField K]
def eR (t : ℝ) : ℝˣ := Units.mk0 (Real.exp t) (Real.exp_ne_zero t)
def eC (t : ℝ) : ℂˣ := Units.mk0 (Complex.exp t) (Complex.exp_ne_zero t)
open Classical in
theorem hecke_aI_eq_prod_re_mul_prod_co (ω : AutomorphicRepresentationsGL.Hecke K) (t : ℝ) :
    ω.χ (AutomorphicRepresentationsGL.aI t) = (∏ w, ω.re w (eR t)) * ∏ w, ω.co w (eC t) := by
  have e : (AutomorphicRepresentationsGL.aI t : AutomorphicRepresentationsGL.IdeleGroup₃ K) = (∏ w, (((Pi.mulSingle w (eR t) : AutomorphicRepresentationsGL.RP K → ℝˣ), (1 : AutomorphicRepresentationsGL.CP K → ℂˣ)),
      (1 : (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ))) * ∏ w, (((1 : AutomorphicRepresentationsGL.RP K → ℝˣ), (Pi.mulSingle w (eC t) : AutomorphicRepresentationsGL.CP K → ℂˣ)), (1 : (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ)) := by
    refine Prod.ext (Prod.ext ?_ ?_) ?_ <;>
      simp [Prod.fst_prod, Prod.snd_prod, Finset.univ_prod_mulSingle] <;> rfl
  rw [e, map_mul, map_prod, map_prod]; rfl
theorem loc_R (ω : AutomorphicRepresentationsGL.Hecke K) (w : AutomorphicRepresentationsGL.RP K) : ∃ c : ℂ, (∀ t : ℝ, (ω.re w (eR t) : ℂ) = Complex.exp (t * c)) ∧
    ω.cusp.inf w.1.embedding = {c} := by
  obtain ⟨e, t', x, hx⟩ := AutomorphicRepresentationsGL.char_real _ (ω.re_cont w)
  refine ⟨x + t' * Complex.I, fun t => ?_, ?_⟩
  · rw [hx]; exact AutomorphicRepresentationsGL.CM.realChar_exp _ _ _
  · have hr : (InfinitePlace.mk w.1.embedding).IsReal := by rw [InfinitePlace.mk_embedding]; exact w.2
    have hw : (⟨_, hr⟩ : AutomorphicRepresentationsGL.RP K) = w := Subtype.ext (InfinitePlace.mk_embedding _)
    rw [AutomorphicRepresentationsGL.Cusp.inf, dif_pos hr, hw, AutomorphicRepresentationsGL.Hecke.parR_cusp LocalCoefficients.locInf ω w e t' x hx]
    simp [AutomorphicRepresentationsGL.pz, AutomorphicRepresentationsGL.restrictRealParameterToComplex]
theorem loc_C (ω : AutomorphicRepresentationsGL.Hecke K) (w : AutomorphicRepresentationsGL.CP K) : ∃ k : ℤ, ∃ u : ℂ,
    (∀ t : ℝ, (ω.co w (eC t) : ℂ) = Complex.exp (t * (2 * u))) ∧ ω.cusp.inf w.1.embedding = {u + (k : ℂ) / 2} ∧
    ω.cusp.inf (ComplexEmbedding.conjugate w.1.embedding) = {u - (k : ℂ) / 2} := by
  obtain ⟨k, u, hp, hc⟩ := AutomorphicRepresentationsGL.Hecke.exists_complexParam_cusp LocalCoefficients.locInf ω w
  have hm : InfinitePlace.mk (ComplexEmbedding.conjugate w.1.embedding) = w.1 := by
    rw [InfinitePlace.mk_conjugate_eq, InfinitePlace.mk_embedding]
  have hnr : ¬ w.1.IsReal := InfinitePlace.not_isReal_iff_isComplex.2 w.2
  refine ⟨k, u, fun t => by rw [hc]; exact ArchimedeanWhittakerTheory.CuspWhittakerInjectivity.complexQuasiCharacter_exp k u t, ?_, ?_⟩
  · have hr : ¬ (InfinitePlace.mk w.1.embedding).IsReal := by rw [InfinitePlace.mk_embedding]; exact hnr
    have hw : (⟨_, InfinitePlace.not_isReal_iff_isComplex.1 hr⟩ : AutomorphicRepresentationsGL.CP K) = w :=
      Subtype.ext (InfinitePlace.mk_embedding _)
    rw [AutomorphicRepresentationsGL.Cusp.inf, dif_neg hr, if_pos (by rw [InfinitePlace.mk_embedding]), hw, hp]; simp [AutomorphicRepresentationsGL.pz]
  · have hr : ¬ (InfinitePlace.mk (ComplexEmbedding.conjugate w.1.embedding)).IsReal := by rw [hm]; exact hnr
    have hw : (⟨_, InfinitePlace.not_isReal_iff_isComplex.1 hr⟩ : AutomorphicRepresentationsGL.CP K) = w := Subtype.ext hm
    have hne : ComplexEmbedding.conjugate w.1.embedding ≠
        (InfinitePlace.mk (ComplexEmbedding.conjugate w.1.embedding)).embedding := by
      rw [hm]; intro h; exact hnr (InfinitePlace.isReal_iff.2 (ComplexEmbedding.isReal_iff.2 h))
    rw [AutomorphicRepresentationsGL.Cusp.inf, dif_neg hr, if_neg hne, hw, hp]; simp [AutomorphicRepresentationsGL.antiholomorphicExponents]
open ComplexEmbedding in
theorem cen_sum {m : ℕ} (π : AutomorphicRepresentationsGL.Cusp K (Fin m)) {s : ℂ} (hs : AutomorphicRepresentationsGL.Cen π.1 s) :
    s = ∑ w : AutomorphicRepresentationsGL.RP K, (π.inf w.1.embedding).sum +
      ∑ w : AutomorphicRepresentationsGL.CP K, ((π.inf w.1.embedding).sum + (π.inf (conjugate w.1.embedding)).sum) := by
  obtain ⟨ω, hω⟩ := π.exists_cc
  obtain ⟨φ, hφ, g, h0⟩ := π.exists_ne
  have h1 : ∀ t : ℝ, (ω.χ (AutomorphicRepresentationsGL.aI t) : ℂ) = Complex.exp (s * t) := fun t =>
    mul_right_cancel₀ h0 ((hω φ hφ _ g).symm.trans (hs φ hφ t g))
  choose cR hcR hiR using loc_R ω
  choose kC uC hcC hi1 hi2 using loc_C ω
  have eR' : ∀ w : AutomorphicRepresentationsGL.RP K, cR w = (π.inf w.1.embedding).sum := fun w =>
    Multiset.singleton_inj.1 ((hiR w).symm.trans (CyclicBaseChange.A.UnitaryCuspFormDual.inf_cc hω _))
  have e1 : ∀ w : AutomorphicRepresentationsGL.CP K, uC w + (kC w : ℂ) / 2 = (π.inf w.1.embedding).sum := fun w =>
    Multiset.singleton_inj.1 ((hi1 w).symm.trans (CyclicBaseChange.A.UnitaryCuspFormDual.inf_cc hω _))
  have e2 : ∀ w : AutomorphicRepresentationsGL.CP K, uC w - (kC w : ℂ) / 2 = (π.inf (conjugate w.1.embedding)).sum := fun w =>
    Multiset.singleton_inj.1 ((hi2 w).symm.trans (CyclicBaseChange.A.UnitaryCuspFormDual.inf_cc hω _))
  have key : ∀ t : ℝ, Complex.exp (t * s) =
      Complex.exp (t * (∑ w, cR w + ∑ w, 2 * uC w)) := fun t => by
    rw [mul_comm, ← h1, hecke_aI_eq_prod_re_mul_prod_co, Units.val_mul, Units.coe_prod, Units.coe_prod,
      Finset.prod_congr rfl (fun w _ => hcR w t), Finset.prod_congr rfl (fun w _ => hcC w t),
      ← Complex.exp_sum, ← Complex.exp_sum, ← Complex.exp_add, mul_add, Finset.mul_sum, Finset.mul_sum]
  rw [CyclicBaseChange.A.UnitaryCuspFormDual.exp_eq key]
  congr 1
  · exact Finset.sum_congr rfl fun w _ => eR' w
  · exact Finset.sum_congr rfl fun w _ => by rw [← e1, ← e2]; ring
theorem norm_multiset_sum_le_card_mul₂ (s : Multiset ℂ) (C : ℝ) (h : ∀ x ∈ s, ‖x‖ ≤ C) : ‖s.sum‖ ≤ Multiset.card s * C := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.sum_cons, Multiset.card_cons]; push_cast
    calc ‖a + s.sum‖ ≤ ‖a‖ + ‖s.sum‖ := norm_add_le _ _
      _ ≤ C + Multiset.card s * C := add_le_add (h a (Multiset.mem_cons_self _ _))
          (ih fun x hx => h x (Multiset.mem_cons_of_mem hx))
      _ = _ := by ring
theorem card_inf (t1 : TwInf) {m : ℕ} (hm : 0 < m) (π : AutomorphicRepresentationsGL.Cusp K (Fin m)) (τ : K →+* ℂ) :
    Multiset.card (π.inf τ) = m := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨x, hx⟩ := π.exists_unitary
  have := CyclicBaseChange.L.UnitaryCuspFormChoice.card_inf (⟨⟨m, π.twAbs x⟩, hm, hx⟩ : AutomorphicRepresentationsGL.UC K) τ
  rwa [t1 K m π x τ hm, Multiset.card_map] at this
end IsobaricInfinityTypes
open ComplexEmbedding in
theorem twBd_of (t1 : TwInf) : TwBd := by
  intro K _ m C₀ hm
  refine ⟨C₀, fun π hb => ?_⟩
  obtain ⟨s, hs⟩ := π.2.1
  have hd : (0 : ℝ) < AutomorphicRepresentationsGL.dK K := by exact_mod_cast AutomorphicRepresentationsGL.dK_pos
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have bτ : ∀ τ, ‖(π.inf τ).sum‖ ≤ m * C₀ := fun τ => by
    have := IsobaricInfinityTypes.norm_multiset_sum_le_card_mul₂ _ C₀ (hb τ); rwa [IsobaricInfinityTypes.card_inf t1 hm] at this
  have hsb : ‖s‖ ≤ AutomorphicRepresentationsGL.dK K * (m * C₀) := by
    rw [IsobaricInfinityTypes.cen_sum π hs]
    have r1 : ‖∑ w : AutomorphicRepresentationsGL.RP K, (π.inf w.1.embedding).sum‖ ≤ Fintype.card (AutomorphicRepresentationsGL.RP K) * (m * C₀) := by
      refine (norm_sum_le _ _).trans ?_
      simpa using Finset.sum_le_sum fun (w : AutomorphicRepresentationsGL.RP K) (_ : w ∈ Finset.univ) => bτ w.1.embedding
    have r2 : ‖∑ w : AutomorphicRepresentationsGL.CP K, ((π.inf w.1.embedding).sum + (π.inf (conjugate w.1.embedding)).sum)‖ ≤
        Fintype.card (AutomorphicRepresentationsGL.CP K) * (2 * (m * C₀)) := by
      refine (norm_sum_le _ _).trans ?_
      have := Finset.sum_le_sum fun w (_ : w ∈ (Finset.univ : Finset (AutomorphicRepresentationsGL.CP K))) =>
        (norm_add_le _ _).trans (add_le_add (bτ w.1.embedding) (bτ (conjugate w.1.embedding)))
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
      linarith
    refine (norm_add_le _ _).trans ?_
    have e : (AutomorphicRepresentationsGL.dK K : ℝ) = Fintype.card (AutomorphicRepresentationsGL.RP K) + 2 * Fintype.card (AutomorphicRepresentationsGL.CP K) := by
      simp [AutomorphicRepresentationsGL.dK]
    rw [e]; nlinarith
  refine ⟨s / (m * AutomorphicRepresentationsGL.dK K), ?_, ?_⟩
  · rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast, div_le_iff₀ (by positivity)]
    nlinarith
  · have := π.cen_twAbs (-(s / (m * AutomorphicRepresentationsGL.dK K))) hs
    have e : s + (Fintype.card (Fin m) : ℂ) * (-(s / (m * AutomorphicRepresentationsGL.dK K)) * AutomorphicRepresentationsGL.dK K) = 0 := by
      have : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
      have : (AutomorphicRepresentationsGL.dK K : ℂ) ≠ 0 := by exact_mod_cast AutomorphicRepresentationsGL.dK_pos.ne'
      rw [Fintype.card_fin]; field_simp; ring
    rwa [e] at this
end TwistedTraceFormula.S
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace TwistedTraceFormula.S
theorem dataComp' (h1 : FinCuspD) (t1 : TwInf) : DataComp' := dataComp'_of h1 (twBd_of t1) t1 twLvlD
end TwistedTraceFormula.S
end
end
section
open Filter Topology
namespace TwistedTraceFormula.S.TwistedCuspidalDatumBounds
theorem pigeon {β : Type} [Finite β] (c : ℕ → β) : ∃ (b : β) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ k, c (φ k) = b := by
  obtain ⟨b, hb⟩ := Finite.exists_infinite_fiber c
  have hs : {k | c k = b}.Infinite := Set.infinite_coe_iff.1 hb
  exact ⟨b, Nat.nth (fun k => c k = b), Nat.nth_strictMono hs, fun k => Nat.nth_mem_of_infinite hs k⟩
theorem lift {α β : Type} (T : β → α) (P : β → Prop) (B : Multiset α) (h : ∀ x ∈ B, ∃ p, P p ∧ x = T p) :
    ∃ M : Multiset β, M.map T = B ∧ ∀ p ∈ M, P p := by
  induction B using Multiset.induction_on with
  | empty => exact ⟨0, rfl, by simp⟩
  | cons a s ih =>
    obtain ⟨M, h1, h2⟩ := ih fun x hx => h x (Multiset.mem_cons_of_mem hx)
    obtain ⟨p, hp, rfl⟩ := h a (Multiset.mem_cons_self _ _)
    refine ⟨p ::ₘ M, by simp [h1], fun q hq => ?_⟩
    rcases Multiset.mem_cons.1 hq with rfl | hq
    · exact hp
    · exact h2 q hq
theorem shape {F α : Type} [Finite F] (T : F → ℂ → α) (C : ℝ) (N : ℕ) (B : ℕ → Multiset α)
    (hc : ∀ k, Multiset.card (B k) ≤ N) (h : ∀ k, ∀ x ∈ B k, ∃ f z, ‖z‖ ≤ C ∧ x = T f z) :
    ∃ (m : ℕ) (g : Fin m → F) (φ : ℕ → ℕ) (z : ℕ → Fin m → ℂ), StrictMono φ ∧ (∀ k i, ‖z k i‖ ≤ C) ∧
      ∀ k, B (φ k) = Finset.univ.val.map fun i => T (g i) (z k i) := by
  have h1 : ∀ k, ∃ l : List (F × ℂ), ((l : Multiset (F × ℂ)).map fun p => T p.1 p.2) = B k ∧ ∀ p ∈ l, ‖p.2‖ ≤ C := fun k => by
    obtain ⟨M, e, b⟩ := lift (fun p : F × ℂ => T p.1 p.2) (fun p => ‖p.2‖ ≤ C) (B k) fun x hx => by
      obtain ⟨f, z, hz, rfl⟩ := h k x hx
      exact ⟨(f, z), hz, rfl⟩
    exact ⟨M.toList, by rw [Multiset.coe_toList]; exact e, fun p hp => b p (Multiset.mem_toList.1 hp)⟩
  choose l hl hb using h1
  have hlen : ∀ k, (l k).length ≤ N := fun k => by
    have := hc k
    rw [← hl k] at this
    simpa using this
  have : Finite {L : List F | L.length ≤ N} := (List.finite_length_le F N).to_subtype
  obtain ⟨⟨L, hLm⟩, φ, hφ, hL⟩ := pigeon (fun k => (⟨(l k).map Prod.fst, by simpa using hlen k⟩ : {L : List F | L.length ≤ N}))
  have hL' : ∀ k, (l (φ k)).map Prod.fst = L := fun k => congrArg Subtype.val (hL k)
  have hq : ∀ k, (l (φ k)).length = L.length := fun k => by
    rw [← hL' k]; simp
  refine ⟨L.length, fun i => L[i.1], φ, fun k i => ((l (φ k))[i.1]'((hq k).symm ▸ i.2)).2, hφ,
    fun k i => hb _ _ (List.getElem_mem _), fun k => ?_⟩
  rw [← hl (φ k), Fin.univ_val_map, Multiset.map_coe]
  congr 1
  refine List.ext_getElem (by simp [hq k]) fun i a b => ?_
  have e : L[i]'(by simpa using b) = ((l (φ k))[i]'(by simpa using a)).1 := by
    have := List.getElem_of_eq (hL' k).symm (by simpa using b : i < L.length)
    simpa using this
  simp [e]
theorem multiset_map_eq_of_tendsto {α ι : Type} [Fintype ι] (S : Multiset α) (h : ℕ → α → ℂ) (h0 : α → ℂ) (x : ℕ → ι → ℂ) (t : ι → ℂ)
    (hh : ∀ s, Tendsto (fun k => h k s) atTop (𝓝 (h0 s))) (hx : ∀ i, Tendsto (fun k => x k i) atTop (𝓝 (t i)))
    (e : ∀ k, S.map (h k) = Finset.univ.val.map (x k)) : S.map h0 = Finset.univ.val.map t := by
  have key : ∀ c : ℂ, (S.map fun s => c - h0 s).prod = (Finset.univ.val.map fun i => c - t i).prod := fun c => by
    have e2 : ∀ k, (S.map fun s => c - h k s).prod = (Finset.univ.val.map fun i => c - x k i).prod := fun k => by
      have := congrArg (fun M => (M.map fun y => c - y).prod) (e k)
      simpa [Multiset.map_map, Function.comp_def] using this
    refine tendsto_nhds_unique (f := fun k => (S.map fun s => c - h k s).prod) (l := atTop)
      (tendsto_multiset_prod S fun s _ => tendsto_const_nhds.sub (hh s)) ?_
    simp_rw [e2]
    exact tendsto_multiset_prod _ fun i _ => tendsto_const_nhds.sub (hx i)
  have hp : ((S.map h0).map fun a => (Polynomial.X - Polynomial.C a : Polynomial ℂ)).prod =
      ((Finset.univ.val.map t).map fun a => (Polynomial.X - Polynomial.C a : Polynomial ℂ)).prod :=
    Polynomial.funext fun c => by
      simpa [Polynomial.eval_multiset_prod, Polynomial.eval_prod, Multiset.map_map, Function.comp_def] using key c
  rw [← Polynomial.roots_multiset_prod_X_sub_C (S.map h0), hp, Polynomial.roots_multiset_prod_X_sub_C]
theorem esymm_lim {α : Type} (S : Multiset α) (h : ℕ → α → ℂ) (h0 : α → ℂ)
    (hh : ∀ s, Tendsto (fun k => h k s) atTop (𝓝 (h0 s))) (m : ℕ) :
    Tendsto (fun k => (S.map (h k)).esymm m) atTop (𝓝 ((S.map h0).esymm m)) := by
  simp only [Multiset.esymm, Multiset.powersetCard_map, Multiset.map_map, Function.comp_def]
  exact tendsto_multiset_sum _ fun u _ => tendsto_multiset_prod _ fun s _ => hh s
theorem bind_pairs {m : ℕ} (D : Fin m → Multiset ℂ) (u : Fin m → ℂ → ℂ) :
    (Finset.univ.val.bind fun i => (D i).map (u i)) =
      (Finset.univ.val.bind fun i => (D i).map (Prod.mk i)).map fun p => u p.1 p.2 := by
  rw [Multiset.map_bind]
  simp [Multiset.map_map]
theorem finite_multiset_card_le {α : Type} (G : Set α) (hG : G.Finite) (N : ℕ) :
    {B : Multiset α | Multiset.card B ≤ N ∧ ∀ x ∈ B, x ∈ G}.Finite := by
  have : Finite G := hG.to_subtype
  refine ((List.finite_length_le G N).image fun L : List G => ((L : Multiset G)).map Subtype.val).subset ?_
  rintro B ⟨h1, h2⟩
  obtain ⟨M, e, -⟩ := lift (Subtype.val : G → α) (fun _ => True) B fun x hx => ⟨⟨x, h2 x hx⟩, trivial, rfl⟩
  refine ⟨M.toList, ?_, by simp only [Multiset.coe_toList]; exact e⟩
  show M.toList.length ≤ N
  rw [Multiset.length_toList, ← Multiset.card_map Subtype.val, e]
  exact h1
end TwistedTraceFormula.S.TwistedCuspidalDatumBounds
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
namespace TwistedCuspidalDatumBounds
variable {E : CharactersWithLocalConditions.Fld} [NumberField E]
abbrev T (p : AutomorphicTensorProduct.CF E) (z : ℂ) : AutomorphicTensorProduct.CF E := AutomorphicTensorProduct.cf (p.f.twAbs z) p.2
abbrev TwistedIsobaricDatum {m : ℕ} (f : Fin m → AutomorphicTensorProduct.CF E) (w : Fin m → ℂ) : AutomorphicTensorProduct.Isob E := Finset.univ.val.map fun i => T (f i) (w i)
theorem card_inf {m : ℕ} (π : AutomorphicRepresentationsGL.Cusp E (Fin m)) (hm : 0 < m) (τ : E →+* ℂ) : Multiset.card (π.inf τ) = m := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨x, hx⟩ := π.exists_unitary
  have := CyclicBaseChange.L.UnitaryCuspFormChoice.card_inf (⟨⟨m, π.twAbs x⟩, hm, hx⟩ : AutomorphicRepresentationsGL.UC E) τ
  have e := twInf E m π x τ hm
  simp only [e, Multiset.card_map] at this
  exact this
theorem card_le (B : AutomorphicTensorProduct.Isob E) : Multiset.card B ≤ AutomorphicTensorProduct.rank B := by
  induction B using Multiset.induction_on with
  | empty => simp
  | cons π s ih =>
    have : 0 < π.rk := π.2
    simp only [AutomorphicTensorProduct.rank, Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons] at ih ⊢
    omega
theorem rank_twistedIsobaricDatum {m : ℕ} (f : Fin m → AutomorphicTensorProduct.CF E) (w w' : Fin m → ℂ) : AutomorphicTensorProduct.rank (TwistedIsobaricDatum f w) = AutomorphicTensorProduct.rank (TwistedIsobaricDatum f w') := by
  simp [AutomorphicTensorProduct.rank, Function.comp_def]
theorem infinitesimal_bind_twistedIsobaricDatum {m : ℕ} (f : Fin m → AutomorphicTensorProduct.CF E) (w : Fin m → ℂ) (τ : E →+* ℂ) :
    ((TwistedIsobaricDatum f w).bind fun π => π.f.inf τ) =
      (Finset.univ.val.bind fun i => ((f i).f.inf τ).map (Prod.mk i)).map fun p => p.2 + w p.1 := by
  rw [← TwistedCuspidalDatumBounds.bind_pairs (fun i => (f i).f.inf τ) (fun i x => x + w i), Multiset.bind_map]
  exact congrArg _ (funext fun i => twInf E _ _ _ _ (f i).2)
theorem sph_of {p : AutomorphicTensorProduct.CF E} {z : ℂ} {v : Pl E} (h : ((p.f.twAbs z).loc v).Sph) : (p.f.loc v).Sph := by
  have := AutomorphicTensorProduct.Sl.sph_abs (-z) h
  rwa [AutomorphicRepresentationsGL.ArthurClozelStrongLifting.tw_tw, add_neg_cancel, AutomorphicRepresentationsGL.ArthurClozelStrongLifting.tw_zero] at this
theorem spherical_of_twistedIsobaricDatum {m : ℕ} {f : Fin m → AutomorphicTensorProduct.CF E} {w : Fin m → ℂ} {v : Pl E} (h : AutomorphicTensorProduct.SphI (TwistedIsobaricDatum f w) v) (i : Fin m) :
    ((f i).f.loc v).Sph :=
  sph_of (h _ (Multiset.mem_map.2 ⟨i, Finset.mem_univ_val i, rfl⟩))
theorem satake_twistedIsobaricDatum {m : ℕ} {f : Fin m → AutomorphicTensorProduct.CF E} (w : Fin m → ℂ) {v : Pl E} (h : ∀ i, ((f i).f.loc v).Sph) :
    AutomorphicTensorProduct.satI (TwistedIsobaricDatum f w) v =
      (Finset.univ.val.bind fun i => (AutomorphicTensorProduct.sat ((f i).f.loc v)).map (Prod.mk i)).map fun p =>
        p.2 * (SymplecticTransfer.qv v : ℂ) ^ (-(w p.1)) := by
  rw [← TwistedCuspidalDatumBounds.bind_pairs (fun i => AutomorphicTensorProduct.sat ((f i).f.loc v)) (fun i x => x * (SymplecticTransfer.qv v : ℂ) ^ (-(w i))), AutomorphicTensorProduct.satI, Multiset.bind_map]
  exact congrArg _ (funext fun i => twSat E _ _ _ _ (f i).2 (h i))
def C0 {n : ℕ} (a : (E →+* ℂ) → Fin (n + 1) → ℤ) : ℝ := ∑ τ, ∑ i, ‖(a τ i : ℂ) + AutomorphicRepresentationsGL.rhoB (n + 1) i‖ + 1
theorem t_le {n : ℕ} (a : (E →+* ℂ) → Fin (n + 1) → ℤ) (τ i) : ‖(a τ i : ℂ) + AutomorphicRepresentationsGL.rhoB (n + 1) i‖ + 1 ≤ C0 a := by
  have h1 := Finset.single_le_sum (f := fun i => ‖(a τ i : ℂ) + AutomorphicRepresentationsGL.rhoB (n + 1) i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  have h2 := Finset.single_le_sum (f := fun τ => ∑ i, ‖(a τ i : ℂ) + AutomorphicRepresentationsGL.rhoB (n + 1) i‖)
    (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ τ)
  simp only [C0]
  linarith
end TwistedCuspidalDatumBounds
open TwistedCuspidalDatumBounds
theorem limData (h1 : FinCuspD) : LimData := by
  intro E _ _ n J a e dg hJ he B hB
  obtain ⟨𝓕, C, hf, h𝓕, hD⟩ := dataComp' h1 twInf E (n + 1) e dg (C0 a) he
  have hmem : ∀ k, ∀ π ∈ B k, ∃ (f : 𝓕) (z : ℂ), ‖z‖ ≤ C ∧ π = T f.1 z := fun k π hπ => by
    obtain ⟨c1, c2, c3, c4, c5⟩ := hB k
    obtain ⟨π₀, h0, z, hz, rfl⟩ := hD (B k) c2 c4 (fun τ x hx => by
      obtain ⟨y, hy, hy2⟩ := c5 τ
      rw [hy] at hx
      obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hx
      have h3 := hy2 i
      have h4 : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      have h5 : ‖y i‖ ≤ ‖y i + ((a τ i : ℂ) + AutomorphicRepresentationsGL.rhoB (n + 1) i)‖ + ‖(a τ i : ℂ) + AutomorphicRepresentationsGL.rhoB (n + 1) i‖ := by
        simpa using norm_sub_le (y i + ((a τ i : ℂ) + AutomorphicRepresentationsGL.rhoB (n + 1) i)) ((a τ i : ℂ) + AutomorphicRepresentationsGL.rhoB (n + 1) i)
      linarith [t_le a τ i]) π hπ
    exact ⟨⟨π₀, h0⟩, z, hz, rfl⟩
  have : Finite 𝓕 := hf.to_subtype
  obtain ⟨m, g, ψ, z, hψ, hz, hs⟩ := TwistedCuspidalDatumBounds.shape (fun (f : 𝓕) z => T f.1 z) C (n + 1) B
    (fun k => ((hB k).2.1) ▸ card_le (B k)) hmem
  obtain ⟨z0, -, θ, hθ, hlim⟩ := tendsto_subseq_of_bounded
    (Metric.isBounded_closedBall (x := (0 : Fin m → ℂ)) (r := |C|))
    (fun k => mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg (abs_nonneg C)).2 fun i => (hz k i).trans (le_abs_self C)))
  set f : Fin m → AutomorphicTensorProduct.CF E := fun i => (g i).1 with hfdef
  have hs' : ∀ k, B (ψ k) = TwistedIsobaricDatum f (z k) := hs
  have hw : ∀ i, Tendsto (fun k => z (θ k) i) atTop (𝓝 (z0 i)) := fun i => (tendsto_pi_nhds.1 hlim) i
  have hsph : ∀ v, J v = SymplecticTransfer.IntegralGLSubgroup v (Fin (n + 1)) → ∀ i, ((f i).f.loc v).Sph := fun v hv i =>
    spherical_of_twistedIsobaricDatum (w := z 0) (hs' 0 ▸ (hB (ψ 0)).2.2.1 v hv) i
  refine ⟨ψ ∘ θ, TwistedIsobaricDatum f z0, hψ.comp hθ, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · have := (hB (ψ 0)).1
    rw [hs' 0] at this
    simpa using this
  · rw [rank_twistedIsobaricDatum f z0 (z 0), ← hs' 0]; exact (hB (ψ 0)).2.1
  · intro w hw' π hπ
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hπ
    exact AutomorphicTensorProduct.Sl.sph_abs _ (hsph w hw' i)
  · intro τ
    rw [infinitesimal_bind_twistedIsobaricDatum]
    have hx : ∀ k, ∃ x : Fin (n + 1) → ℂ, ((B (ψ (θ k))).bind fun π => π.f.inf τ) = Finset.univ.val.map x ∧
        ∀ i, ‖x i + ((a τ i : ℂ) + AutomorphicRepresentationsGL.rhoB (n + 1) i)‖ ≤ 1 / (((ψ (θ k) : ℕ) : ℝ) + 1) := fun k => (hB (ψ (θ k))).2.2.2.2 τ
    choose x hx1 hx2 using hx
    refine TwistedCuspidalDatumBounds.multiset_map_eq_of_tendsto _ (fun k p => p.2 + z (θ k) p.1) _ x _ (fun s => tendsto_const_nhds.add (hw s.1)) (fun i => ?_) (fun k => ?_)
    · have l0 : Tendsto (fun k : ℕ => (1 : ℝ) / (((ψ (θ k) : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (hψ.comp hθ).tendsto_atTop
      have l1 : Tendsto (fun k => x k i + ((a τ i : ℂ) + AutomorphicRepresentationsGL.rhoB (n + 1) i)) atTop (𝓝 0) :=
        squeeze_zero_norm (fun k => hx2 k i) l0
      have l2 := l1.sub_const ((a τ i : ℂ) + AutomorphicRepresentationsGL.rhoB (n + 1) i)
      simpa using l2
    · rw [← hx1 k, hs', infinitesimal_bind_twistedIsobaricDatum]
  · intro π hπ
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hπ
    exact twLvl' E _ _ _ e dg (h𝓕 _ (g i).2).2
  · intro v hv m'
    have q0 := UnitaryTraceFormula.HeckePolynomialLimits.cast_residueCard_ne_zero v
    have e1 : ∀ k, AutomorphicTensorProduct.satI (B ((ψ ∘ θ) k)) v =
        (Finset.univ.val.bind fun i => (AutomorphicTensorProduct.sat ((f i).f.loc v)).map (Prod.mk i)).map fun p =>
          p.2 * (SymplecticTransfer.qv v : ℂ) ^ (-(z (θ k) p.1)) := fun k =>
      (congrArg (fun A => AutomorphicTensorProduct.satI A v) (hs' (θ k))).trans (satake_twistedIsobaricDatum _ (hsph v hv))
    have e2 := satake_twistedIsobaricDatum z0 (hsph v hv)
    have hh : ∀ s : Fin m × ℂ, Tendsto (fun k => s.2 * (SymplecticTransfer.qv v : ℂ) ^ (-(z (θ k) s.1))) atTop
        (𝓝 (s.2 * (SymplecticTransfer.qv v : ℂ) ^ (-(z0 s.1)))) := fun s =>
      Tendsto.const_mul _ (Tendsto.const_cpow (Tendsto.neg (hw s.1)) (Or.inl q0))
    have hE := TwistedCuspidalDatumBounds.esymm_lim (Finset.univ.val.bind fun i => (AutomorphicTensorProduct.sat ((f i).f.loc v)).map (Prod.mk i))
      (fun k p => p.2 * (SymplecticTransfer.qv v : ℂ) ^ (-(z (θ k) p.1))) (fun p => p.2 * (SymplecticTransfer.qv v : ℂ) ^ (-(z0 p.1))) hh m'
    simp only [UnitaryTraceFormula.ev, e1, e2]
    exact hE.const_mul _
theorem admFin (h1 : FinCuspD) : AdmFin := by
  intro E _ _ n J a e dg he
  obtain ⟨𝓕, C, hf, h𝓕, hD⟩ := dataComp' h1 twInf E (n + 1) e dg (C0 a) he
  obtain ⟨τ₀⟩ : Nonempty (E →+* ℂ) := inferInstance
  let t : Fin (n + 1) → ℂ := fun i => -((a τ₀ i : ℂ) + AutomorphicRepresentationsGL.rhoB (n + 1) i)
  let Z : AutomorphicTensorProduct.CF E → Set ℂ := fun p => (fun q : ℂ × Fin (n + 1) => t q.2 - q.1) '' ({x | x ∈ p.f.inf τ₀} ×ˢ Set.univ)
  have hZ : ∀ p, (Z p).Finite := fun p => (((p.f.inf τ₀).toFinset.finite_toSet.subset
    (fun x hx => by simpa using hx)).prod Set.finite_univ).image _
  let G : Set (AutomorphicTensorProduct.CF E) := ⋃ p ∈ 𝓕, (T p) '' Z p
  have hG : G.Finite := hf.biUnion fun p _ => (hZ p).image _
  refine (TwistedCuspidalDatumBounds.finite_multiset_card_le G hG (n + 1)).subset ?_
  rintro B ⟨⟨c1, c2, c3, c4⟩, c5⟩
  refine ⟨c2 ▸ card_le B, fun π hπ => ?_⟩
  obtain ⟨π₀, h0, z, hz, rfl⟩ := hD B c2 c5 (fun τ x hx => by
    rw [c4] at hx
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hx
    rw [norm_neg]
    linarith [t_le a τ i]) π hπ
  refine Set.mem_biUnion h0 ⟨z, ?_, rfl⟩
  have hc := card_inf π₀.f π₀.2 τ₀
  obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.1 (by rw [hc]; exact π₀.2 : 0 < Multiset.card (π₀.f.inf τ₀))
  have hm : x + z ∈ (B.bind fun π => π.f.inf τ₀) := Multiset.mem_bind.2 ⟨_, hπ, by
    show x + z ∈ (π₀.f.twAbs z).inf τ₀
    rw [twInf E _ _ _ _ π₀.2]
    exact Multiset.mem_map.2 ⟨x, hx, rfl⟩⟩
  rw [c4] at hm
  obtain ⟨i, -, hi⟩ := Multiset.mem_map.1 hm
  exact ⟨(x, i), ⟨hx, trivial⟩, by
    show t i - x = z
    rw [show t i = x + z from hi]; ring⟩
end S
end TwistedTraceFormula
end
end
section
open Set Filter Topology Function Matrix NumberField MeasureTheory
open AdelicSymplecticBasics (Pl)
open scoped ComplexConjugate InnerProductSpace ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.S.CasimirFiniteness
open SymplecticTransfer LocalHarmonicAnalysis AutomorphicRepresentationsGL EisensteinContinuation.N SimpleTraceFormula SimpleTraceFormula.CuspidalSpectrum
section gen
variable {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] [OpensMeasurableSpace H]
  [SecondCountableTopology H]
theorem op_near (π : UnitaryContinuousRep H) (μ : Measure H) {α : H → ℝ} (iα : Integrable (fun x => (α x : ℂ)) μ) (a0 : ∀ x, 0 ≤ α x)
    (a1 : ∫ x, α x ∂μ = 1) {U : Set H} (aU : Function.support α ⊆ U) (x : π.E) {δ : ℝ}
    (h : ∀ g ∈ U, ‖π.ρ g x - x‖ ≤ δ) : ‖π.op μ iα x - x‖ ≤ δ := by
  have iα' : Integrable α μ := iα.re
  have e1 : π.op μ iα x = ∫ g, (α g : ℂ) • π.ρ g x ∂μ := rfl
  have e2 : x = ∫ g, (α g : ℂ) • x ∂μ := by
    rw [integral_smul_const, integral_complex_ofReal, a1]; simp
  have i1 := π.op_int iα x
  have i2 : Integrable (fun g => (α g : ℂ) • x) μ := iα.smul_const x
  have e3 : π.op μ iα x - x = ∫ g, (α g : ℂ) • (π.ρ g x - x) ∂μ := by
    have := integral_sub i1 i2
    simp only [← smul_sub] at this
    rw [this, ← e1, ← e2]
  rw [e3]
  have b := norm_integral_le_of_norm_le (μ := μ) (f := fun g => (α g : ℂ) • (π.ρ g x - x)) (iα'.mul_const δ)
    (.of_forall fun g => by
      by_cases z : α g = 0
      · simp [z]
      · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (a0 g)]
        exact mul_le_mul_of_nonneg_left (h g (aU z)) (a0 g))
  rwa [integral_mul_const, a1, one_mul] at b
end gen
open LocalHarmonicAnalysis.NumberFieldFlath in
theorem main_key {K : CharactersWithLocalConditions.Fld} [NumberField K] {m : ℕ} [NeZero m] [LG (GA K (Fin m))] [Countable (Gam K m 1)]
    {μ : Measure (GA K (Fin m))} [IsTwoSidedHaarMeasure μ] {D : Set (GA K (Fin m))} (hD : IsFundamentalDomain (Gam K m 1) D μ)
    (S : SimpleTraceFormula.Soft K m) (hΓ : ∀ Q : Set (GA K (Fin m)), IsCompact Q → (Q ∩ Gam K m 1).Finite) (hf : μ D < ⊤)
    (hs : Smoother (Gam K m 1) (AdelicUnipotentRadicals K m) μ D) {π : Cusp K (Fin m)} (t : Triv 1 π) {φ : GA K (Fin m) → ℂ} (hφ : φ ∈ π.1)
    (φ0 : φ ≠ 0) {U : Set (GA K (Fin m))} (hU : ∀ (D' : Dat π), D'.s = 0 → ∀ g ∈ U,
      ‖D'.E.ρ g (D'.i ⟨φ, hφ⟩) - D'.i ⟨φ, hφ⟩‖ ≤ 1 / 4 * ‖D'.i ⟨φ, hφ⟩‖) :
    ∃ (r : CuspRep (Gam K m 1) (AdelicUnipotentRadicals K m) μ D π.1) (x : (LC (AdelicUnipotentRadicals K m) hD).E), x ≠ 0 ∧ x ∈ fwd (cuspidalL2Space_closed_invariant hD) π.1 ∧
      ∀ g ∈ U, ‖(LC (AdelicUnipotentRadicals K m) hD).ρ g x - x‖ ≤ 1 / 4 * ‖x‖ := by
  have r : CuspRep (Gam K m 1) (AdelicUnipotentRadicals K m) μ D π.1 := of_triv S one_pos hD t
  have hσ := cuspidalL2Space_closed_invariant (𝒩 := AdelicUnipotentRadicals K m) hD
  have hz : φ ∈ C2S (Gam K m 1) μ D (AdelicUnipotentRadicals K m) := r.1.1 hφ
  let z : C2S (Gam K m 1) μ D (AdelicUnipotentRadicals K m) := ⟨φ, hz⟩
  refine ⟨r, jH hσ z, fun e => φ0 ?_, (mem_fwd hD r.1 z).2 hφ, fun g hg => ?_⟩
  · exact congrArg Subtype.val (hilbertEmbedding_injective hσ hD (e.trans (map_zero _).symm))
  let Dt : Dat π := UnitaryBaseChange.CuspidalSubspaceClosure.cuspClosureDatum r hD hΓ hf hs
  have h1 := hU Dt rfl g hg
  have e1 : ‖(LC (AdelicUnipotentRadicals K m) hD).ρ g (jH hσ z) - jH hσ z‖ = ‖Dt.E.ρ g (Dt.i ⟨φ, hφ⟩) - Dt.i ⟨φ, hφ⟩‖ := by
    rw [← i_rt_eq_rho_i Dt rfl g ⟨φ, hφ⟩]
    show ‖π0 hσ g (jH hσ z) - jH hσ z‖ = ‖jH r.1 _ - jH r.1 _‖
    rw [π0_j hσ hD, ← map_sub, ← map_sub, norm_hilbertEmbedding, norm_hilbertEmbedding]
    rfl
  have e2 : ‖jH hσ z‖ = ‖Dt.i ⟨φ, hφ⟩‖ := (norm_hilbertEmbedding hσ z).trans (norm_hilbertEmbedding r.1 ⟨φ, hφ⟩).symm
  rw [e1, e2]
  exact h1
end TwistedTraceFormula.S.CasimirFiniteness
namespace TwistedTraceFormula.S
open SymplecticTransfer LocalHarmonicAnalysis AutomorphicRepresentationsGL EisensteinContinuation.N SimpleTraceFormula SimpleTraceFormula.CuspidalSpectrum CasimirFiniteness
theorem finCuspD : FinCuspD := by
  intro K _ m e d C hf hm
  haveI : NeZero m := ⟨hm.ne'⟩
  haveI : LG (GA K (Fin m)) := SimpleTraceFormula.Soft.locallyCompactGroup_adelicGL
  haveI : Countable (Gam K m 1) := SimpleTraceFormula.Soft.countable_rationalLattice 1
  have S := SimpleTraceFormula.soft K m
  let μ : Measure (GA K (Fin m)) := Measure.haar
  haveI : IsTwoSidedHaarMeasure μ := SimpleTraceFormula.Soft.isTwoSidedHaarMeasure_adelicGL μ
  obtain ⟨D, hD', hfin⟩ := SimpleTraceFormula.Soft.fd_fin hm 1 one_pos μ
  have hD := hD' μ
  have hΓ := S.disc hm 1 one_pos
  have hs := CuspidalSpectrum.smoother S (SimpleTraceFormula.smoothedCuspFormsBounded₂_holds K m 1 μ D hD hm one_pos)
  have hσ := cuspidalL2Space_closed_invariant (𝒩 := AdelicUnipotentRadicals K m) hD
  have ca := compactApproximateIdentity_of_smoother hσ hD hΓ hfin hs
  have b := SimpleTraceFormula.cuspidalModelComparison_holds K m 1 μ D hD hm one_pos
  obtain ⟨U, hU, hN⟩ := near (n := m) e d C hf
  obtain ⟨α, ac, as, aU, a0, a1, hT⟩ := ca U hU
  have iα : Integrable (fun x => (α x : ℂ)) μ :=
    (Complex.continuous_ofReal.comp ac).integrable_of_hasCompactSupport (as.comp_left (g := fun t : ℝ => (t : ℂ)) rfl)
  have key : ∀ π ∈ {π : AutomorphicRepresentationsGL.Cusp K (Fin m) | AutomorphicRepresentationsGL.Cen π.1 0 ∧ HasLevelAndKTypeDegree e d π ∧ ∀ τ, ∀ x ∈ π.inf τ, ‖x‖ ≤ C},
      ∃ y : (LC (AdelicUnipotentRadicals K m) hD).E, ‖y‖ = 1 ∧ y ∈ fwd (cuspidalL2Space_closed_invariant hD) π.1 ∧ ‖(LC (AdelicUnipotentRadicals K m) hD).op μ iα y - y‖ ≤ 1 / 4 := by
    intro π hπ
    obtain ⟨hc, ⟨φ, hφ, φ0, lv, pol⟩, bd⟩ := hπ
    have t : Triv 1 π := ⟨0, hc, by simp⟩
    have lv' : ∀ h ∈ PrincipalCongruenceLevelSet e m, ∀ a, φ (a * ((1, h) : GA K (Fin m))) = φ a := fun h hh => lv h hh
    obtain ⟨r, x, x0, xm, xn⟩ := main_key hD S hΓ hfin hs t hφ φ0 (U := U) (fun D' hs' g hg =>
      hN π D' hs' ⟨φ, hφ⟩ (fin_of hφ hf lv' pol) pol lv' bd g hg)
    have h1 := op_near (LC (AdelicUnipotentRadicals K m) hD) μ iα a0 a1 aU x xn
    have nx : 0 < ‖x‖ := norm_pos_iff.2 x0
    refine ⟨((‖x‖⁻¹ : ℝ) : ℂ) • x, ?_, Submodule.smul_mem _ _ xm, ?_⟩
    · rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ nx.ne']
    · rw [map_smul, ← smul_sub, norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_le_iff₀ nx]
      linarith
  choose! y y1 y2 y3 using key
  refine fin_of_compact ((LC (AdelicUnipotentRadicals K m) hD).op μ iα) hT _ y y1 (fun π hπ π' hπ' ne => ?_) y3
  have t : Triv 1 π := ⟨0, hπ.1, by simp⟩
  have t' : Triv 1 π' := ⟨0, hπ'.1, by simp⟩
  have i := (b.2.2.1 _).2 ⟨π, t, rfl⟩
  have i' := (b.2.2.1 _).2 ⟨π', t', rfl⟩
  have ne' : fwd (cuspidalL2Space_closed_invariant hD) π.1 ≠ fwd (cuspidalL2Space_closed_invariant hD) π'.1 := fun e => ne (b.2.2.2.1 π π' t t' e)
  exact Submodule.isOrtho_iff_inner_eq.1 (b.2.2.2.2.2.1 _ _ i i' ne') _ (y2 π hπ) _ (y2 π' hπ')
end TwistedTraceFormula.S
end
end
section
noncomputable section
namespace TwistedTraceFormula
namespace S
theorem opCLM_holds : PlaceKernelOperatorBounded := fun E _ _ n d δ _ _ μ hμ i B hB => KernelIntegratedOperator.exists_clm_eq_placeKernelOperator E n d δ μ hμ i B hB
end S
end TwistedTraceFormula
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace TwistedTraceFormula
open S
theorem specLoc_of (hHN : HeckeN) (hI2 : S.InvSub2) (hEF : S.EigFn) (hIN : S.InfNear) (hT : S.EigToDat') :
    SpecLoc :=
  spectralLocalisation_of_eigStep (S.eigStep_of_pseudoJointSpectrum (invSubC hHN) (commutant_pseudoJointSpectrum_of_pseudoEigenvector jointSpectrumPseudoEigenvector_holds) (S.eigAt_of opCLM_holds spectralGelfandKernelExists_holds hI2 jointSpectrumExtends₂ hEF hIN))
    levelE hT (limData finCuspD) (admFin finCuspD)
end TwistedTraceFormula
end
end
section
open NumberField MeasureTheory Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.S.C
variable {K : CharactersWithLocalConditions.Fld} [NumberField K] {n : ℕ}
def bc (c b : Fin n) (h : c < b) : SymplecticTransfer.Blocks n where
  r := 2
  blk a := if a ≤ c then 0 else 1
  mono a a' h' := by
    dsimp only
    by_cases ha : a ≤ c <;> by_cases ha' : a' ≤ c <;> simp [ha, ha']
    exact ha (h'.trans ha')
  surj i := by
    fin_cases i
    · exact ⟨c, by simp⟩
    · exact ⟨b, by simp [not_le.2 h]⟩
theorem radical_eq_maximalParabolic_radical (c b : Fin n) (h : c < b) :
    AutomorphicRepresentationsGL.adelicUnipotentRadical K (Fin n) (wtL (bc c b h)) = AutomorphicRepresentationsGL.adelicUnipotentRadical K (Fin n) fun a => if a ≤ c then 1 else 0 := by
  have e : ∀ (A : Type) [CommRing A] (M : Matrix (Fin n) (Fin n) A),
      SymplecticTransfer.Rad (wtL (bc c b h)) M ↔ SymplecticTransfer.Rad (fun a : Fin n => if a ≤ c then (1 : ℤ) else 0) M := fun A _ M => by
    refine forall_congr' fun a => forall_congr' fun a' => imp_congr_left ?_
    simp only [wtL, bc]
    split_ifs <;> simp
  simp only [AutomorphicRepresentationsGL.adelicUnipotentRadical]
  congr 1
  ext g
  simp only [Set.mem_ofPred_eq, e]
theorem UB_bc_eq_NH (c b : Fin n) (h : c < b) : UB K (bc c b h) = LocalHarmonicAnalysis.FlathNumberField.ComapUnipotentRadical (UnitaryConverseTheorem.A.jH K n) c := by
  rw [UB, radical_eq_maximalParabolic_radical, UnitaryConverseTheorem.A.rad_eq]
variable {J : ∀ v : AdelicSymplecticBasics.Pl K, Subgroup (AutomorphicComparison.GLv (Fin n) v)} {F : AutomorphicRepresentationsGL.GA K (Fin n) → ℂ}
theorem cusp_of (hc : ∀ β : SymplecticTransfer.Blocks n, 2 ≤ β.r → CTz β F) :
    SymplecticTransfer.Cuspidal (AutomorphicRepresentationsGL.Γ1 K (Fin n)) (AutomorphicRepresentationsGL.𝒩 K (Fin n)) (AutomorphicRepresentationsGL.res1 F) := by
  rintro U ⟨c, ⟨b, hb⟩, rfl⟩ ν E q g
  have h := hc (bc c b hb) le_rfl
  rw [CTz, UB, radical_eq_maximalParabolic_radical] at h
  exact h ν E q g
def e0 (i : Fin 1) : {a : Fin n // (fun _ : Fin n => (0 : Fin 1)) a = i} ≃o Fin n where
  toFun a := a.1
  invFun a := ⟨a, Subsingleton.elim _ _⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl
abbrev l0 (hn : 1 ≤ n) : UnitaryConverseTheorem.Lev n where
  β := ⟨1, fun _ => 0, monotone_const, fun i => ⟨⟨0, hn⟩, Subsingleton.elim _ _⟩⟩
  m _ := n
  e i := e0 i
abbrev i0 (hn : 1 ≤ n) : Fin (l0 hn).β.r := ⟨0, Nat.one_pos⟩
theorem lev_l0 (hn : 1 ≤ n) {A : Type} [CommRing A] (t : ∀ i, GL (Fin ((l0 hn).m i)) A) :
    UnitaryConverseTheorem.A.lev (l0 hn) A t = t (i0 hn) := by
  refine Units.ext (Matrix.ext fun a b => ?_)
  simp only [UnitaryConverseTheorem.A.lev, MonoidHom.coe_mk, OneHom.coe_mk]
  erw [SymplecticTransfer.Blocks.levi_val]
theorem lA_l0_eq_jH (hn : 1 ≤ n) (y : UnitaryConverseTheorem.L1 K (l0 hn)) : UnitaryConverseTheorem.A.lA (l0 hn) y = UnitaryConverseTheorem.A.jH K n (y (i0 hn)) :=
  lev_l0 hn _
theorem eB_l0_eq_mulSingle (hn : 1 ≤ n) {A : Type} [CommRing A] (i) (Z : GL (Fin ((l0 hn).m i)) A) :
    UnitaryConverseTheorem.A.eB (l0 hn) A i Z = (Pi.mulSingle i Z : ∀ j, GL (Fin ((l0 hn).m j)) A) (i0 hn) :=
  lev_l0 hn _
theorem bdd (hn : 1 ≤ n) (hF : Hyp J F) (hum : HUm F) (κ : ℂ)
    (hκ : ∀ (t : ℝ) g, F (g * AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI t)) = Complex.exp (κ * t) * F g)
    (hc : ∀ β : SymplecticTransfer.Blocks n, 2 ≤ β.r → CTz β F) : ∃ C, ∀ g : AutomorphicRepresentationsGL.G1 K (Fin n), ‖F g.1‖ ≤ C := by
  have H := UnitaryConverseTheorem.A.decay (l := l0 hn) (f := fun g => F (LocalHarmonicAnalysis.FlathNumberField.tG g)) hn hum ?hG ?h0
    (isCompact_singleton (x := 1))
  · obtain ⟨C, hC⟩ := H
    refine ⟨C, fun g => ?_⟩
    let y : UnitaryConverseTheorem.L1 K (l0 hn) := fun _ => g
    have := hC y 1 rfl
    rw [mul_one, lA_l0_eq_jH] at this
    exact this
  case hG =>
    intro γ hγ x
    rw [lA_l0_eq_jH, UnitaryConverseTheorem.A.toGLAdeles_mul]
    obtain ⟨γ', e⟩ := AutomorphicRepresentationsGL.mem_Γ1.1 (hγ (i0 hn))
    show F (LocalHarmonicAnalysis.FlathNumberField.tG (LocalHarmonicAnalysis.FlathNumberField.jG (γ (i0 hn)).1) * LocalHarmonicAnalysis.FlathNumberField.tG x) = F (LocalHarmonicAnalysis.FlathNumberField.tG x)
    rw [LocalHarmonicAnalysis.FlathNumberField.tG_jG_eq_self, ← e, hF.linv]
  case h0 =>
    rintro i c ⟨b, hb⟩ ν E q x
    obtain rfl : i = i0 hn := Subsingleton.elim _ _
    have h := hc (bc c b hb) le_rfl
    rw [CTz, UB_bc_eq_NH] at h
    set a := LocalHarmonicAnalysis.FlathNumberField.tG x
    have e : ∀ u : LocalHarmonicAnalysis.FlathNumberField.ComapUnipotentRadical (UnitaryConverseTheorem.A.jH K n) c,
        F (LocalHarmonicAnalysis.FlathNumberField.tG (UnitaryConverseTheorem.A.eB (l0 hn) (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct K) (i0 hn) (UnitaryConverseTheorem.A.jH K n u.1) * x)) =
        Complex.exp (κ * AutomorphicRepresentationsGL.tG a) * AutomorphicRepresentationsGL.res1 F (u.1 * AutomorphicRepresentationsGL.pj a) := fun u => by
      rw [eB_l0_eq_mulSingle, Pi.mulSingle_eq_same, UnitaryConverseTheorem.A.toGLAdeles_mul]
      show F (LocalHarmonicAnalysis.FlathNumberField.tG (LocalHarmonicAnalysis.FlathNumberField.jG u.1.1) * a) = Complex.exp _ * F (u.1.1 * (AutomorphicRepresentationsGL.pj a).1)
      rw [LocalHarmonicAnalysis.FlathNumberField.tG_jG_eq_self, ← hκ]
      conv_lhs => rw [← AutomorphicRepresentationsGL.adelicScalar_mul_normOneProj a, AutomorphicRepresentationsGL.adelicScalar_comm, ← mul_assoc]
    simp only [e]
    rw [integral_const_mul, h ν E q (AutomorphicRepresentationsGL.pj a), mul_zero]
end TwistedTraceFormula.S.C
end
end
section
open NumberField MeasureTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.S
theorem existsNonzeroConstantTermSmooth_holds : ExistsNonzeroConstantTermSmooth := by
  intro K _ n J F lam hn hJ hF hum hE
  by_contra hc
  push Not at hc
  obtain ⟨κ, hκ⟩ := C.scal hF hE
  obtain ⟨C0, hC⟩ := C.bdd hn hF hum κ hκ hc
  have cusp := C.cusp_of hc
  obtain ⟨D, -, hD⟩ := LocalHarmonicAnalysis.exists_fd (AutomorphicRepresentationsGL.Γ1 K (Fin n))
  let μ : Measure (AutomorphicRepresentationsGL.G1 K (Fin n)) := Measure.haar
  have hDμ := hD μ
  have hfin := (LocalHarmonicAnalysis.reductionTheoryStatement_numberField K n μ D inferInstance hDμ).1
  have inv : ∀ γ ∈ AutomorphicRepresentationsGL.Γ1 K (Fin n), ∀ g, AutomorphicRepresentationsGL.res1 F (γ * g) = AutomorphicRepresentationsGL.res1 F g := fun γ hγ g => by
    obtain ⟨γ', e⟩ := AutomorphicRepresentationsGL.mem_Γ1.1 hγ
    show F (γ.1 * g.1) = F g.1
    rw [← e, hF.linv]
  have cont : Continuous (AutomorphicRepresentationsGL.res1 F) := hF.cont.comp continuous_subtype_val
  have horth := hF.orth μ D inferInstance hDμ (AutomorphicRepresentationsGL.res1 F) cont ⟨C0, hC⟩ inv cusp
  have : IsFiniteMeasure (μ.restrict D) := ⟨by simpa using hfin⟩
  have hint : Integrable (fun g => Complex.normSq (AutomorphicRepresentationsGL.res1 F g)) (μ.restrict D) := by
    refine (integrable_const (C0 ^ 2)).mono' (Complex.continuous_normSq.comp cont).aestronglyMeasurable
      (ae_of_all _ fun g => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Complex.normSq_nonneg _), Complex.normSq_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (hC g) 2
  have e1 : ∫ g in D, AutomorphicRepresentationsGL.res1 F g * starRingEnd ℂ (AutomorphicRepresentationsGL.res1 F g) ∂μ =
      ((∫ g in D, Complex.normSq (AutomorphicRepresentationsGL.res1 F g) ∂μ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    congr 1
    funext g
    rw [Complex.mul_conj]
  rw [e1, Complex.ofReal_eq_zero] at horth
  have hz := (integral_eq_zero_iff_of_nonneg (fun g => Complex.normSq_nonneg _) hint).1 horth
  have hz' : AutomorphicRepresentationsGL.res1 F =ᵐ[μ.restrict D] (fun _ => 0) := hz.mono fun g hg => by simpa using hg
  have h0 := AutomorphicRepresentationsGL.eq_of_ae hDμ cont continuous_const inv (fun _ _ _ => rfl) hz'
  obtain ⟨a, ha⟩ := hF.ne
  apply ha
  rw [← AutomorphicRepresentationsGL.adelicScalar_mul_normOneProj a, AutomorphicRepresentationsGL.adelicScalar_comm, hκ]
  have k : AutomorphicRepresentationsGL.res1 F (AutomorphicRepresentationsGL.pj a) = 0 := congrFun h0 (AutomorphicRepresentationsGL.pj a)
  rw [show F (AutomorphicRepresentationsGL.pj a).1 = AutomorphicRepresentationsGL.res1 F (AutomorphicRepresentationsGL.pj a) from rfl, k, mul_zero]
end TwistedTraceFormula.S
end
end
section
open NumberField Matrix
open TwistedTraceFormula.S (blockGLEmbedding blkEq bI IsInducedRepresentationElement ArchimedeanMaximalCompactSet KX kx)
open UnitaryConverseTheorem (HasLeviComponent₂)
open UnitaryConverseTheorem.B (InParabolicWithLeviPart keyQ r_val r_s sL)
open LocalHarmonicAnalysis.FlathNumberField (jG adeleRingProduct_ext)
open AutomorphicRepresentationsGL (pj tG)
open MvPolynomial (C X bind₁ totalDegree eval)
open UnitaryTraceFormula.ArchimedeanBlockInduction (inParabolic_block_single blockGLEmbedding_val kap_eq)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.LeviBlockAffinePolynomials
variable {K : CharactersWithLocalConditions.Fld} [NumberField K] {n : ℕ}
theorem inParabolicWithLeviPart_of_archimedean (l : UnitaryConverseTheorem.Lev n) {y : ∀ i, AutomorphicRepresentationsGL.GA K (Fin (l.m i))} {p : AutomorphicRepresentationsGL.GA K (Fin n)}
    (hR : ∀ w, l.β.HasLeviComponent (fun i => l.r _ i ((y i).1.1 w)) (p.1.1 w))
    (hC : ∀ w, l.β.HasLeviComponent (fun i => l.r _ i ((y i).1.2 w)) (p.1.2 w))
    (hf : p.2 = 1) (hy : ∀ i, (y i).2 = 1) : InParabolicWithLeviPart l y p := by
  refine ⟨fun a b hab => adeleRingProduct_ext (fun w' => ?_) (fun w' => ?_) ?_, fun i a b => ?_⟩
  · rw [map_zero]
    show (p.1.1 w').val a b = 0
    exact (hR w').1 a b hab
  · rw [map_zero]
    show (p.1.2 w').val a b = 0
    exact (hC w').1 a b hab
  · show p.2.val a b = 0
    rw [hf]; exact UnitaryTraceFormula.ArchimedeanBlockInduction.one_lt hab
  · rw [r_val]
    refine adeleRingProduct_ext (fun w' => ?_) (fun w' => ?_) ?_
    · show (p.1.1 w').val a.1 b.1 = ((y i).1.1 w').val _ _
      exact (hR w').2 i a b
    · show (p.1.2 w').val a.1 b.1 = ((y i).1.2 w').val _ _
      exact (hC w').2 i a b
    · show p.2.val a.1 b.1 = (y i).2.val _ _
      rw [hf, hy]; exact UnitaryTraceFormula.ArchimedeanBlockInduction.one_e l i a b
section
variable {l : UnitaryConverseTheorem.Lev n} {ρ : ∀ i, AutomorphicRepresentationsGL.Cusp K (Fin (l.m i))} {z : Fin l.β.r → ℂ} {R : UnitaryConverseTheorem.LeviCuspRealisation l ρ}
  {Φ : AutomorphicRepresentationsGL.GA K (Fin n) → R.B.E}
theorem exists_K (hΦ : IsInducedRepresentationElement l z R Φ) : ∃ a, Φ a ≠ 0 ∧ (∀ w, a.1.1 w ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℝ (Fin n)) ∧
    ∀ w, a.1.2 w ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin n) := by
  obtain ⟨a₀, h0⟩ := hΦ.ne
  choose bR kR hkR hbR eR' using fun w => AutomorphicRepresentationsGL.BadulescuRenardClassification.iwasawa_decomposition₂ (a₀.1.1 w)
  choose bC kC hkC hbC eC' using fun w => AutomorphicRepresentationsGL.BadulescuRenardClassification.iwasawa_decomposition₂ (a₀.1.2 w)
  let b : AutomorphicRepresentationsGL.GA K (Fin n) := ((bR, bC), 1)
  let a : AutomorphicRepresentationsGL.GA K (Fin n) := ((kR, kC), a₀.2)
  have e : a₀ = b * a := Prod.ext (Prod.ext (funext eR') (funext eC')) (by simp [b, a])
  choose lR hlR using fun w => SymplecticTransfer.Blocks.exists_hasLeviComponent (β := l.β) (p := bR w)
    (fun a c h => hbR w (l.β.mono.reflect_lt h))
  choose lC hlC using fun w => SymplecticTransfer.Blocks.exists_hasLeviComponent (β := l.β) (p := bC w)
    (fun a c h => hbC w (l.β.mono.reflect_lt h))
  let y : ∀ i, AutomorphicRepresentationsGL.GA K (Fin (l.m i)) := fun i => ((fun w => sL l ℝ i (lR w i), fun w => sL l ℂ i (lC w i)), 1)
  have hq : InParabolicWithLeviPart l y b := inParabolicWithLeviPart_of_archimedean l (fun w => by simpa only [y, r_s] using hlR w)
    (fun w => by simpa only [y, r_s] using hlC w) rfl (fun _ => rfl)
  obtain ⟨p', hp, e'⟩ := keyQ hq
  refine ⟨a, fun h => h0 ?_, hkR, hkC⟩
  rw [e, e', mul_assoc, hΦ.eqv _ _ _ hp, hΦ.eqvA _ _ a (UnitaryTraceFormula.InducedLocalComponent.isArchimedeanSplitCentral_levi l _), h, smul_zero, map_zero]
end
def pk (l : UnitaryConverseTheorem.Lev n) (i : Fin l.β.r) (k : AutomorphicRepresentationsGL.GA K (Fin (l.m i))) : AutomorphicRepresentationsGL.GA K (Fin n) :=
  ((fun w => blockGLEmbedding l i (k.1.1 w), fun w => blockGLEmbedding l i (k.1.2 w)), 1)
theorem tG_eq_zero_of_mem_KI {r : ℕ} {k : AutomorphicRepresentationsGL.GA K (Fin r)} (hk : k ∈ ArchimedeanMaximalCompactSet K r) : tG k = 0 := by
  rw [tG, TwistedTraceFormula.S.IsobaricInfinityTypes.abs_det_eq_one_of_mem_archimedeanCompact hk]; simp
theorem inQA_pk_of_mem_KI {l : UnitaryConverseTheorem.Lev n} {i : Fin l.β.r} {k : AutomorphicRepresentationsGL.GA K (Fin (l.m i))} (hk : k ∈ ArchimedeanMaximalCompactSet K (l.m i)) :
    HasLeviComponent₂ l (bI l i k) (pk l i k) := by
  have hq : InParabolicWithLeviPart l (Pi.mulSingle i k) (pk l i k) := by
    refine inParabolicWithLeviPart_of_archimedean l (fun w => ?_) (fun w => ?_) rfl (fun i' => ?_)
    · have e : ∀ i', ((Pi.mulSingle i k : ∀ i', AutomorphicRepresentationsGL.GA K (Fin (l.m i'))) i').1.1 w =
          (Pi.mulSingle i (k.1.1 w) : ∀ i', GL (Fin (l.m i')) ℝ) i' := fun i' => by
        by_cases c : i' = i
        · subst c; simp
        · simp [Pi.mulSingle_eq_of_ne c]
      simp only [e]
      exact inParabolic_block_single l i (k.1.1 w)
    · have e : ∀ i', ((Pi.mulSingle i k : ∀ i', AutomorphicRepresentationsGL.GA K (Fin (l.m i'))) i').1.2 w =
          (Pi.mulSingle i (k.1.2 w) : ∀ i', GL (Fin (l.m i')) ℂ) i' := fun i' => by
        by_cases c : i' = i
        · subst c; simp
        · simp [Pi.mulSingle_eq_of_ne c]
      simp only [e]
      exact inParabolic_block_single l i (k.1.2 w)
    · by_cases c : i' = i
      · subst c; rw [Pi.mulSingle_eq_same]; exact hk.2.2
      · rw [Pi.mulSingle_eq_of_ne c]; rfl
  obtain ⟨p', hp, e⟩ := keyQ hq
  have ey : (fun i' => pj ((Pi.mulSingle i k : ∀ i', AutomorphicRepresentationsGL.GA K (Fin (l.m i'))) i')) = bI l i k := by
    funext i'
    by_cases c : i' = i
    · subst c; rw [bI, Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
    · rw [bI, Pi.mulSingle_eq_of_ne c, Pi.mulSingle_eq_of_ne c, UnitaryTraceFormula.ArchimedeanBlockInduction.normOne_projection_one]
  have et : (fun i' => tG ((Pi.mulSingle i k : ∀ i', AutomorphicRepresentationsGL.GA K (Fin (l.m i'))) i')) = 0 := by
    funext i'
    by_cases c : i' = i
    · subst c; rw [Pi.mulSingle_eq_same]; exact tG_eq_zero_of_mem_KI hk
    · rw [Pi.mulSingle_eq_of_ne c]; exact UnitaryTraceFormula.ArchimedeanBlockInduction.detParameter_one
  rw [ey] at hp
  rw [et, ofAdd_zero, map_one, mul_one] at e
  rw [e]; exact hp
end UnitaryTraceFormula.LeviBlockAffinePolynomials
end
end
section
open NumberField Matrix
open TwistedTraceFormula.S (blockGLEmbedding blkEq bI IsInducedRepresentationElement ArchimedeanMaximalCompactSet KX kx)
open UnitaryConverseTheorem.B (r_val)
open MvPolynomial (C X totalDegree eval)
open UnitaryTraceFormula.ArchimedeanBlockInduction (blockGLEmbedding_val kap_eq kap_mul kap_one)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.LeviBlockAffinePolynomials
variable {K : CharactersWithLocalConditions.Fld} [NumberField K] {n : ℕ}
section loc
variable {𝕜 : Type} [RCLike 𝕜] {l : UnitaryConverseTheorem.Lev n} {i : Fin l.β.r}
theorem kap_H (M : Matrix (l.β.B i) (l.β.B i) 𝕜) (N : Matrix {a // ¬ l.β.blk a = i} {a // ¬ l.β.blk a = i} 𝕜) :
    (UnitaryTraceFormula.ArchimedeanBlockInduction.kap l i M N)ᴴ = UnitaryTraceFormula.ArchimedeanBlockInduction.kap l i Mᴴ Nᴴ := by
  refine UnitaryTraceFormula.ArchimedeanBlockInduction.ext_blk (l := l) (i := i) fun p q => ?_
  rw [kap_eq, conjTranspose_apply, kap_eq]
  rcases p with p | p <;> rcases q with q | q <;> simp
theorem blockInclusion_mem_integralUnitaryGroup {g : GL (Fin (l.m i)) 𝕜} (hg : g ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact 𝕜 (Fin (l.m i))) : blockGLEmbedding l i g ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact 𝕜 (Fin n) := by
  refine AutomorphicRepresentationsGL.Loc.mem_unitaryMaximalCompact.2 ?_
  have h := AutomorphicRepresentationsGL.Loc.mem_unitaryMaximalCompact.1 hg
  have e : (l.r 𝕜 i g).valᴴ * (l.r 𝕜 i g).val = 1 := by
    ext a b
    have := congrFun (congrFun h (l.e i a)) (l.e i b)
    simp only [Matrix.mul_apply, conjTranspose_apply] at this ⊢
    rw [← (l.e i).toEquiv.sum_comp] at this
    simpa [r_val, one_apply, Subtype.ext_iff] using this
  rw [blockGLEmbedding_val, kap_H, kap_mul, e]
  simp [kap_one]
theorem blockInclusion_entry_cases (c d : Fin n) : (∃ a' b', ∀ g : GL (Fin (l.m i)) 𝕜, (blockGLEmbedding l i g).val c d = g.val a' b') ∨
    ∀ g : GL (Fin (l.m i)) 𝕜, (blockGLEmbedding l i g).val c d = (1 : Matrix (Fin n) (Fin n) 𝕜) c d := by
  obtain ⟨p, rfl⟩ := (blkEq l i).surjective c
  obtain ⟨q, rfl⟩ := (blkEq l i).surjective d
  rcases p with p | p <;> rcases q with q | q
  · exact .inl ⟨l.e i p, l.e i q, fun g => by rw [blockGLEmbedding_val, kap_eq, fromBlocks_apply₁₁, r_val]⟩
  · refine .inr fun g => ?_
    rw [blockGLEmbedding_val, kap_eq, fromBlocks_apply₁₂, one_apply_ne]; · rfl
    exact fun e => (blkEq l i).injective e |> Sum.inl_ne_inr |>.elim
  · refine .inr fun g => ?_
    rw [blockGLEmbedding_val, kap_eq, fromBlocks_apply₂₁, one_apply_ne]; · rfl
    exact fun e => (blkEq l i).injective e |> Sum.inr_ne_inl |>.elim
  · refine .inr fun g => ?_
    rw [blockGLEmbedding_val, kap_eq, fromBlocks_apply₂₂]
    simp only [one_apply, EmbeddingLike.apply_eq_iff_eq, Sum.inr.injEq]
end loc
def Aff {m : ℕ} (f : AutomorphicRepresentationsGL.GA K (Fin m) → ℂ) : Prop := ∃ L : MvPolynomial (KX K m) ℂ, L.totalDegree ≤ 1 ∧
  ∀ k, f k = eval (fun x => (kx k x : ℂ)) L
section aff
variable {m : ℕ} {f g : AutomorphicRepresentationsGL.GA K (Fin m) → ℂ}
theorem aff_const (c : ℂ) : Aff (K := K) (m := m) fun _ => c := ⟨C c, by simp, by simp⟩
theorem aff_var (x : KX K m) : Aff (K := K) (m := m) fun k => (kx k x : ℂ) :=
  ⟨X x, by simp [MvPolynomial.totalDegree_X], by simp⟩
theorem aff_add (hf : Aff f) (hg : Aff g) : Aff fun k => f k + g k := by
  obtain ⟨L, a, b⟩ := hf
  obtain ⟨L', a', b'⟩ := hg
  exact ⟨L + L', (MvPolynomial.totalDegree_add _ _).trans (max_le a a'), fun k => by show f k + g k = _; rw [b, b', map_add]⟩
theorem aff_const_mul (c : ℂ) (hf : Aff f) : Aff fun k => c * f k := by
  obtain ⟨L, a, b⟩ := hf
  refine ⟨C c * L, (MvPolynomial.totalDegree_mul _ _).trans (by simpa using a), fun k => by show c * f k = _; rw [b, map_mul, MvPolynomial.eval_C]⟩
theorem aff_sum {ι : Type} (s : Finset ι) {F : ι → AutomorphicRepresentationsGL.GA K (Fin m) → ℂ} (h : ∀ j ∈ s, Aff (F j)) :
    Aff fun k => ∑ j ∈ s, F j k := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aff_const (K := K) (m := m) 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact aff_add (h a (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
end aff
variable {l : UnitaryConverseTheorem.Lev n} {i : Fin l.β.r}
theorem aff_R (w : AutomorphicRepresentationsGL.RP K) (c d : Fin n) :
    Aff (K := K) fun k : AutomorphicRepresentationsGL.GA K (Fin (l.m i)) => (((blockGLEmbedding l i (k.1.1 w)).val c d : ℝ) : ℂ) := by
  rcases blockInclusion_entry_cases (𝕜 := ℝ) (l := l) (i := i) c d with ⟨a', b', h⟩ | h
  · simp only [h]; exact aff_var (.inl (w, a', b'))
  · simp only [h]; exact aff_const _
theorem aff_Cre (w : AutomorphicRepresentationsGL.CP K) (c d : Fin n) :
    Aff (K := K) fun k : AutomorphicRepresentationsGL.GA K (Fin (l.m i)) => (((blockGLEmbedding l i (k.1.2 w)).val c d).re : ℂ) := by
  rcases blockInclusion_entry_cases (𝕜 := ℂ) (l := l) (i := i) c d with ⟨a', b', h⟩ | h
  · simp only [h]; exact aff_var (.inr (w, a', b', false))
  · simp only [h]; exact aff_const _
theorem aff_Cim (w : AutomorphicRepresentationsGL.CP K) (c d : Fin n) :
    Aff (K := K) fun k : AutomorphicRepresentationsGL.GA K (Fin (l.m i)) => (((blockGLEmbedding l i (k.1.2 w)).val c d).im : ℂ) := by
  rcases blockInclusion_entry_cases (𝕜 := ℂ) (l := l) (i := i) c d with ⟨a', b', h⟩ | h
  · simp only [h]; exact aff_var (.inr (w, a', b', true))
  · simp only [h]; exact aff_const _
theorem aff_convR (A B : Matrix (Fin n) (Fin n) ℝ) (w : AutomorphicRepresentationsGL.RP K) (p q : Fin n) :
    Aff (K := K) fun k : AutomorphicRepresentationsGL.GA K (Fin (l.m i)) => (((A * (blockGLEmbedding l i (k.1.1 w)).val * B) p q : ℝ) : ℂ) := by
  have e : ∀ k : AutomorphicRepresentationsGL.GA K (Fin (l.m i)), (((A * (blockGLEmbedding l i (k.1.1 w)).val * B) p q : ℝ) : ℂ) =
      ∑ d, ∑ c, ((A p c * B d q : ℝ) : ℂ) * (((blockGLEmbedding l i (k.1.1 w)).val c d : ℝ) : ℂ) := fun k => by
    simp only [Matrix.mul_apply, Finset.sum_mul, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => ?_
    push_cast; ring
  simp only [e]
  exact aff_sum _ fun d _ => aff_sum _ fun c _ => aff_const_mul _ (aff_R w c d)
theorem aff_convC (A B : Matrix (Fin n) (Fin n) ℂ) (w : AutomorphicRepresentationsGL.CP K) (p q : Fin n) :
    (Aff (K := K) fun k : AutomorphicRepresentationsGL.GA K (Fin (l.m i)) => (((A * (blockGLEmbedding l i (k.1.2 w)).val * B) p q).re : ℂ)) ∧
    Aff (K := K) fun k : AutomorphicRepresentationsGL.GA K (Fin (l.m i)) => (((A * (blockGLEmbedding l i (k.1.2 w)).val * B) p q).im : ℂ) := by
  have e : ∀ k : AutomorphicRepresentationsGL.GA K (Fin (l.m i)), (A * (blockGLEmbedding l i (k.1.2 w)).val * B) p q =
      ∑ d, ∑ c, (A p c * B d q) * (blockGLEmbedding l i (k.1.2 w)).val c d := fun k => by
    simp only [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => ?_
    ring
  simp only [e, Complex.re_sum, Complex.im_sum, Complex.ofReal_sum, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_add, Complex.ofReal_mul, sub_eq_add_neg, ← neg_mul]
  exact ⟨aff_sum _ fun d _ => aff_sum _ fun c _ => aff_add (aff_const_mul _ (aff_Cre w c d)) (aff_const_mul _ (aff_Cim w c d)),
    aff_sum _ fun d _ => aff_sum _ fun c _ => aff_add (aff_const_mul _ (aff_Cim w c d)) (aff_const_mul _ (aff_Cre w c d))⟩
theorem compactCoordinates_affine (a : AutomorphicRepresentationsGL.GA K (Fin n)) (x : KX K n) :
    Aff (K := K) fun k : AutomorphicRepresentationsGL.GA K (Fin (l.m i)) => (kx (a⁻¹ * pk l i k * a) x : ℂ) := by
  rcases x with ⟨w, p, q⟩ | ⟨w, p, q, _ | _⟩
  · exact aff_convR ((a.1.1 w)⁻¹).val (a.1.1 w).val w p q
  · exact (aff_convC ((a.1.2 w)⁻¹).val (a.1.2 w).val w p q).1
  · exact (aff_convC ((a.1.2 w)⁻¹).val (a.1.2 w).val w p q).2
theorem conj_blockInclusion_mem_archimedeanCompact {a : AutomorphicRepresentationsGL.GA K (Fin n)} (hR : ∀ w, a.1.1 w ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℝ (Fin n)) (hC : ∀ w, a.1.2 w ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin n))
    {k : AutomorphicRepresentationsGL.GA K (Fin (l.m i))} (hk : k ∈ ArchimedeanMaximalCompactSet K (l.m i)) : a⁻¹ * pk l i k * a ∈ ArchimedeanMaximalCompactSet K n := by
  refine ⟨fun w => ?_, fun w => ?_, ?_⟩
  · exact mul_mem (mul_mem (inv_mem (hR w)) (blockInclusion_mem_integralUnitaryGroup (hk.1 w))) (hR w)
  · exact mul_mem (mul_mem (inv_mem (hC w)) (blockInclusion_mem_integralUnitaryGroup (hk.2.1 w))) (hC w)
  · show a.2⁻¹ * 1 * a.2 = 1
    simp
theorem deg_bind {σ τ : Type} (f : σ → MvPolynomial τ ℂ) (hf : ∀ i, (f i).totalDegree ≤ 1)
    (P : MvPolynomial σ ℂ) : (MvPolynomial.bind₁ f P).totalDegree ≤ P.totalDegree := by
  rw [MvPolynomial.bind₁, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine MvPolynomial.totalDegree_finsetSum_le fun d hd => (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_eq, MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans (le_trans ?_ (MvPolynomial.le_totalDegree hd))
  refine Finset.sum_le_sum fun i _ => (MvPolynomial.totalDegree_pow _ _).trans ?_
  simpa using Nat.mul_le_mul_left (d i) (hf i)
end UnitaryTraceFormula.LeviBlockAffinePolynomials
end
end
section
open NumberField Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.S
open UnitaryTraceFormula.LeviBlockAffinePolynomials in
theorem inducedBoundedDegreeVector_holds : InducedBoundedDegreeVector := by
  intro K _ n l ρ z R Φ d hn hI hd
  obtain ⟨a, ha0, hR, hC⟩ := exists_K hI
  refine ⟨Φ a, ha0, fun i ℓ => ?_⟩
  obtain ⟨P, hP, hPk⟩ := hd ℓ a
  choose L hL hLe using fun x => compactCoordinates_affine (l := l) (i := i) a x
  refine ⟨MvPolynomial.bind₁ L P, (deg_bind L hL P).trans hP, fun k hk => ?_⟩
  have h1 : R.B.ρ (bI l i k) (Φ a) = Φ (a * (a⁻¹ * pk l i k * a)) := by
    rw [← hI.eqv _ _ _ (inQA_pk_of_mem_KI hk)]
    congr 1
    group
  rw [h1]
  refine (hPk _ (conj_blockInclusion_mem_archimedeanCompact hR hC hk)).trans ?_
  have e : (fun x => (kx (a⁻¹ * pk l i k * a) x : ℂ)) =
      fun x => MvPolynomial.eval (fun y => (kx k y : ℂ)) (L x) := funext fun x => hLe x k
  rw [e]
  exact (MvPolynomial.eval₂Hom_bind₁ _ _ _ _).symm
end TwistedTraceFormula.S
end
end
section
open MeasureTheory Matrix Filter Topology
open scoped Kronecker Matrix.Norms.Operator InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace TwistedTraceFormula.KernelIntegralOperator
open UnitaryBaseChange UnitaryBaseChange.Sy LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas UnitaryBaseChange.SmoothVectorEstimates UnitaryBaseChange.SP
theorem sum_sum_update_eq_card_mul {I : Type} [Fintype I] [DecidableEq I] {D : I → Type} [∀ i, Fintype (D i)] (i : I) (g : (∀ j, D j) → ℂ) :
    ∑ y, ∑ t, g (Function.update y i t) = (Fintype.card (D i) : ℂ) * ∑ y, g y := by
  let f : (∀ j, D j) × D i → (∀ j, D j) × D i := fun z => (Function.update z.1 i z.2, z.1 i)
  have hf : Function.Involutive f := fun z => by simp [f]
  have := Equiv.sum_comp hf.toPerm fun z : (∀ j, D j) × D i => g z.1
  simp only [Fintype.sum_prod_type, Function.Involutive.coe_toPerm, f, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum] at this
  exact this
variable {N : ℕ} {I : Type} [Fintype I] [LinearOrder I] {δ : I → Type} [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)]
  (w : ∀ i, (SymmetricComplexGL N).CoefficientSystem (δ i)) (π : UnitaryContinuousRep (I → GC N))
def ix : (∀ i, CochainIndex N (δ i)) ≃ Finset (Σₗ _ : I, ιP N) × (∀ i, δ i) where
  toFun y := (fe.symm fun j => (y j).1, fun j => (y j).2)
  invFun p j := (fe p.1 j, p.2 j)
  left_inv y := by funext j; simp
  right_inv p := by simp
theorem slc_eq_ix_update {E : Type} (c : Finset (Σₗ _ : I, ιP N) × (∀ i, δ i) → E) (y : ∀ i, CochainIndex N (δ i)) (i q) :
    slc c (fun j => (y j).1) (fun j => (y j).2) i q = c (ix (Function.update y i q)) := by
  have a : (fun j => (Function.update y i q j).1) = Function.update (fun j => (y j).1) i q.1 :=
    funext fun j => Function.apply_update (fun j (z : CochainIndex N (δ j)) => z.1) y i q j
  have b : (fun j => (Function.update y i q j).2) = Function.update (fun j => (y j).2) i q.2 :=
    funext fun j => Function.apply_update (fun j (z : CochainIndex N (δ j)) => z.2) y i q j
  show _ = c (fe.symm fun j => (Function.update y i q j).1, fun j => (Function.update y i q j).2)
  rw [a, b]; rfl
abbrev productCoefficientSystem₂ : (symP N I).CoefficientSystem (∀ i, δ i) := Sym.CoefficientSystem.pi (fun _ => complexGLSymmetricSpace N) (-1) (Or.inr rfl) (generalLinearSymmetricSpace_sign N I) w
variable {X : Finset (Σₗ _ : I, ιP N) × (∀ i, δ i) → π.E} (hs : ∀ p, (symP N I).SmV π (X p))
def ent (i : I) (y : ∀ i, CochainIndex N (δ i)) : SmoothVectorEstimates.SmoothVectors₄ (SymmetricComplexGL N) (πi π i) :=
  ⟨X (ix y), Sym.smoothVector_factor_of_pi (fun _ => complexGLSymmetricSpace N) (-1) (Or.inr rfl) (generalLinearSymmetricSpace_sign N I) π (hs _) i⟩
theorem sl_mem (hX : X ∈ (productCoefficientSystem₂ w).RelativeLieCochains π) (i y) : (fun q => ent π hs i (Function.update y i q)) ∈ SmoothInvariantCochains (πi π i) (w i) := by
  have := (Sym.CoefficientSystem.pi_mem_Co (fun _ => complexGLSymmetricSpace N) (-1) (Or.inr rfl) (generalLinearSymmetricSpace_sign N I) w π X).1 hX i
    (fun j => (y j).1) (fun j => (y j).2)
  rw [show slc X (fun j => (y j).1) (fun j => (y j).2) i = fun q => X (ix (Function.update y i q)) from
    funext (slc_eq_ix_update X y i)] at this
  exact this
theorem sum_casimir_sub_eq_zero (hc : (symP N I).CasimirActsByScalar π (productCoefficientSystem₂ w).cas) (y) :
    ∑ i, (((w i).cas : ℂ) • X (ix y) - ((CasimirOnSmoothVectors (SymmetricComplexGL N) (πi π i) (ent π hs i y)).1 : π.E)) = 0 := by
  have h := hc _ (hs (ix y))
  rw [sum_lex, Fintype.sum_sigma] at h
  simp only [Sym.pi_lieDerivative_noncompactBasis, Sym.pi_lieDerivative_compactBasis] at h
  rw [← Finset.sum_sub_distrib, show (productCoefficientSystem₂ w).cas = ∑ i, (w i).cas from rfl, Complex.ofReal_sum, Finset.sum_smul] at h
  rw [Finset.sum_sub_distrib, ← h, sub_eq_zero]
  exact Finset.sum_congr rfl fun i _ => (Cas_coe (ent π hs i y)).symm
theorem slice_energy_eq_zero_of_casimirActsByScalar (hX : X ∈ (productCoefficientSystem₂ w).RelativeLieCochains π) (hc : (symP N I).CasimirActsByScalar π (productCoefficientSystem₂ w).cas) (i y) :
    en (w i) (fun q => ent π hs i (Function.update y i q)) = 0 := by
  let φ : I → (∀ i, CochainIndex N (δ i)) → ℂ := fun i y =>
    ⟪X (ix y), ((w i).cas : ℂ) • X (ix y) - ((CasimirOnSmoothVectors (SymmetricComplexGL N) (πi π i) (ent π hs i y)).1 : π.E)⟫_ℂ
  let T : I → ℝ := fun i => ∑ y, en (w i) (fun q => ent π hs i (Function.update y i q))
  have pos : ∀ j, (0 : ℝ) < Fintype.card (CochainIndex N (δ j)) := fun j => Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨y j⟩)
  have h1 : ∀ j, ((T j / Fintype.card (CochainIndex N (δ j)) : ℝ) : ℂ) = ∑ y, φ j y := fun j => by
    have n0 : (Fintype.card (CochainIndex N (δ j)) : ℂ) ≠ 0 := by exact_mod_cast (pos j).ne'
    rw [Complex.ofReal_div, Complex.ofReal_natCast, div_eq_iff n0, mul_comm, ← sum_sum_update_eq_card_mul j (φ j), Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun y _ => cochainForm_eq_sum_inner_casimir (w j) (sl_mem w π hs hX j y)
  have h2 : ∑ j, T j / Fintype.card (CochainIndex N (δ j)) = 0 := by
    rw [← Complex.ofReal_eq_zero, Complex.ofReal_sum, Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_comm]
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [← inner_sum, sum_casimir_sub_eq_zero w π hs hc, inner_zero_right]
  have nn : ∀ j, 0 ≤ T j := fun j => Finset.sum_nonneg fun _ _ => en_nonneg₂ _ _
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => div_nonneg (nn j) (pos j).le).1 h2 i (Finset.mem_univ _)
  have h4 : T i = 0 := (div_eq_zero_iff.1 h3).resolve_right (pos i).ne'
  exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => en_nonneg₂ _ _).1 h4 y (Finset.mem_univ _)
attribute [local instance] ProductIntegratedOperator.lgC
include hs in
theorem prod_id [m : MeasurableSpace (I → GC N)] [hb : BorelSpace (I → GC N)] (μ : Measure (GC N)) [μ.IsHaarMeasure]
    (ν : Measure (I → GC N)) (hν : ∀ s : I → Set (GC N), (∀ i, MeasurableSet (s i)) → ν (Set.univ.pi s) = ∏ i, μ (s i))
    {B : ∀ i, GC N → CochainMatrix N (δ i)} (hB : ∀ i, HtOne (w i) μ (B i))
    (hX : X ∈ (productCoefficientSystem₂ w).RelativeLieCochains π) (hc : (symP N I).CasimirActsByScalar π (productCoefficientSystem₂ w).cas) (p) :
    ∑ q, SimpleTraceFormula.Op π ν (fun g => ∏ i, B i (g i) (fe p.1 i, p.2 i) (fe q.1 i, q.2 i)) (X q) = X p := by
  have := ProductIntegratedOperator.uhC μ
  have hi : ∀ i a b, Integrable (fun g => B i g a b) μ := fun i => BumpSmoothing.ker_int μ (hB i).1.1
  let O : ∀ i, CochainIndex N (δ i) → CochainIndex N (δ i) → π.E →L[ℂ] π.E := fun i a b => SimpleTraceFormula.Op (πi π i) μ fun g => B i g a b
  let st : I → ((∀ i, CochainIndex N (δ i)) → π.E) → (∀ i, CochainIndex N (δ i)) → π.E := fun i c p => ∑ t, O i (p i) t (c (Function.update p i t))
  have f1 : ∀ i, st i (fun y => X (ix y)) = fun y => X (ix y) := fun i => funext fun y => by
    have h := one (w i) μ (πi π i) (hB i) (sl_mem w π hs hX i y) (slice_energy_eq_zero_of_casimirActsByScalar w π hs hX hc i y) (y i)
    rw [integral_finsetSum _ fun q _ => (πi π i).op_int (hi i _ q) _, Function.update_eq_self] at h
    exact (Finset.sum_congr rfl fun t _ => S.PlacewiseOperatorProducts.Op_ap (πi π i) μ (hi i _ t) _).trans h
  have f2 : ∀ l : List I, l.foldr st (fun y => X (ix y)) = fun y => X (ix y) := fun l => by
    induction l with
    | nil => rfl
    | cons i l ih => rw [List.foldr_cons, ih, f1]
  have hm : ∀ i, i ∈ (Finset.univ : Finset I).toList := fun i => Finset.mem_toList.2 (Finset.mem_univ i)
  have h := ProductIntegratedOperator.fold_ent st (fun c => c) O (fun _ _ _ => rfl) (fun y => X (ix y)) _ (Finset.nodup_toList Finset.univ) (ix.symm p)
  rw [f2, ← ix.symm.sum_comp] at h
  simp only [Equiv.apply_symm_apply] at h
  rw [h]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [if_pos fun j hj => absurd (hm j) hj,
    ProductIntegratedOperator.op_list' μ _ (Finset.nodup_toList Finset.univ) hm ν hν π (fun i g => B i g (fe p.1 i, p.2 i) (fe q.1 i, q.2 i))
      fun i => hi i _ _]
  rfl
end TwistedTraceFormula.KernelIntegralOperator
end
end
section
open scoped InnerProductSpace NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter LocalHarmonicAnalysis
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
open UnitaryBaseChange UnitaryTraceFormula SymplecticTransfer EisensteinContinuation.N S UnitaryBaseChange.SmoothVectorEstimates
attribute [local instance] complexPlaceLinearOrder
theorem homotopicKernelActsAsIdentity_holds : HomotopicKernelActsAsIdentity := by
  intro E _ _ n d l μ hμ hbox _ B hB π c hc hF e x hx
  haveI := d.lgH
  haveI := d.hG
  subst e
  have : FiniteDimensional ℂ ((SmoothInvariantCochains π (cfP l.hw)).map val) := Submodule.finiteDimensional_of_le (Submodule.map_comap_le _ _)
  have hx' := hx
  rw [← Co_eq (cfP l.hw) d.μG] at hx'
  obtain ⟨y, -, rfl⟩ := hx'
  funext p
  have h := KernelIntegralOperator.prod_id (fun i => UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) π (X := val y) (fun p => (y p).2) μ d.μG hbox hB hx hc p
  refine Eq.trans ?_ h
  simp only [S.ProductKernelOperator, LinearMap.pi_apply, LinearMap.sum_apply]
  rfl
end TwistedTraceFormula
end
end
section
open scoped InnerProductSpace NumberField Matrix Topology Classical
open NumberField MeasureTheory Filter LocalHarmonicAnalysis
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
open UnitaryBaseChange UnitaryTraceFormula S SymplecticTransfer EisensteinContinuation.N
attribute [local instance] complexPlaceLinearOrder
namespace S.LevelAwayFromPlace₃
section grp
variable {G : Type} [Group G]
theorem cnt (U : Subgroup G) (g0 : G) (hf : (UnitaryTraceComparison.dc U g0).Finite) (x : G) :
    (∑ c ∈ hf.toFinset, if c.out⁻¹ * x ∈ U then (1 : ℂ) else 0) =
      if ∃ u ∈ U, ∃ u' ∈ U, x = u * g0 * u' then 1 else 0 := by
  have key : ∀ c : G ⧸ U, c.out⁻¹ * x ∈ U ↔ c = (x : G ⧸ U) := fun c => by
    conv_rhs => rw [← QuotientGroup.out_eq' c]
    exact QuotientGroup.eq.symm
  simp only [key]
  by_cases h : ∃ u ∈ U, ∃ u' ∈ U, x = u * g0 * u'
  · rw [if_pos h]
    have hx : (x : G ⧸ U) ∈ UnitaryTraceComparison.dc U g0 := by
      obtain ⟨u, hu, u', hu', rfl⟩ := h
      refine ⟨u, hu, QuotientGroup.eq.2 ?_⟩
      simpa [mul_assoc] using U.inv_mem hu'
    rw [Finset.sum_ite_eq']
    simp [hx]
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun c hc => if_neg ?_
    rintro rfl
    obtain ⟨u, hu, e⟩ := hf.mem_toFinset.1 hc
    have e' := QuotientGroup.eq.1 e
    exact h ⟨u, hu, (x⁻¹ * (u * g0))⁻¹, U.inv_mem e', by group⟩
end grp
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] {N : ℕ}
def IsInLevelAwayFrom (J : ∀ w : Pl E, Subgroup (GLv (Fin N) w)) (v : Pl E) (x : SimpleTraceFormula.GF E N) : Prop := ∀ w, w ≠ v → SimpleTraceFormula.cp w x ∈ J w
theorem eps_r (J : ∀ w : Pl E, Subgroup (GLv (Fin N) w)) (v : Pl E) (x : SimpleTraceFormula.GF E N) (g : GLv (Fin N) v) :
    (∀ w, SimpleTraceFormula.cp w (x * UnitaryTraceFormula.inc v g) ∈ J w) ↔ IsInLevelAwayFrom J v x ∧ SimpleTraceFormula.cp v x * g ∈ J v := by
  constructor
  · intro h
    refine ⟨fun w hw => ?_, ?_⟩
    · simpa [(HeckeCommutation.inc_spec v g).2 w hw] using h w
    · simpa [(HeckeCommutation.inc_spec v g).1] using h v
  · rintro ⟨h1, h2⟩ w
    by_cases e : w = v
    · subst e; simpa [(HeckeCommutation.inc_spec w g).1] using h2
    · simpa [(HeckeCommutation.inc_spec v g).2 w e] using h1 w e
theorem eps_l (J : ∀ w : Pl E, Subgroup (GLv (Fin N) w)) (v : Pl E) (x : SimpleTraceFormula.GF E N) (g : GLv (Fin N) v) :
    (∀ w, SimpleTraceFormula.cp w ((UnitaryTraceFormula.inc v g)⁻¹ * x) ∈ J w) ↔ IsInLevelAwayFrom J v x ∧ g⁻¹ * SimpleTraceFormula.cp v x ∈ J v := by
  constructor
  · intro h
    refine ⟨fun w hw => ?_, ?_⟩
    · simpa [(HeckeCommutation.inc_spec v g).2 w hw] using h w
    · simpa [(HeckeCommutation.inc_spec v g).1] using h v
  · rintro ⟨h1, h2⟩ w
    by_cases e : w = v
    · subst e; simpa [(HeckeCommutation.inc_spec w g).1] using h2
    · simpa [(HeckeCommutation.inc_spec v g).2 w e] using h1 w e
theorem hT_eps (J : ∀ w : Pl E, Subgroup (GLv (Fin N) w)) (v : Pl E) (hv : J v = SymplecticTransfer.IntegralGLSubgroup v (Fin N)) (m : ℕ)
    (x : SimpleTraceFormula.GF E N) : UnitaryTraceFormula.hT v m (fun y => if ∀ w, SimpleTraceFormula.cp w y ∈ J w then (1 : ℂ) else 0) x =
      ∑ s ∈ (HeckeCommutation.finite_doubleCoset_integralGL v (UnitaryTraceFormula.tk v N m)).toFinset, if ∀ w, SimpleTraceFormula.cp w ((UnitaryTraceFormula.inc v s.out)⁻¹ * x) ∈ J w then (1 : ℂ) else 0 := by
  rw [HeckeMultiplicativity₂.hT_sum]
  simp only [eps_r, eps_l, hv]
  by_cases hP : IsInLevelAwayFrom J v x
  · simp only [hP, true_and]
    have e1 := cnt (SymplecticTransfer.IntegralGLSubgroup v (Fin N)) (UnitaryTraceFormula.tk v N m) (HeckeCommutation.finite_doubleCoset_integralGL v _) (SimpleTraceFormula.cp v x)
    have e2 := cnt (SymplecticTransfer.IntegralGLSubgroup v (Fin N)) (UnitaryTraceFormula.tk v N m)⁻¹ (HeckeCommutation.finite_doubleCoset_integralGL v _) (SimpleTraceFormula.cp v x)⁻¹
    rw [e1]
    have e3 : ∀ c : GLv (Fin N) v ⧸ SymplecticTransfer.IntegralGLSubgroup v (Fin N), (SimpleTraceFormula.cp v x * c.out ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin N)) ↔
        c.out⁻¹ * (SimpleTraceFormula.cp v x)⁻¹ ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin N) := fun c => by
      rw [← Subgroup.inv_mem_iff]; simp
    simp only [e3]
    rw [e2]
    congr 1
    refine propext ⟨?_, ?_⟩
    · rintro ⟨u, hu, u', hu', e⟩
      exact ⟨u'⁻¹, inv_mem hu', u⁻¹, inv_mem hu, by rw [← inv_inj, e]; group⟩
    · rintro ⟨u, hu, u', hu', e⟩
      exact ⟨u'⁻¹, inv_mem hu', u⁻¹, inv_mem hu, by rw [inv_eq_iff_eq_inv, e]; group⟩
  · simp [hP]
end S.LevelAwayFromPlace₃
open S.LevelAwayFromPlace₃ S.CompactIdempotent in
theorem S.pointwiseHeckeOperatorIdentity_holds : S.PointwiseHeckeOperatorIdentity := by
  intro E _ _ n d J V hJ s1 s2 ι G hc hinv v k a p
  have := d.hf
  have hv : J v.1 = SymplecticTransfer.IntegralGLSubgroup v.1 (Fin (n + 1)) := s2 _ v.2
  have j2e : ∀ z : SimpleTraceFormula.GF E (n + 1), UnitaryBaseChange.Glob.j2 d.g ((e0 E (n + 1)).symm z) = ((1, z) : AutomorphicRepresentationsGL.GA E (Fin (n + 1))) := fun z => by
    apply (UnitaryTraceFormula.eH E n).injective
    refine ((UnitaryTraceFormula.eH E n).apply_symm_apply _).trans ?_
    exact Prod.ext (by simp [UnitaryTraceFormula.adelicEquiv_fst]) (by simp [UnitaryTraceFormula.adelicEquiv_snd])
  set m := (k : ℕ) + 1 with hm
  let b : (GLv (Fin (n + 1)) v.1 ⧸ SymplecticTransfer.IntegralGLSubgroup v.1 (Fin (n + 1))) → FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) :=
    fun s => (e0 E (n + 1)).symm (UnitaryTraceFormula.inc v.1 s.out)
  have L : hR v.1 m (fun y => G (a.1, y) p) a.2 =
      ∑ s ∈ (HeckeCommutation.finite_doubleCoset_integralGL v.1 (UnitaryTraceFormula.tk v.1 (n + 1) m)).toFinset, G (a * UnitaryBaseChange.Glob.j2 d.g (b s)) p := by
    rw [hR, finsum_mem_eq_finite_toFinset_sum _ (HeckeCommutation.finite_doubleCoset_integralGL v.1 _)]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [b, j2e]
    exact congrArg (fun z => G z p) (Prod.ext (by simp) rfl)
  have e0i : ∀ s y, e0 E (n + 1) ((b s)⁻¹ * y) = (UnitaryTraceFormula.inc v.1 s.out)⁻¹ * e0 E (n + 1) y := fun s y => by
    simp [b, map_mul, map_inv]
  have K : ∀ y, hkP d J V (MvPolynomial.X (v, k)) y =
      ∑ s ∈ (HeckeCommutation.finite_doubleCoset_integralGL v.1 (UnitaryTraceFormula.tk v.1 (n + 1) m)).toFinset, S.CompactIdempotent.eK d.μf (K1 J) ((b s)⁻¹ * y) := fun y => by
    rw [hkP_eq_hkF, hP_X, ← hkF_eps_eq_compactIdempotent]
    have h := hT_eps J v.1 hv m (e0 E (n + 1) y)
    show (d.μf.real (K1 J : Set (FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)))))⁻¹ • UnitaryTraceFormula.hT v.1 m (eps J) (e0 E (n + 1) y) = _
    rw [show UnitaryTraceFormula.hT v.1 m (eps J) (e0 E (n + 1) y) = _ from h, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [hkF, e0i]
    rfl
  have I : ∀ y, hkP d J V (MvPolynomial.X (v, k)) y * G (a * UnitaryBaseChange.Glob.j2 d.g y) p =
      ∑ s ∈ (HeckeCommutation.finite_doubleCoset_integralGL v.1 (UnitaryTraceFormula.tk v.1 (n + 1) m)).toFinset,
        S.CompactIdempotent.eK d.μf (K1 J) ((b s)⁻¹ * y) * G (a * UnitaryBaseChange.Glob.j2 d.g (b s)) p := fun y => by
    rw [K, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases h : (b s)⁻¹ * y ∈ K1 J
    · congr 1
      have e : y = b s * ((b s)⁻¹ * y) := by group
      have h2 := congrFun (hinv (e0 E (n + 1) ((b s)⁻¹ * y)) ((mem_K1 J).1 h) (a * UnitaryBaseChange.Glob.j2 d.g (b s))) p
      rw [ContinuousMulEquiv.symm_apply_apply, mul_assoc, ← map_mul, ← e] at h2
      exact h2
    · rw [S.CompactIdempotent.compactIdempotent_eq_zero_of_notMem d.μf h, zero_mul, zero_mul]
  rw [L]
  unfold S.opFinF
  simp only [I]
  have ki := S.CompactIdempotent.integrable_compactIdempotent d.μf (K1_open J hJ) (K1_compact J hJ)
  rw [integral_finsetSum _ fun s _ => (ki.comp_mul_left (b s)⁻¹).mul_const _]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [integral_mul_const, integral_mul_left_eq_self (S.CompactIdempotent.eK d.μf (K1 J)) (b s)⁻¹,
    S.CompactIdempotent.integral_eK_eq_one d.μf (K1_open J hJ) (K1_compact J hJ), one_mul]
end TwistedTraceFormula
end
end
section
open Finset PowerSeries
set_option linter.unusedSectionVars false
noncomputable section
namespace TwistedTraceFormula.S
variable {K : CharactersWithLocalConditions.Fld} [NumberField K] {n : ℕ}
theorem mul_realPlaceInclusion_comm (w : AutomorphicRepresentationsGL.RP K) (x : AutomorphicRepresentationsGL.GA K (Fin n)) (hx : x.1.1 w = 1) (g : GL (Fin n) ℝ) :
    x * AutomorphicRepresentationsGL.jR w g = AutomorphicRepresentationsGL.jR w g * x := by
  refine Prod.ext (Prod.ext (funext fun w' => ?_) (by simp [AutomorphicRepresentationsGL.jR])) (by simp [AutomorphicRepresentationsGL.jR])
  by_cases h : w' = w
  · subst h; simp [AutomorphicRepresentationsGL.jR, hx]
  · simp [AutomorphicRepresentationsGL.jR, Pi.mulSingle_apply, h]
theorem mul_complexPlaceInclusion_comm (w : AutomorphicRepresentationsGL.CP K) (x : AutomorphicRepresentationsGL.GA K (Fin n)) (hx : x.1.2 w = 1) (g : GL (Fin n) ℂ) :
    x * AutomorphicRepresentationsGL.jC w g = AutomorphicRepresentationsGL.jC w g * x := by
  refine Prod.ext (Prod.ext (by simp [AutomorphicRepresentationsGL.jC]) (funext fun w' => ?_)) (by simp [AutomorphicRepresentationsGL.jC])
  by_cases h : w' = w
  · subst h; simp [AutomorphicRepresentationsGL.jC, hx]
  · simp [AutomorphicRepresentationsGL.jC, Pi.mulSingle_apply, h]
theorem induced_comp_mul_right {l : UnitaryConverseTheorem.Lev n} {ρ : ∀ i, AutomorphicRepresentationsGL.Cusp K (Fin (l.m i))} {z : Fin l.β.r → ℂ} {R : UnitaryConverseTheorem.LeviCuspRealisation l ρ}
    {Φ : AutomorphicRepresentationsGL.GA K (Fin n) → R.B.E} (hI : IsInducedRepresentationElement l z R Φ) (y : AutomorphicRepresentationsGL.GA K (Fin n)) : IsInducedRepresentationElement l z R fun x => Φ (x * y) where
  cont := hI.cont.comp (continuous_mul_right y)
  ne := by obtain ⟨a, ha⟩ := hI.ne; exact ⟨a * y⁻¹, by simpa using ha⟩
  eqv y' p a h := by simp only [mul_assoc]; exact hI.eqv y' p (a * y) h
  eqvA t p a h := by simp only [mul_assoc]; exact hI.eqvA t p (a * y) h
theorem bI_mul (l : UnitaryConverseTheorem.Lev n) (i : Fin l.β.r) (a b : AutomorphicRepresentationsGL.GA K (Fin (l.m i))) : bI l i (a * b) = bI l i a * bI l i b := by
  simp only [bI, AutomorphicRepresentationsGL.normOneProj_mul, Pi.mulSingle_mul]
theorem smooth_matrixCoefficient {𝕜 : Type} [RCLike 𝕜] {m : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (rho : GL (Fin m) 𝕜 →* (E ≃ₗᵢ[ℂ] E)) (v : E)
    (hv : ∀ ℓ : E →L[ℂ] ℂ, AutomorphicRepresentationsGL.SmoothG fun g => ℓ (rho g v)) (ℓ : E →L[ℂ] ℂ) :
    SmJ (MonoidHom.id _) fun g => ℓ (rho g v) := by
  intro b
  have := hv (ℓ.comp ((rho b).toContinuousLinearEquiv : E →L[ℂ] E))
  simpa [map_mul, LinearIsometryEquiv.coe_mul] using this
theorem blockOffset_eq_sum_filter_lt (l : UnitaryConverseTheorem.Lev n) (i : Fin l.β.r) :
    (MatrixPowerCommutators.IndicesBeforeBlock l.β.blk i : ℂ) = ((∑ j ∈ univ.filter (· < i), l.m j : ℕ) : ℂ) := by
  congr 1
  rw [MatrixPowerCommutators.IndicesBeforeBlock, Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (s := univ.filter fun c => l.β.blk c < i)
    (t := univ.filter (· < i)) (g := l.β.blk) (fun c hc => by simpa using hc)]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [← Finset.card_eq_sum_ones, ← ProjectionCommutation.m_eq, Fintype.card_subtype, Finset.filter_filter]
  congr 1; ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact ⟨fun h => h.2, fun h => ⟨h ▸ hj, h⟩⟩
theorem shiftEq (l : UnitaryConverseTheorem.Lev n) (z : Fin l.β.r → ℂ) (i : Fin l.β.r) :
    ((l.m i : ℂ) - 1) / 2 + ((MatrixPowerCommutators.IndicesBeforeBlock l.β.blk i : ℂ) + (z i + halfModulusExponent₃ l i)) = z i + ((n : ℂ) - 1) / 2 := by
  have hs : (n : ℂ) = ((∑ j ∈ univ.filter (· < i), l.m j : ℕ) : ℂ) + l.m i +
      ((∑ j ∈ univ.filter (i < ·), l.m j : ℕ) : ℂ) := by
    have hn : (n : ℂ) = ((∑ j, l.m j : ℕ) : ℂ) := by rw [ProjectionCommutation.sum_m l]
    rw [hn]
    have : (univ : Finset (Fin l.β.r)) = (univ.filter (· < i)) ∪ ({i} ∪ univ.filter (i < ·)) := by
      ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rcases lt_trichotomy j i with h | h | h <;> simp [h]
    conv_lhs => rw [this]
    rw [Finset.sum_union, Finset.sum_union, Finset.sum_singleton]
    · push_cast; ring
    · simp
    · rw [Finset.disjoint_left]; intro j hj hj'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_singleton] at hj hj'
      rcases hj' with h | h
      · exact lt_irrefl _ (h ▸ hj)
      · exact lt_asymm hj h
  rw [blockOffset_eq_sum_filter_lt, halfModulusExponent₃, hs]; push_cast; ring
theorem smooth_matrixCoefficient_of_mul {𝕜 : Type} [RCLike 𝕜] {m : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (rho : GL (Fin m) 𝕜 → (E ≃ₗᵢ[ℂ] E)) (hrho : ∀ a b, rho (a * b) = rho a * rho b) (v : E)
    (hv : ∀ ℓ : E →L[ℂ] ℂ, AutomorphicRepresentationsGL.SmoothG fun g => ℓ (rho g v)) (ℓ : E →L[ℂ] ℂ) :
    SmJ (MonoidHom.id _) fun g => ℓ (rho g v) := by
  intro b
  have := hv (ℓ.comp ((rho b).toContinuousLinearEquiv : E →L[ℂ] E))
  simpa [hrho, LinearIsometryEquiv.coe_mul] using this
theorem multisetProduct_bind {ι : Type} [Fintype ι] (F : ι → Multiset ℂ) (s : ℂ) :
    ppP (univ.val.bind F) s = ∏ i, ppP (F i) s := by
  simp only [ppP, Multiset.map_bind, Multiset.prod_bind]; rfl
theorem dual_ne {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {v : E} (hv : v ≠ 0) :
    ∃ ℓ : E →L[ℂ] ℂ, ℓ v ≠ 0 := by
  obtain ⟨g, -, hg⟩ := exists_dual_vector ℂ v (norm_ne_zero_iff.2 hv)
  exact ⟨g, by rw [hg]; exact Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hv)⟩
end TwistedTraceFormula.S
end
end
section
open Finset PowerSeries
set_option linter.unusedSectionVars false
noncomputable section
namespace TwistedTraceFormula.S
variable {K : CharactersWithLocalConditions.Fld} [NumberField K] {n : ℕ} {l : UnitaryConverseTheorem.Lev n} {ρ : ∀ i, AutomorphicRepresentationsGL.Cusp K (Fin (l.m i))}
  {z : Fin l.β.r → ℂ} {R : UnitaryConverseTheorem.LeviCuspRealisation l ρ} {Φ : AutomorphicRepresentationsGL.GA K (Fin n) → R.B.E}
theorem gelfandTrace_block_eigen_real (hB : BlockCoefficientsGelfandEigenvalues l R) {τ : K →+* ℂ} (h : (NumberField.InfinitePlace.mk τ).IsReal) (i : Fin l.β.r)
    (γ : ℕ → ℂ) (hγ : PerelomovPopovGeneratingIdentity γ (((ρ i).inf τ).map (· + ((l.m i : ℂ) - 1) / 2))) (v : R.B.E)
    (h1 : ∀ (w' : AutomorphicRepresentationsGL.RP K) (ℓ' : R.B.E →L[ℂ] ℂ), AutomorphicRepresentationsGL.SmoothG fun g : GL (Fin (l.m i)) ℝ =>
      ℓ' (R.B.ρ (bI l i (AutomorphicRepresentationsGL.jR w' g)) v))
    (h2 : ∀ (w' : AutomorphicRepresentationsGL.CP K) (ℓ' : R.B.E →L[ℂ] ℂ), AutomorphicRepresentationsGL.SmoothG fun g : GL (Fin (l.m i)) ℂ =>
      ℓ' (R.B.ρ (bI l i (AutomorphicRepresentationsGL.jC w' g)) v)) (ℓ' : R.B.E →L[ℂ] ℂ) (t : ℕ) :
    gelfandInvariantTrace (eR (MonoidHom.id _)) t (fun g => ℓ' (R.B.ρ (bI l i (AutomorphicRepresentationsGL.jR ⟨_, h⟩ g)) v)) =
      γ t • (fun g => ℓ' (R.B.ρ (bI l i (AutomorphicRepresentationsGL.jR ⟨_, h⟩ g)) v)) := by
  have e := gelfandTrace_of_archEigen_real opsRC (fun y => ℓ' (R.B.ρ (bI l i y) v)) τ _ h (hB i τ v h1 h2 ℓ') γ hγ t
  funext g
  have := gelfandTrace_real_comp_hom (AutomorphicRepresentationsGL.jR ⟨_, h⟩) (fun y => ℓ' (R.B.ρ (bI l i y) v)) 1 t g
  simp only [one_mul] at this
  rw [← this, e]; rfl
theorem rho_bI_mul {𝕜 : Type} [RCLike 𝕜] (R : UnitaryConverseTheorem.LeviCuspRealisation l ρ) (i : Fin l.β.r)
    (j : GL (Fin (l.m i)) 𝕜 →* AutomorphicRepresentationsGL.GA K (Fin (l.m i))) (a b : GL (Fin (l.m i)) 𝕜) :
    R.B.ρ (bI l i (j (a * b))) = R.B.ρ (bI l i (j a)) * R.B.ρ (bI l i (j b)) := by
  have e : bI l i (j (a * b)) = bI l i (j a) * bI l i (j b) := by rw [j.map_mul]; exact bI_mul l i _ _
  rw [e]; exact R.B.ρ.map_mul _ _
theorem blockInvariant_real_eq_sum_choose (hlb : ParabolicEigenvalueBlockStatement) (hbp : BlockMatrixPowerRestriction) (htg : TwistedGelfandTraceShift) (hsm : InducedSmooth) (hlv : IndLevV) (hI : IsInducedRepresentationElement l z R Φ) (hB : BlockCoefficientsGelfandEigenvalues l R)
    (smR : ∀ (w : AutomorphicRepresentationsGL.RP K) (a : AutomorphicRepresentationsGL.GA K (Fin n)) (ℓ : R.B.E →L[ℂ] ℂ), AutomorphicRepresentationsGL.SmoothG fun g : GL (Fin n) ℝ => ℓ (Φ (a * AutomorphicRepresentationsGL.jR w g)))
    (smC : ∀ (w : AutomorphicRepresentationsGL.CP K) (a : AutomorphicRepresentationsGL.GA K (Fin n)) (ℓ : R.B.E →L[ℂ] ℂ), AutomorphicRepresentationsGL.SmoothG fun g : GL (Fin n) ℂ => ℓ (Φ (a * AutomorphicRepresentationsGL.jC w g)))
    {τ : K →+* ℂ} (h : (NumberField.InfinitePlace.mk τ).IsReal) (k : GL (Fin n) ℝ) (ℓ : R.B.E →L[ℂ] ℂ)
    (i : Fin l.β.r) (γ : ℕ → ℂ) (hγ : PerelomovPopovGeneratingIdentity γ (((ρ i).inf τ).map (· + ((l.m i : ℂ) - 1) / 2))) (t : ℕ)
    (x : AutomorphicRepresentationsGL.GA K (Fin n)) (hx : x ∈ BlockDiagonalCommutingPoints l.β (AutomorphicRepresentationsGL.jR ⟨_, h⟩)) :
    ∑ a ∈ univ.filter (fun a => l.β.blk a = i), pw (EbO (eR (AutomorphicRepresentationsGL.jR ⟨_, h⟩)) l.β.blk i (MatrixPowerCommutators.IndicesBeforeBlock l.β.blk i)) t a a
      (fun x => ℓ (Φ (x * AutomorphicRepresentationsGL.jR ⟨_, h⟩ k))) x =
      (∑ j ∈ range (t + 1), (t.choose j : ℂ) * ((MatrixPowerCommutators.IndicesBeforeBlock l.β.blk i : ℂ) + (z i + halfModulusExponent₃ l i)) ^ (t - j) * γ j) *
        ℓ (Φ (x * AutomorphicRepresentationsGL.jR ⟨_, h⟩ k)) := by
  have hIk := induced_comp_mul_right hI (AutomorphicRepresentationsGL.jR ⟨_, h⟩ k)
  obtain ⟨ℓ', y, hly⟩ := (hlv _ n l ρ z R _ hIk).1 ⟨_, h⟩ i x ℓ ((hlb _ n l.β).1 ⟨_, h⟩ x hx)
  have hvs := hsm _ n l ρ z R Φ hI smR smC i (y * AutomorphicRepresentationsGL.jR ⟨_, h⟩ k)
  have hψ : SmJ (MonoidHom.id _) (fun g => ℓ' (R.B.ρ (bI l i (AutomorphicRepresentationsGL.jR ⟨_, h⟩ g)) (Φ (y * AutomorphicRepresentationsGL.jR ⟨_, h⟩ k)))) :=
    smooth_matrixCoefficient_of_mul (𝕜 := ℝ) (m := l.m i) (E := R.B.E) (fun g => R.B.ρ (bI l i (AutomorphicRepresentationsGL.jR ⟨_, h⟩ g)))
      (rho_bI_mul R i (AutomorphicRepresentationsGL.jR ⟨_, h⟩)) _ (hvs.1 _) ℓ'
  have e1 := (hbp n l i (AutomorphicRepresentationsGL.GA K (Fin n)) (MatrixPowerCommutators.IndicesBeforeBlock l.β.blk i) t).1 (AutomorphicRepresentationsGL.jR ⟨_, h⟩)
    (fun x => ℓ (Φ (x * AutomorphicRepresentationsGL.jR ⟨_, h⟩ k))) x 1
  have hF : (fun g' => ℓ (Φ (x * AutomorphicRepresentationsGL.jR ⟨_, h⟩ (blockGLEmbedding l i g') * AutomorphicRepresentationsGL.jR ⟨_, h⟩ k))) =
      fun g => ((|g.val.det| : ℝ) : ℂ) ^ (z i + halfModulusExponent₃ l i) *
        ℓ' (R.B.ρ (bI l i (AutomorphicRepresentationsGL.jR ⟨_, h⟩ g)) (Φ (y * AutomorphicRepresentationsGL.jR ⟨_, h⟩ k))) := funext hly
  rw [hF, ← Finset.sum_apply (1 : GL (Fin (l.m i)) ℝ) univ, (htg (l.m i) _ (z i + halfModulusExponent₃ l i) t).1 _ hψ] at e1
  have hx1 := hly 1
  simp only [map_one, mul_one] at e1 hx1
  rw [e1, hx1]
  simp only [gelfandTrace_block_eigen_real hB h i γ hγ _ hvs.1 hvs.2 ℓ']
  simp only [Pi.smul_apply, smul_eq_mul, Units.val_one, Matrix.det_one, abs_one, Complex.ofReal_one,
    Complex.one_cpow, one_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [map_one]
  ring
end TwistedTraceFormula.S
end
end
section

end
section
open Finset PowerSeries
set_option linter.unusedSectionVars false
noncomputable section
namespace TwistedTraceFormula.S
namespace UnipotentInvariantGelfandOperators
open Complex (I)
variable {K : CharactersWithLocalConditions.Fld} [NumberField K] {n : ℕ} {l : UnitaryConverseTheorem.Lev n} {ρ : ∀ i, AutomorphicRepresentationsGL.Cusp K (Fin (l.m i))}
  {z : Fin l.β.r → ℂ} {R : UnitaryConverseTheorem.LeviCuspRealisation l ρ} {Φ : AutomorphicRepresentationsGL.GA K (Fin n) → R.B.E}
open Classical in
abbrev sg (τ : K →+* ℂ) : ℂ := if τ = (NumberField.InfinitePlace.mk τ).embedding then -I else I
abbrev complexPlaceOfEmbedding₃ {τ : K →+* ℂ} (h : ¬ (NumberField.InfinitePlace.mk τ).IsReal) : AutomorphicRepresentationsGL.CP K :=
  ⟨_, NumberField.InfinitePlace.not_isReal_iff_isComplex.1 h⟩
theorem sign_eq_I_or_neg_I (τ : K →+* ℂ) : sg τ = I ∨ sg τ = -I := by
  simp only [sg]; split_ifs <;> simp
theorem gelfandTrace_block_eigen_complex (hB : BlockCoefficientsGelfandEigenvalues l R) {τ : K →+* ℂ} (h : ¬ (NumberField.InfinitePlace.mk τ).IsReal) (i : Fin l.β.r)
    (γ : ℕ → ℂ) (hγ : PerelomovPopovGeneratingIdentity γ (((ρ i).inf τ).map (· + ((l.m i : ℂ) - 1) / 2))) (v : R.B.E)
    (h1 : ∀ (w' : AutomorphicRepresentationsGL.RP K) (ℓ' : R.B.E →L[ℂ] ℂ), AutomorphicRepresentationsGL.SmoothG fun g : GL (Fin (l.m i)) ℝ =>
      ℓ' (R.B.ρ (bI l i (AutomorphicRepresentationsGL.jR w' g)) v))
    (h2 : ∀ (w' : AutomorphicRepresentationsGL.CP K) (ℓ' : R.B.E →L[ℂ] ℂ), AutomorphicRepresentationsGL.SmoothG fun g : GL (Fin (l.m i)) ℂ =>
      ℓ' (R.B.ρ (bI l i (AutomorphicRepresentationsGL.jC w' g)) v)) (ℓ' : R.B.E →L[ℂ] ℂ) (t : ℕ) :
    gelfandInvariantTrace (eH (sg τ) (MonoidHom.id _)) t (fun g => ℓ' (R.B.ρ (bI l i (AutomorphicRepresentationsGL.jC (complexPlaceOfEmbedding₃ h) g)) v)) =
      γ t • (fun g => ℓ' (R.B.ρ (bI l i (AutomorphicRepresentationsGL.jC (complexPlaceOfEmbedding₃ h) g)) v)) := by
  have e := gelfandTrace_of_archEigen_complex opsRC (fun y => ℓ' (R.B.ρ (bI l i y) v)) τ _ h (hB i τ v h1 h2 ℓ') γ hγ t
  funext g
  have := gelfandTrace_complex_comp_hom (sg τ) (AutomorphicRepresentationsGL.jC (complexPlaceOfEmbedding₃ h)) (fun y => ℓ' (R.B.ρ (bI l i y) v)) 1 t g
  simp only [one_mul] at this
  rw [← this, e]; rfl
theorem blockInvariant_complex_eq_sum_choose (hI : IsInducedRepresentationElement l z R Φ) (hB : BlockCoefficientsGelfandEigenvalues l R)
    (smR : ∀ (w : AutomorphicRepresentationsGL.RP K) (a : AutomorphicRepresentationsGL.GA K (Fin n)) (ℓ : R.B.E →L[ℂ] ℂ), AutomorphicRepresentationsGL.SmoothG fun g : GL (Fin n) ℝ => ℓ (Φ (a * AutomorphicRepresentationsGL.jR w g)))
    (smC : ∀ (w : AutomorphicRepresentationsGL.CP K) (a : AutomorphicRepresentationsGL.GA K (Fin n)) (ℓ : R.B.E →L[ℂ] ℂ), AutomorphicRepresentationsGL.SmoothG fun g : GL (Fin n) ℂ => ℓ (Φ (a * AutomorphicRepresentationsGL.jC w g)))
    {τ : K →+* ℂ} (h : ¬ (NumberField.InfinitePlace.mk τ).IsReal) (k : GL (Fin n) ℂ) (ℓ : R.B.E →L[ℂ] ℂ)
    (i : Fin l.β.r) (γ : ℕ → ℂ) (hγ : PerelomovPopovGeneratingIdentity γ (((ρ i).inf τ).map (· + ((l.m i : ℂ) - 1) / 2))) (t : ℕ)
    (x : AutomorphicRepresentationsGL.GA K (Fin n)) (hx : x ∈ BlockDiagonalCommutingPoints l.β (AutomorphicRepresentationsGL.jC (complexPlaceOfEmbedding₃ h))) :
    ∑ a ∈ univ.filter (fun a => l.β.blk a = i), pw (EbO (eH (sg τ) (AutomorphicRepresentationsGL.jC (complexPlaceOfEmbedding₃ h))) l.β.blk i (MatrixPowerCommutators.IndicesBeforeBlock l.β.blk i)) t a a
      (fun x => ℓ (Φ (x * AutomorphicRepresentationsGL.jC (complexPlaceOfEmbedding₃ h) k))) x =
      (∑ j ∈ range (t + 1), (t.choose j : ℂ) * ((MatrixPowerCommutators.IndicesBeforeBlock l.β.blk i : ℂ) + (z i + halfModulusExponent₃ l i)) ^ (t - j) * γ j) *
        ℓ (Φ (x * AutomorphicRepresentationsGL.jC (complexPlaceOfEmbedding₃ h) k)) := by
  have hIk := induced_comp_mul_right hI (AutomorphicRepresentationsGL.jC (complexPlaceOfEmbedding₃ h) k)
  obtain ⟨ℓ', y, hly⟩ := (indLevV _ n l ρ z R _ hIk).2 (complexPlaceOfEmbedding₃ h) i x ℓ ((parabolicEigenvalueBlock_holds _ n l.β).2 (complexPlaceOfEmbedding₃ h) x hx)
  have hvs := indSm _ n l ρ z R Φ hI smR smC i (y * AutomorphicRepresentationsGL.jC (complexPlaceOfEmbedding₃ h) k)
  have hψ : SmJ (MonoidHom.id _) (fun g => ℓ' (R.B.ρ (bI l i (AutomorphicRepresentationsGL.jC (complexPlaceOfEmbedding₃ h) g)) (Φ (y * AutomorphicRepresentationsGL.jC (complexPlaceOfEmbedding₃ h) k)))) :=
    smooth_matrixCoefficient_of_mul (𝕜 := ℂ) (m := l.m i) (E := R.B.E) (fun g => R.B.ρ (bI l i (AutomorphicRepresentationsGL.jC (complexPlaceOfEmbedding₃ h) g)))
      (rho_bI_mul R i (AutomorphicRepresentationsGL.jC (complexPlaceOfEmbedding₃ h))) _ (hvs.2 _) ℓ'
  have e1 := (blkPw n l i (AutomorphicRepresentationsGL.GA K (Fin n)) (MatrixPowerCommutators.IndicesBeforeBlock l.β.blk i) t).2 (sg τ) (AutomorphicRepresentationsGL.jC (complexPlaceOfEmbedding₃ h))
    (fun x => ℓ (Φ (x * AutomorphicRepresentationsGL.jC (complexPlaceOfEmbedding₃ h) k))) x 1
  have hF : (fun g' => ℓ (Φ (x * AutomorphicRepresentationsGL.jC (complexPlaceOfEmbedding₃ h) (blockGLEmbedding l i g') * AutomorphicRepresentationsGL.jC (complexPlaceOfEmbedding₃ h) k))) =
      fun g => ((‖g.val.det‖ : ℝ) : ℂ) ^ (2 * (z i + halfModulusExponent₃ l i)) *
        ℓ' (R.B.ρ (bI l i (AutomorphicRepresentationsGL.jC (complexPlaceOfEmbedding₃ h) g)) (Φ (y * AutomorphicRepresentationsGL.jC (complexPlaceOfEmbedding₃ h) k))) := funext hly
  rw [hF, ← Finset.sum_apply (1 : GL (Fin (l.m i)) ℂ) univ,
    (twGtr (l.m i) _ (z i + halfModulusExponent₃ l i) t).2 _ _ (sign_eq_I_or_neg_I τ) hψ] at e1
  have hx1 := hly 1
  simp only [map_one, mul_one] at e1 hx1
  rw [e1, hx1]
  simp only [gelfandTrace_block_eigen_complex hB h i γ hγ _ hvs.1 hvs.2 ℓ']
  simp only [Pi.smul_apply, smul_eq_mul, Units.val_one, Matrix.det_one, norm_one, Complex.ofReal_one,
    Complex.one_cpow, one_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [map_one]
  ring
theorem opsInv {H : Type} [Group H] (β : SymplecticTransfer.Blocks n) {s : ℂ} (hs : s = I ∨ s = -I) (j : GL (Fin n) ℂ →* H) :
    IsGeneralLinearLieAction (eH s j) (fun f => SmJ j f ∧ ∀ u ∈ BlockUnipotentMatrices₂ (𝕜 := ℂ) β, ∀ x, f (j u * x) = f x) :=
  ((opsRC n H).2 s j hs).and (fun _ _ _ => rfl)
    (fun f g hf hg u hu x => by simp only [Pi.add_apply, hf u hu x, hg u hu x])
    (fun c f hf u hu x => by simp only [Pi.smul_apply, hf u hu x])
    (fun a b f _ hP u hu x => by
      have key : ∀ X, AutomorphicRepresentationsGL.lieDerivativeAlong j X f (j u * x) = AutomorphicRepresentationsGL.lieDerivativeAlong j X f x := by
        intro X; simp only [AutomorphicRepresentationsGL.lieDerivativeAlong, mul_assoc, hP u hu]
      simp only [eH, Pi.smul_apply, Pi.add_apply, key])
theorem generating_identity_complexPlace (hI : IsInducedRepresentationElement l z R Φ) (hB : BlockCoefficientsGelfandEigenvalues l R)
    (smR : ∀ (w : AutomorphicRepresentationsGL.RP K) (a : AutomorphicRepresentationsGL.GA K (Fin n)) (ℓ : R.B.E →L[ℂ] ℂ), AutomorphicRepresentationsGL.SmoothG fun g : GL (Fin n) ℝ => ℓ (Φ (a * AutomorphicRepresentationsGL.jR w g)))
    (smC : ∀ (w : AutomorphicRepresentationsGL.CP K) (a : AutomorphicRepresentationsGL.GA K (Fin n)) (ℓ : R.B.E →L[ℂ] ℂ), AutomorphicRepresentationsGL.SmoothG fun g : GL (Fin n) ℂ => ℓ (Φ (a * AutomorphicRepresentationsGL.jC w g)))
    {τ : K →+* ℂ} (h : ¬ (NumberField.InfinitePlace.mk τ).IsReal) (lam : Multiset ℂ)
    (hA : ∀ ℓ : R.B.E →L[ℂ] ℂ, HasGelfandEigenvalues (fun a => ℓ (Φ a)) τ lam) (γ : ℕ → ℂ)
    (hγ : PerelomovPopovGeneratingIdentity γ (lam.map (· + ((n : ℂ) - 1) / 2))) (γb : Fin l.β.r → ℕ → ℂ)
    (hγb : ∀ i, PerelomovPopovGeneratingIdentity (γb i) (((ρ i).inf τ).map (· + ((l.m i : ℂ) - 1) / 2))) :
    1 - X * PowerSeries.mk γ = ∏ i, (1 - X * PowerSeries.mk fun t => ∑ j ∈ range (t + 1),
      (t.choose j : ℂ) * ((MatrixPowerCommutators.IndicesBeforeBlock l.β.blk i : ℂ) + (z i + halfModulusExponent₃ l i)) ^ (t - j) * γb i j) := by
  obtain ⟨a, ha⟩ := hI.ne
  obtain ⟨ℓ, hℓ⟩ := dual_ne ha
  set J : GL (Fin n) ℂ →* AutomorphicRepresentationsGL.GA K (Fin n) := AutomorphicRepresentationsGL.jC (complexPlaceOfEmbedding₃ h) with hJ
  set k : GL (Fin n) ℂ := a.1.2 (complexPlaceOfEmbedding₃ h) with hk
  set o := a * J k⁻¹ with ho
  have ow : o.1.2 (complexPlaceOfEmbedding₃ h) = 1 := by
    simp [ho, hJ, AutomorphicRepresentationsGL.jC, hk]
  have oJ : o * J k = a := by rw [ho, mul_assoc, ← map_mul]; simp
  have hoΛ : o ∈ BlockDiagonalCommutingPoints l.β J := ⟨o, 1, fun a b hab => by
    have : a ≠ b := fun e => hab (by rw [e])
    simp [Matrix.one_apply, this], by simp, fun g => mul_complexPlaceInclusion_comm (complexPlaceOfEmbedding₃ h) o ow g⟩
  have hs := sign_eq_I_or_neg_I τ
  have hne : ℓ (Φ (o * J k)) ≠ 0 := by rw [oJ]; exact hℓ
  have hS : SmJ J (fun x => ℓ (Φ (x * J k))) := fun b => by
    have := smoothG_mul_left_right (smC (complexPlaceOfEmbedding₃ h) b ℓ) 1 k
    simpa [hJ, mul_assoc, map_mul] using this
  have hP : ∀ u ∈ BlockUnipotentMatrices₂ (𝕜 := ℂ) l.β, ∀ x, (fun x => ℓ (Φ (x * J k))) (J u * x) = (fun x => ℓ (Φ (x * J k))) x := by
    intro u hu x
    simp only [mul_assoc]
    rw [(indLev _ n l ρ z R Φ hI).2.1 (complexPlaceOfEmbedding₃ h) u _ hu]
  obtain ⟨γ', hγ', hm⟩ := hcF (opsInv l.β hs J) l.β.blk (BlockDiagonalCommutingPoints l.β J)
    (fun a b hab f _ hz x hx => (raiseVan n l.β _).2.2.2 (sg τ) J f hz a b hab x hx)
    (fun a b hab f hf x hx => (raiseVan n l.β _).2.1 (sg τ) J f hf.2 a b hab x hx)
    (fun x => ℓ (Φ (x * J k))) ⟨hS, hP⟩
    (fun i t => ∑ j ∈ range (t + 1), (t.choose j : ℂ) * ((MatrixPowerCommutators.IndicesBeforeBlock l.β.blk i : ℂ) + (z i + halfModulusExponent₃ l i)) ^ (t - j) * γb i j)
    (fun i t x hx => blockInvariant_complex_eq_sum_choose hI hB smR smC h k ℓ i (γb i) (hγb i) t x hx)
  have e : γ' = γ := by
    funext m
    have h1 := hm m o hoΛ
    have h2 := congrFun ((gtrRt n _ m fun a => ℓ (Φ a)).2 (sg τ) J k hs fun b => smC (complexPlaceOfEmbedding₃ h) b ℓ) o
    have h3 := congrFun (gelfandTrace_of_archEigen_complex opsRC (fun a => ℓ (Φ a)) τ lam h (hA ℓ) γ hγ m) (o * J k)
    rw [h2, h3] at h1
    simp only [Pi.smul_apply, smul_eq_mul] at h1
    exact (mul_right_cancel₀ hne h1).symm
  rw [← e]; exact hγ'
end UnipotentInvariantGelfandOperators
end TwistedTraceFormula.S
end
end
section
open Finset PowerSeries
set_option linter.unusedSectionVars false
noncomputable section
namespace TwistedTraceFormula.S
namespace UnipotentInvariantGelfandOperators
variable {K : CharactersWithLocalConditions.Fld} [NumberField K] {n : ℕ} {l : UnitaryConverseTheorem.Lev n} {ρ : ∀ i, AutomorphicRepresentationsGL.Cusp K (Fin (l.m i))}
  {z : Fin l.β.r → ℂ} {R : UnitaryConverseTheorem.LeviCuspRealisation l ρ} {Φ : AutomorphicRepresentationsGL.GA K (Fin n) → R.B.E}
theorem finish (l : UnitaryConverseTheorem.Lev n) (z : Fin l.β.r → ℂ) (B : Fin l.β.r → Multiset ℂ) (lam : Multiset ℂ)
    (hc : Multiset.card lam = n) (hcI : ∀ i, Multiset.card (B i) = l.m i) (γ : ℕ → ℂ)
    (hγ : PerelomovPopovGeneratingIdentity γ (lam.map (· + ((n : ℂ) - 1) / 2))) (γb : Fin l.β.r → ℕ → ℂ)
    (hγb : ∀ i, PerelomovPopovGeneratingIdentity (γb i) ((B i).map (· + ((l.m i : ℂ) - 1) / 2)))
    (hp : 1 - X * PowerSeries.mk γ = ∏ i, (1 - X * PowerSeries.mk (fun t => ∑ j ∈ range (t + 1),
      (t.choose j : ℂ) * ((MatrixPowerCommutators.IndicesBeforeBlock l.β.blk i : ℂ) + (z i + halfModulusExponent₃ l i)) ^ (t - j) * γb i j))) :
    (Finset.univ.val.bind fun i => (B i).map (· + z i)) = lam := by
  have hM : PerelomovPopovGeneratingIdentity γ (Finset.univ.val.bind fun i => ((B i).map (· + ((l.m i : ℂ) - 1) / 2)).map
      (· + ((MatrixPowerCommutators.IndicesBeforeBlock l.β.blk i : ℂ) + (z i + halfModulusExponent₃ l i)))) := by
    unfold PerelomovPopovGeneratingIdentity
    rw [multisetProduct_bind, multisetProduct_bind, hp, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => genShift (γb i) _ _ (hγb i)
  have hcard : Multiset.card (lam.map (· + ((n : ℂ) - 1) / 2)) = Multiset.card (Finset.univ.val.bind fun i =>
      ((B i).map (· + ((l.m i : ℂ) - 1) / 2)).map (· + ((MatrixPowerCommutators.IndicesBeforeBlock l.β.blk i : ℂ) + (z i + halfModulusExponent₃ l i)))) := by
    rw [Multiset.card_map, Multiset.card_bind, hc]
    simp only [Function.comp_def, Multiset.card_map, hcI]
    rw [← Finset.sum_eq_multiset_sum]; exact (ProjectionCommutation.sum_m l).symm
  have e := perelomovPopovInjective₂ _ _ γ hcard hγ hM
  have e2 : (Finset.univ.val.bind fun i => ((B i).map (· + ((l.m i : ℂ) - 1) / 2)).map
      (· + ((MatrixPowerCommutators.IndicesBeforeBlock l.β.blk i : ℂ) + (z i + halfModulusExponent₃ l i)))) =
      (Finset.univ.val.bind fun i => (B i).map (· + z i)).map (· + ((n : ℂ) - 1) / 2) := by
    rw [Multiset.map_bind]
    refine Multiset.bind_congr fun i _ => ?_
    simp only [Multiset.map_map]
    refine Multiset.map_congr rfl fun x _ => ?_
    simp only [Function.comp]
    linear_combination shiftEq l z i
  exact (Multiset.map_injective (add_left_injective _) (e.trans e2)).symm
theorem opsInvR {H : Type} [Group H] (β : SymplecticTransfer.Blocks n) (j : GL (Fin n) ℝ →* H) :
    IsGeneralLinearLieAction (eR j) (fun f => SmJ j f ∧ ∀ u ∈ BlockUnipotentMatrices₂ (𝕜 := ℝ) β, ∀ x, f (j u * x) = f x) :=
  ((opsRC n H).1 j).and (fun _ _ _ => rfl)
    (fun f g hf hg u hu x => by simp only [Pi.add_apply, hf u hu x, hg u hu x])
    (fun c f hf u hu x => by simp only [Pi.smul_apply, hf u hu x])
    (fun a b f _ hP u hu x => by simp only [eR, AutomorphicRepresentationsGL.lieDerivativeAlong, mul_assoc, hP u hu])
theorem generating_identity_at_real_place (hI : IsInducedRepresentationElement l z R Φ) (hB : BlockCoefficientsGelfandEigenvalues l R)
    (smR : ∀ (w : AutomorphicRepresentationsGL.RP K) (a : AutomorphicRepresentationsGL.GA K (Fin n)) (ℓ : R.B.E →L[ℂ] ℂ), AutomorphicRepresentationsGL.SmoothG fun g : GL (Fin n) ℝ => ℓ (Φ (a * AutomorphicRepresentationsGL.jR w g)))
    (smC : ∀ (w : AutomorphicRepresentationsGL.CP K) (a : AutomorphicRepresentationsGL.GA K (Fin n)) (ℓ : R.B.E →L[ℂ] ℂ), AutomorphicRepresentationsGL.SmoothG fun g : GL (Fin n) ℂ => ℓ (Φ (a * AutomorphicRepresentationsGL.jC w g)))
    {τ : K →+* ℂ} (h : (NumberField.InfinitePlace.mk τ).IsReal) (lam : Multiset ℂ)
    (hA : ∀ ℓ : R.B.E →L[ℂ] ℂ, HasGelfandEigenvalues (fun a => ℓ (Φ a)) τ lam) (γ : ℕ → ℂ)
    (hγ : PerelomovPopovGeneratingIdentity γ (lam.map (· + ((n : ℂ) - 1) / 2))) (γb : Fin l.β.r → ℕ → ℂ)
    (hγb : ∀ i, PerelomovPopovGeneratingIdentity (γb i) (((ρ i).inf τ).map (· + ((l.m i : ℂ) - 1) / 2))) :
    1 - X * PowerSeries.mk γ = ∏ i, (1 - X * PowerSeries.mk fun t => ∑ j ∈ range (t + 1),
      (t.choose j : ℂ) * ((MatrixPowerCommutators.IndicesBeforeBlock l.β.blk i : ℂ) + (z i + halfModulusExponent₃ l i)) ^ (t - j) * γb i j) := by
  obtain ⟨a, ha⟩ := hI.ne
  obtain ⟨ℓ, hℓ⟩ := dual_ne ha
  set J : GL (Fin n) ℝ →* AutomorphicRepresentationsGL.GA K (Fin n) := AutomorphicRepresentationsGL.jR ⟨_, h⟩ with hJ
  set k : GL (Fin n) ℝ := a.1.1 ⟨_, h⟩ with hk
  set o := a * J k⁻¹ with ho
  have ow : o.1.1 ⟨_, h⟩ = 1 := by
    simp [ho, hJ, AutomorphicRepresentationsGL.jR, hk]
  have oJ : o * J k = a := by rw [ho, mul_assoc, ← map_mul]; simp
  have hoΛ : o ∈ BlockDiagonalCommutingPoints l.β J := ⟨o, 1, fun a b hab => by
    have : a ≠ b := fun e => hab (by rw [e])
    simp [Matrix.one_apply, this], by simp, fun g => mul_realPlaceInclusion_comm ⟨_, h⟩ o ow g⟩
  have hne : ℓ (Φ (o * J k)) ≠ 0 := by rw [oJ]; exact hℓ
  have hS : SmJ J (fun x => ℓ (Φ (x * J k))) := fun b => by
    have := smoothG_mul_left_right (smR ⟨_, h⟩ b ℓ) 1 k
    simpa [hJ, mul_assoc, map_mul] using this
  have hP : ∀ u ∈ BlockUnipotentMatrices₂ (𝕜 := ℝ) l.β, ∀ x, (fun x => ℓ (Φ (x * J k))) (J u * x) = (fun x => ℓ (Φ (x * J k))) x := by
    intro u hu x
    simp only [mul_assoc]
    rw [(indLev _ n l ρ z R Φ hI).1 ⟨_, h⟩ u _ hu]
  obtain ⟨γ', hγ', hm⟩ := hcF (opsInvR l.β J) l.β.blk (BlockDiagonalCommutingPoints l.β J)
    (fun a b hab f _ hz x hx => (raiseVan n l.β _).2.2.1 J f hz a b hab x hx)
    (fun a b hab f hf x hx => (raiseVan n l.β _).1 J f hf.2 a b hab x hx)
    (fun x => ℓ (Φ (x * J k))) ⟨hS, hP⟩
    (fun i t => ∑ j ∈ range (t + 1), (t.choose j : ℂ) * ((MatrixPowerCommutators.IndicesBeforeBlock l.β.blk i : ℂ) + (z i + halfModulusExponent₃ l i)) ^ (t - j) * γb i j)
    (fun i t x hx => blockInvariant_real_eq_sum_choose parabolicEigenvalueBlock_holds blkPw twGtr indSm indLevV hI hB smR smC h k ℓ i (γb i) (hγb i) t x hx)
  have e : γ' = γ := by
    funext m
    have h1 := hm m o hoΛ
    have h2 := congrFun ((gtrRt n _ m fun a => ℓ (Φ a)).1 J k fun b => smR ⟨_, h⟩ b ℓ) o
    have h3 := congrFun (gelfandTrace_of_archEigen_real opsRC (fun a => ℓ (Φ a)) τ lam h (hA ℓ) γ hγ m) (o * J k)
    rw [h2, h3] at h1
    simp only [Pi.smul_apply, smul_eq_mul] at h1
    exact (mul_right_cancel₀ hne h1).symm
  rw [← e]; exact hγ'
end UnipotentInvariantGelfandOperators
end TwistedTraceFormula.S
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace TwistedTraceFormula.S
theorem infCharOfConstantTerm' : InfCharOfConstantTermBlock := by
  intro K _ n l ρ z R Φ τ lam hI hB _ smR smC hA
  obtain ⟨γ, hγ⟩ := exists_generatingIdentity (lam.map (· + ((n : ℂ) - 1) / 2))
  choose γb hγb using fun i => exists_generatingIdentity (((ρ i).inf τ).map (· + ((l.m i : ℂ) - 1) / 2))
  obtain ⟨a, -⟩ := hI.ne
  have hsmA := indSm K n l ρ z R Φ hI smR smC
  refine UnipotentInvariantGelfandOperators.finish l z (fun i => (ρ i).inf τ) lam (card_eq_of_hasGelfandEigenvalues _ τ lam (hA 0))
    (fun i => card_eq_of_hasGelfandEigenvalues _ τ _ (hB i τ (Φ a) (hsmA i a).1 (hsmA i a).2 0)) γ hγ γb hγb ?_
  by_cases h : (NumberField.InfinitePlace.mk τ).IsReal
  · exact UnipotentInvariantGelfandOperators.generating_identity_at_real_place hI hB smR smC h lam hA γ hγ γb hγb
  · exact UnipotentInvariantGelfandOperators.generating_identity_complexPlace hI hB smR smC h lam hA γ hγ γb hγb
end TwistedTraceFormula.S
end
end
section
open scoped InnerProductSpace
noncomputable section
namespace CommutingFamilyApproxEigenvector
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {ι : Type} [Fintype ι]
  (K : ι → W →L[ℂ] W) (𝒞 : Submodule ℂ W)

theorem pres (h1 : ∀ i, ∀ c ∈ 𝒞, K i c ∈ 𝒞) (h2 : ∀ i, ∀ c ∈ 𝒞, star (K i) c ∈ 𝒞) (L : List ι) :
    ∀ c ∈ 𝒞, (L.map K).prod c ∈ 𝒞 ∧ star (L.map K).prod c ∈ 𝒞 := by
  induction L with
  | nil => intro c hc; simpa using hc
  | cons a L ih =>
    intro c hc
    simp only [List.map_cons, List.prod_cons, star_mul, ContinuousLinearMap.mul_apply]
    exact ⟨h1 a _ (ih c hc).1, (ih _ (h2 a c hc)).2⟩

theorem comm (h0 : ∀ i j, ∀ c ∈ 𝒞, K i (K j c) = K j (K i c) ∧ K i (star (K j) c) = star (K j) (K i c))
    (h1 : ∀ i, ∀ c ∈ 𝒞, K i c ∈ 𝒞) (h2 : ∀ i, ∀ c ∈ 𝒞, star (K i) c ∈ 𝒞) (L : List ι) :
    ∀ j, ∀ c ∈ 𝒞, K j ((L.map K).prod c) = (L.map K).prod (K j c) ∧
      K j (star (L.map K).prod c) = star (L.map K).prod (K j c) ∧
      (L.map K).prod (star (K j) c) = star (K j) ((L.map K).prod c) := by
  induction L with
  | nil => intro j c hc; simp
  | cons a L ih =>
    intro j c hc
    have hP := pres K 𝒞 h1 h2 L
    simp only [List.map_cons, List.prod_cons, star_mul, ContinuousLinearMap.mul_apply]
    refine ⟨?_, ?_, ?_⟩
    · rw [(h0 j a _ (hP c hc).1).1, (ih j c hc).1]
    · rw [(ih j _ (h2 a c hc)).2.1, (h0 j a c hc).2]
    · rw [(ih j c hc).2.2, (h0 a j _ (hP c hc).1).2]

theorem normal (h0 : ∀ i j, ∀ c ∈ 𝒞, K i (K j c) = K j (K i c) ∧ K i (star (K j) c) = star (K j) (K i c))
    (h1 : ∀ i, ∀ c ∈ 𝒞, K i c ∈ 𝒞) (h2 : ∀ i, ∀ c ∈ 𝒞, star (K i) c ∈ 𝒞) (L : List ι) :
    ∀ c ∈ 𝒞, (L.map K).prod (star (L.map K).prod c) = star (L.map K).prod ((L.map K).prod c) := by
  induction L with
  | nil => intro c hc; simp
  | cons a L ih =>
    intro c hc
    have hP := pres K 𝒞 h1 h2 L
    have hC := comm K 𝒞 h0 h1 h2 L
    have hs := h2 a c hc
    simp only [List.map_cons, List.prod_cons, star_mul, ContinuousLinearMap.mul_apply]
    rw [← (h0 a a _ (hP c hc).1).2, ← (hC a c hc).2.2, ← (hC a _ (hP _ hs).1).2.1, ih _ hs]

theorem appr (x : ι → ℂ) (L : List ι) : ∃ C : ℝ, 0 ≤ C ∧ ∀ v : W,
    ‖(L.map K).prod v - (L.map x).prod • v‖ ≤ C * ∑ j, ‖K j v - x j • v‖ := by
  induction L with
  | nil => exact ⟨0, le_rfl, fun v => by simp⟩
  | cons a L ih =>
    obtain ⟨C, hC, h⟩ := ih
    refine ⟨‖K a‖ * C + ‖(L.map x).prod‖, by positivity, fun v => ?_⟩
    simp only [List.map_cons, List.prod_cons, ContinuousLinearMap.mul_apply]
    have e : K a ((L.map K).prod v) - (x a * (L.map x).prod) • v =
        K a ((L.map K).prod v - (L.map x).prod • v) + (L.map x).prod • (K a v - x a • v) := by
      simp only [map_sub, map_smul, smul_sub, smul_smul, mul_comm]
      abel
    have hs : ‖K a v - x a • v‖ ≤ ∑ j, ‖K j v - x j • v‖ :=
      Finset.single_le_sum (f := fun j => ‖K j v - x j • v‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ a)
    rw [e]
    calc _ ≤ ‖K a ((L.map K).prod v - (L.map x).prod • v)‖ + ‖(L.map x).prod • (K a v - x a • v)‖ := norm_add_le _ _
      _ ≤ ‖K a‖ * (C * ∑ j, ‖K j v - x j • v‖) + ‖(L.map x).prod‖ * ∑ j, ‖K j v - x j • v‖ := by
        rw [norm_smul]
        exact add_le_add ((K a).le_of_opNorm_le_of_le le_rfl (h v))
          (mul_le_mul_of_nonneg_left hs (norm_nonneg _))
      _ = _ := by ring

theorem main (h0 : ∀ i j, ∀ c ∈ 𝒞, K i (K j c) = K j (K i c) ∧ K i (star (K j) c) = star (K j) (K i c))
    (h1 : ∀ i, ∀ c ∈ 𝒞, K i c ∈ 𝒞) (h2 : ∀ i, ∀ c ∈ 𝒞, star (K i) c ∈ 𝒞) (L : List ι) :
    (∀ c ∈ 𝒞, (L.map K).prod c ∈ 𝒞 ∧ star (L.map K).prod c ∈ 𝒞 ∧
      (L.map K).prod (star (L.map K).prod c) = star (L.map K).prod ((L.map K).prod c)) ∧
    (∀ j, ∀ c ∈ 𝒞, K j ((L.map K).prod c) = (L.map K).prod (K j c) ∧
      K j (star (L.map K).prod c) = star (L.map K).prod (K j c) ∧
      (L.map K).prod (star (K j) c) = star (K j) ((L.map K).prod c)) ∧
    ∀ x : ι → ℂ, (∀ ε > 0, ∃ v ∈ 𝒞, ‖v‖ = 1 ∧ ∑ j, ‖K j v - x j • v‖ < ε) →
      ∀ ε > 0, ∃ v ∈ 𝒞, ‖v‖ = 1 ∧ ∑ j, ‖K j v - x j • v‖ < ε ∧ ‖(L.map K).prod v - (L.map x).prod • v‖ < ε := by
  refine ⟨fun c hc => ⟨(pres K 𝒞 h1 h2 L c hc).1, (pres K 𝒞 h1 h2 L c hc).2, normal K 𝒞 h0 h1 h2 L c hc⟩,
    comm K 𝒞 h0 h1 h2 L, fun x hx ε hε => ?_⟩
  obtain ⟨C, hC, h⟩ := appr K x L
  have hd : 0 < min ε (ε / (C + 1)) := lt_min hε (by positivity)
  obtain ⟨v, hv, h1v, hs⟩ := hx _ hd
  refine ⟨v, hv, h1v, hs.trans_le (min_le_left _ _), (h v).trans_lt ?_⟩
  have h3 : ∑ j, ‖K j v - x j • v‖ < ε / (C + 1) := hs.trans_le (min_le_right _ _)
  have h4 : 0 ≤ ∑ j, ‖K j v - x j • v‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  rw [lt_div_iff₀ (by positivity)] at h3
  nlinarith
theorem transfer {B X A C : Type*} (ap : B → X → X) (st : B → B) (F3 : A → B) (F4 : C → B) (e : A → C)
    (hf : ∀ j, F3 j = F4 (e j)) (P : X → Prop)
    (h3 : ∀ i j, ∀ c, P c → ap (F4 i) (ap (F4 j) c) = ap (F4 j) (ap (F4 i) c) ∧
      ap (F4 i) (ap (st (F4 j)) c) = ap (st (F4 j)) (ap (F4 i) c))
    (h4 : ∀ i, ∀ c, P c → P (ap (F4 i) c)) (h5 : ∀ i, ∀ c, P c → P (ap (st (F4 i)) c)) :
    (∀ i j, ∀ c, P c → ap (F3 i) (ap (F3 j) c) = ap (F3 j) (ap (F3 i) c) ∧
      ap (F3 i) (ap (st (F3 j)) c) = ap (st (F3 j)) (ap (F3 i) c)) ∧
    (∀ i, ∀ c, P c → P (ap (F3 i) c)) ∧ (∀ i, ∀ c, P c → P (ap (st (F3 i)) c)) := by
  simp only [hf]
  exact ⟨fun i j => h3 _ _, fun i => h4 _, fun i => h5 _⟩
end CommutingFamilyApproxEigenvector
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
open UnitaryBaseChange UnitaryTraceFormula
attribute [local instance] complexPlaceLinearOrder
theorem S.prodFam : S.ProdFam := fun _ _ _ _ _ _ K 𝒞 h0 h1 h2 L => CommutingFamilyApproxEigenvector.main K 𝒞 h0 h1 h2 L
theorem S.heckeKernelFamily_eq_resolventHeckeKernelFamily {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} (d : LatticeDatumChoices E n) (l : AlgebraicWeight₂ (A0 E n))
    (J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w)) (V : Finset (Pl E))
    (R Kq : (A0 E n).I → GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i)) →L[ℂ] GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i)))
    (Kz : (A0 E n).I × Bool × Fin (n + 2) →
      GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i)) →L[ℂ] GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i)))
    (j : (V × Fin (n + 1)) ⊕ ((A0 E n).I ⊕ ((A0 E n).I × Bool × Fin (n + 2)))) :
    S.HeckeKernelFamily d l J V Kq Kz j = S.ResolventHeckeKernelFamily d l J V R Kq Kz (Sum.elim (fun p => Sum.inl (Sum.inr p)) Sum.inr j) := by
  rcases j with p | t <;> rfl
set_option maxHeartbeats 2000000 in
theorem S.invSub3_of (hI : S.InvSub2) (hAG : S.ArchGlue) : S.InvSub3 := by
  intro E _ _ n d l μ hμ hU J hJ V hV hVJ Q zQ hQ Kq Kz hK
  have := hμ
  obtain ⟨R, hR, -⟩ := hAG E n d l μ hμ hU J hJ
  obtain ⟨𝒞, h1, h2, h3, h4, h5⟩ := hI E n d l μ hμ hU J hJ V hV hVJ R hR Q zQ hQ Kq Kz hK
  exact ⟨𝒞, h1, h2, CommutingFamilyApproxEigenvector.transfer (fun (Z : GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i)) →L[ℂ] GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i))) c => Z c)
    star (S.HeckeKernelFamily d l J V Kq Kz) (S.ResolventHeckeKernelFamily d l J V R Kq Kz) _ (S.heckeKernelFamily_eq_resolventHeckeKernelFamily d l J V R Kq Kz) (fun c => c ∈ 𝒞) h3 h4 h5⟩
theorem S.invSub3 : S.InvSub3 := S.invSub3_of (S.invSub2 S.heckeN) S.archGlue
end TwistedTraceFormula
end
end
section
open scoped InnerProductSpace NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter LocalHarmonicAnalysis
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
open UnitaryBaseChange UnitaryTraceFormula S
theorem chainKernelPreservesCochains_holds : ChainKernelPreservesCochains := tBch' (fun E _ _ n l B hB x => S.dKg_Bg_eq_zero l B hB x)
theorem c4b : C4b :=
  S.c4b_of trId
    (S.specBd2 S.heckeN S.heckeP
      (specLoc_of S.heckeN (S.invSub2 S.heckeN) (S.eigFn_of (S.eigenCochainExists_of S.invSub3 S.prodFam S.operatorFamilyPointwiseRealisation_holds S.productKernelHilbertSchmidt_holds S.extG (S.genEig_of S.jointFunctionalCalculusExists_holds)) (S.eigenCochainRegularity_of S.regV1 S.regV2 S.regM S.regS S.regD S.regK S.pointwiseHeckeOperatorIdentity_holds S.regG S.regZ S.regP))
        S.infNear
        (S.eigToDat_of'' S.existsNonzeroConstantTermSmooth_holds (S.cuspidalDataOfConstantTerm''_of S.leviCb S.tSpecS S.constantTermEquivariant_holds S.constantTermInheritsProperties_holds S.expZ S.inducedBoundedDegreeVector_holds) S.sphericalOfConstantTerm_holds S.satakeOfConstantTerm_holds S.infCharOfConstantTerm'
          S.levelConstantTermDegree_holds S.twInf S.twSat S.twLvl')))
    (hSconv C.cnt C.truncationInvariantCompactSupport_holds) cuspDec (S.cuspTrW_of (cuspidalTrace_of_homotopicKernelActsAsIdentity opPartB chainKernelPreservesCochains_holds homotopicKernelActsAsIdentity_holds)) SimpleTraceFormula.traceCalculus_holds S.traceClassOfHilbertSchmidt_holds (S.of_heckeConvolutionIdentity S.heckeConvolutionIdentity_holds)
end TwistedTraceFormula
end
end
