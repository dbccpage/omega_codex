import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SmallOperators.CountabilityStatements
import Gln.Functoriality.SmallRank.Assembly.SimpleTraceFormula.BaseChangeIdentity
import Gln.Functoriality.SmallRank.Analysis.IntegralTransforms.GammaVerticalStrips
import Gln.Functoriality.SmallRank.RepresentationTheory.WeylIntegration.Alternants
import Gln.Functoriality.SmallRank.Assembly.CuspForms.Main

set_option autoImplicit false
open NumberField MeasureTheory Filter Topology
open scoped InnerProductSpace
noncomputable section
namespace ArtinGaloisProofs.sm2_count
open SimpleTraceFormula AutomorphicRepresentationsGL

theorem orth_countable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [SecondCountableTopology E]
    {ι : Type} (Z : ι → Submodule ℂ E) (ne : ∀ i, Z i ≠ ⊥) (o : ∀ i j, i ≠ j → Z i ⟂ Z j) : Countable ι := by
  have h : ∀ i, ∃ x ∈ Z i, ‖x‖ = 1 := fun i => by
    obtain ⟨x, hx, x0⟩ := (Submodule.ne_bot_iff _).1 (ne i)
    exact ⟨((‖x‖ : ℂ)⁻¹) • x, (Z i).smul_mem _ hx, norm_smul_inv_norm x0⟩
  choose x hx x1 using h
  have far : ∀ i j, i ≠ j → 1 < dist (x i) (x j) := fun i j hij => by
    have e : ⟪x i, x j⟫_ℂ = 0 := (Submodule.isOrtho_iff_inner_eq.1 (o i j hij)) _ (hx i) _ (hx j)
    have s := norm_sub_sq (𝕜 := ℂ) (x i) (x j)
    rw [e, x1, x1, ← dist_eq_norm] at s
    simp at s
    nlinarith [dist_nonneg (x := x i) (y := x j)]
  refine Pairwise.countable_of_isOpen_disjoint (s := fun i => Metric.ball (x i) (1 / 2)) (fun i j hij => ?_)
    (fun i => Metric.isOpen_ball) fun i => ⟨x i, Metric.mem_ball_self (by norm_num)⟩
  exact Metric.ball_disjoint_ball (by linarith [far i j hij])

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in
theorem countable_triv (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 0 < n) {c : ℝ} (hc : 0 < c) :
    Countable {π : Cusp K (Fin n) // Triv c π} := by
  have sf := SimpleTraceFormula.soft K n
  have := sf.lgA
  have : Countable (Gam K n c) := sf.cnt _
  obtain ⟨μ, uμ⟩ : ∃ μ : Measure (GA K (Fin n)), SimpleTraceFormula.IsTwoSidedHaarMeasure μ := ⟨Measure.haar, sf.uhA _ inferInstance⟩
  obtain ⟨D, hD⟩ := (sf.fd hn c hc μ inferInstance).1
  have : IsFiniteMeasure (μ.restrict D) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (sf.fd hn c hc μ inferInstance).2 D hD⟩
  obtain ⟨-, -, ir, inj, -, orth, -⟩ := SimpleTraceFormula.cuspidalModelComparison_holds K n c μ D hD hn hc
  have hs : SecondCountableTopology (LC (AdelicUnipotentRadicals K n) hD).E := by
    show SecondCountableTopology (EisensteinContinuation.N.HS (LocalHarmonicAnalysis.cuspidalL2Space_closed_invariant (𝒩 := AdelicUnipotentRadicals K n) hD))
    unfold EisensteinContinuation.N.HS
    have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by simp⟩
    have b0 : BorelSpace (GA K (Fin n)) := sf.lgA.toBorelSpace
    have c0 : SecondCountableTopology (GA K (Fin n)) := sf.lgA.toSecondCountableTopology
    have s0 : MeasurableSpace.CountablyGenerated (GA K (Fin n)) := BorelSpace.countablyGenerated
    have s1 : IsSeparable (μ.restrict D) := inferInstance
    have s2 : SecondCountableTopology (Lp ℂ 2 (μ.restrict D)) := inferInstance
    exact TopologicalSpace.Subtype.secondCountableTopology _
  refine orth_countable (E := (LC (AdelicUnipotentRadicals K n) hD).E) (fun π => LocalHarmonicAnalysis.fwd (LocalHarmonicAnalysis.cuspidalL2Space_closed_invariant hD) π.1.1)
    (fun π => ((ir _).2 ⟨π.1, π.2, rfl⟩).2.1) fun π π' h => ?_
  exact orth _ _ ((ir _).2 ⟨π.1, π.2, rfl⟩) ((ir _).2 ⟨π'.1, π'.2, rfl⟩) fun e => h (Subtype.ext (inj _ _ π.2 π'.2 e))

theorem unitary_of (K : Type) [Field K] [NumberField K] (n : ℕ) {c : ℝ} (hc : 0 < c)
    {π : Cusp K (Fin n)} (h : Triv c π) : π.Unitary := by
  obtain ⟨s, hs, e⟩ := h
  refine ⟨s, ?_, hs⟩
  have := congrArg (fun z : ℂ => ‖z‖) e
  simp [Complex.norm_exp, hc.ne'] at this
  exact this

end ArtinGaloisProofs.sm2_count
