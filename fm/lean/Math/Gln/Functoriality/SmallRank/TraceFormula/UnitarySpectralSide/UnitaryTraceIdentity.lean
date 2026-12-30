import Gln.Functoriality.SmallRank.TraceFormula.UnitarySpectralSide.CocompactLattice
import Gln.Functoriality.SmallRank.LieTheory.UnitaryCohomology.HighestWeights
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.KernelConvolution
import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.Differentials
import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.HomotopyToIdentity
import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.LefschetzNumber
import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.LocalCalculus
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryAscent.Statements
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryGeometricSide.TwistedOrbitalIntegrals
open scoped NumberField TensorProduct Matrix Topology Classical ENNReal NNReal Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open SimpleTraceFormula LocalHarmonicAnalysis UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula
open AnisotropicLatticeDatum
theorem gLU : AnisotropicLatticeDatum₂ := fun h0 hC hF E _ _ _ N 𝔅 _ _ _ _ _ A q hN hi l _ _ ι κ δ _ _ _ _ _ _ S w hU hr => by
  have hS := h0.2.2.2.2.1 E 𝔅 N A hN
  obtain ⟨Q, hQ, hc⟩ := hC h0 E N 𝔅 A q hN hi
  obtain ⟨g, hm, hθ, h𝒩, Q', hQ', sQ⟩ := exG hS Q hQ hc
  obtain ⟨-, -, -, -, -, lp, -⟩ := hS
  refine ⟨g, ⟨hm, ⟨fun x => ?_, S.K.one_mem, one_mul 1⟩, hU.K, hU.θ, hU.ell,
    fun i x y => by rw [map_mul, map_mul, Matrix.trace_mul_comm], hU.tr⟩, ConjSelfDualComponents.smt_of_subset_isCompact g S hQ' sQ, h𝒩, hθ,
    fun Zs hZ => ?_, fun M i I h Zs X hZ hX o D hD y hy => LatticeDatumSpectrum.cochain_eq_zero_of_card_ne_degree lp h hZ o D hD y hy⟩
  · have e : S.θ (g.e x).1 = (g.e x).1 := hU.θ _
    rw [hθ x, e]
    simp
  · obtain ⟨X, hX, o⟩ := LatticeDatumSpectrum.comp_ lp hZ
    exact ⟨X, hX, o, compA A X⟩
theorem AnisotropicLatticeDatum.sigU_smul {E : Type} [Field E] [NumberField E] [IsCMField E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
    [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ} (A : Arc (E := E) 𝔅 N) (μ : Measure (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅))
    (χ : Polynomial E → ℂ) (f : FiniteAdelicUnits₃ E 𝔅 → ℂ) (c : ℝ≥0) : UnitaryEllipticSum A ((c : ℝ≥0∞) • μ) χ f = (c : ℂ) * UnitaryEllipticSum A μ χ f := by
  simp only [UnitaryEllipticSum, UnitaryBaseChange.quotientIntegral_smul_measure]
  rw [← UnitaryTraceIdentity.finsum_const_mul_complex]
  congr 1; ext q; split_ifs <;> ring
theorem gP : AnisotropicExpansionOfInputs := fun h0 hG hC b hb => by
  obtain ⟨k1, h1⟩ := UnitaryFactorCohomology.V1_of UnitaryBaseChange.stV (b + 1)
  refine ⟨k1 + 1, by omega, fun E _ _ N 𝔅 _ _ _ _ _ A q hN hNb hE ⟨i₀, hp, ⟨i1, hi1⟩, hall⟩ l hW => ?_⟩
  subst hNb
  have hSo := h0.2.2.2.2.1
  have hS := hSo E 𝔅 (b + 1) A hN
  obtain ⟨-, -, lgH, lgF, -, lpF, -⟩ := hS
  haveI := ConjSelfDualComponents.locallyCompactGroup_archUnitary A
  haveI := ConjSelfDualComponents.locallyCompactGroup_archLinear A
  have hAP : ∀ j : A.I, ∃ k, k1 ≤ k ∧ IsArithmeticProgressionArrangement k fun t => -((l.a (A.φ j) t : ℂ) + AutomorphicRepresentationsGL.rhoB (b + 1) t) := fun j => by
    obtain ⟨c, k, hk, e⟩ := hW (UnitaryCoefficientWeight.pl (A.φ j))
    have ea : AutomorphicRepresentationsGL.coE (UnitaryCoefficientWeight.pl (A.φ j)) = A.φ j := (hE j).symm
    refine ⟨k, by omega, -(c : ℝ) - (b : ℝ) / 2, finCongr (Fintype.card_fin _).symm, fun t => ?_⟩
    have e' : l.a (A.φ j) t = c - ((k : ℤ) - 1) * t := by rw [← ea]; exact e t
    simp only [e', AutomorphicRepresentationsGL.rhoB, finCongr_apply_coe]
    push_cast
    ring
  choose k hk hap using hAP
  obtain ⟨ι, κ, δ, _, _, _, _, _, _, S, w, D, hU, hr, hDe, hX⟩ := prodD kuga_inequality isotypic_casimir_eigenvalue UnitaryFactorCohomology.casimirScalarOnIrreducible_holds (unitarySymmetricSpace_one_factor _) k
    (fun i => UnitaryFactorCohomology.V2_of (h1 _ (hk i))) A.sg l.ξ (fun i => l.a (A.φ i)) l.hw hap
  obtain ⟨g, hset, hsmt, h𝒩, hθ, hcomp, hdg⟩ := hG h0 hC fla E (b + 1) 𝔅 A q hN ⟨i1, hall i1 hi1⟩ l ι κ δ S w hU hr
  have II : w.I * w.I = 1 := by rw [hU.I1, one_mul]
  obtain ⟨M, i, I, H, -, -, htr⟩ := aut eulerPoincareExists_holds eulerPoincare_casimir_eigenvalue eulerPoincare_homotopic_id eulerPoincare_decomposition A.ArchimedeanUnitaryProduct _ ι κ (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅) δ g S w lpF hsmt II 1 id hset.th
  have hdeg : ∀ y p, p.1.card ≠ D → i y p = 0 := fun y p hp => HarmonicCochainDegreeSign.of_span H p (fun Zs hZ y hy => by
    obtain ⟨X, hXi, hO, hYs⟩ := hcomp Zs hZ
    choose Y hYi hYo using hYs
    exact hdg M i I H Zs X hZ hXi hO D (hX X Y hYo) y hy p hp) y
  have hDb : D = b := by
    rw [hDe, Finset.sum_eq_single i₀ (fun i _ h => ?_) (fun h => (h (Finset.mem_univ _)).elim),
      card_sign_ne_pairs_eq_two_mul (A.sg i₀) (by simp) hp]
    · omega
    · have : IsEmpty {p : Fin (b + 1) × Fin (b + 1) // A.sg i p.1 ≠ A.sg i p.2} :=
        ⟨fun p => p.2 (by rw [hall i h, hall i h])⟩
      simp
  have hI : I = 1 := by
    have := HarmonicCochainDegreeSign.I_eq g w hθ hU.s hU.I1 H D hdeg
    rwa [hDb, hb.neg_one_pow, one_smul] at this
  have := g.hf
  refine ⟨M, H.hm, fun μ hμ => ?_⟩
  obtain ⟨r, hr0, rfl⟩ := UnitaryTraceIdentity.haar_eq g.μf μ
  refine ⟨inferInstance, fun f hlcc reg => ?_⟩
  obtain ⟨prp, fin⟩ := h0.2.2.2.2.2 h0.2.2.2.1 hSo E (b + 1) 𝔅 A q hN
  obtain ⟨V, hV, hKV, hgeo⟩ := (UnitaryTraceFormula.geo eulerPoincare_lefschetz_one hSo E 𝔅 (b + 1) A hN prp fin _ ι κ δ).2 g S w _ hset f hlcc reg
  obtain ⟨Φ, hΦ, hsupp, hid⟩ := htr V hV hKV
  have key := (hid _ hlcc (by rw [h𝒩]; intro U hU; exact hU.elim)).symm.trans (hgeo Φ hΦ hsupp)
  rw [hI, one_mul] at key
  unfold trR
  rw [HaarMeasureScaling.convolutionOperator_smul_measure g.μf lpF M H.hm.1 _ hlcc r hr0, UnitaryTraceIdentity.finiteTrace_smul _ _ (by exact_mod_cast hr0), sigU_smul, AlgebraicWeight₂.χ, ← key]
end UnitaryTraceFormula
