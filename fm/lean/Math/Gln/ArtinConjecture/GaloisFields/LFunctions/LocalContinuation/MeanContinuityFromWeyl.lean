import Gln.ArtinConjecture.GaloisFields.Statements.LocalMeans.EvaluationContinuity
import Gln.ArtinConjecture.GaloisFields.TraceFormula.LocalMeans.DatumInBall
import Gln.ArtinConjecture.GaloisFields.NumberFields.Places.NormCount
import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.CompactGroupPolynomials.HaarProbability
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
open NumberField MeasureTheory Complex Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.EigenvalueContinuity
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs
open ArtinGalois.AutomorphicHeckeAnalysis.L6 ArtinGalois.AutomorphicHeckeAnalysis.Lc ArtinGalois.AutomorphicHeckeAnalysis.Lf ArtinGaloisProofs.FinitePlacesProduct ArtinGaloisProofs.LocalTraceVariables ArtinGaloisProofs.a12_l7n_norm7
open scoped ComplexConjugate

theorem localHaar_isProbability_and_isMulLeftInvariant {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
    {hS : Setting k k' L K} (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants)
    (v : (places k).V) : IsProbabilityMeasure ((W0 T Tw n gc).hμ v) ∧ ((W0 T Tw n gc).hμ v).IsMulLeftInvariant := by
  have hx := ArtinGaloisProofs.CompactGroupHaarGrading.haar_exists n ((places k).split v)
  show IsProbabilityMeasure (if h : ∃ μ : Measure (grp n ((places k).split v)),
      IsProbabilityMeasure μ ∧ μ.IsMulLeftInvariant then h.choose else 0) ∧
    (if h : ∃ μ : Measure (grp n ((places k).split v)),
      IsProbabilityMeasure μ ∧ μ.IsMulLeftInvariant then h.choose else 0).IsMulLeftInvariant
  rw [dif_pos hx]
  exact hx.choose_spec

theorem ev_of (hPC : ArtinGalois.AutomorphicHeckeAnalysis.Lf.LocalMeanWithTestPolynomial) (hSU : ArtinGalois.BaseChangeLemmaOfInputs.WeylSU) (hSp : ArtinGalois.BaseChangeLemmaOfInputs.WeylIntegrationSymplectic) (hB : SatakeBoundAndDual) :
    ArtinGalois.AutomorphicHeckeAnalysis.L10.ForLargeStandardSystems fun k _ _ k' L K _ _ hS T gc g R n O κ Tw S M r =>
      ArtinGalois.AutomorphicHeckeAnalysis.StripContinuationRootBounds.EvContB T gc g R n O κ Tw S M r := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.L10.ForLargeStandardSystems ArtinGalois.AsaiFamilyMasses.ForallTwistData
  intro k _ _ k' L K _ _ hS T gc hk g R
  have hAx := ArtinGalois.PW.placeNormCount_holds k
  have hq : ∀ v, 2 ≤ (base T).q v := fun v => hAx.1 v
  obtain ⟨n3, hPC'⟩ := hPC hSU hSp R
  have hstar := (hB k k' L K hS T gc hk).2
  have hroots := local_data_as_roots hB ArtinGalois.PW.placeNormCount_holds k k' L K hS T gc hk
  refine ⟨max n3 1, fun n hn O => ⟨0, fun M0 hM0 => ⟨0,
    fun κ hκ Tw hTw S M hSX hM hM' r hr => ?_⟩⟩⟩
  have hn3 : n3 ≤ n := le_trans (le_max_left _ _) hn
  have hn6 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hprob : ∀ v, IsProbabilityMeasure ((W0 T Tw n gc).hμ v) := fun v => (localHaar_isProbability_and_isMulLeftInvariant T Tw n gc v).1
  have hinv : ∀ v, ((W0 T Tw n gc).hμ v).IsMulLeftInvariant := fun v => (localHaar_isProbability_and_isMulLeftInvariant T Tw n gc v).2
  have hr' := Finset.mem_Icc.mp hr
  obtain ⟨O3, K3, hloc⟩ := hPC' n hn3
  have hloc' : ∀ (sp : Prop) (μ' : Measure (grp (W0 T Tw n gc).n sp)), IsProbabilityMeasure μ' → μ'.IsMulLeftInvariant →
      ∀ ζ : Circle, ∃ (φ : ℕ → grp (W0 T Tw n gc).n sp → ℂ) (dg : ℕ → ℕ),
        (∀ j, Continuous (φ j)) ∧ (∀ j, ∃ C : ℝ, ∀ g, ‖φ j g‖ ≤ C) ∧
        (∀ j k, ∫ g, φ j g * conj (φ k g) ∂μ' = if j = k then 1 else 0) ∧
        (∀ e, {j | dg j ≤ e}.Finite) ∧
        (∀ e, ∀ h ∈ LocPoly (W0 T Tw n gc).n sp (ζ : ℂ) e, ∀ j, e < dg j → ∫ g, h g * φ j g ∂μ' = 0) ∧
        ∀ q : ℕ, 2 ≤ q → ∀ (m m' : ℕ) (A : Fin m → PlaceSide sp → Multiset ℂ) (B : Fin m' → PlaceSide sp → Multiset ℂ),
        (∀ s, ∑ a, (A a s).card ≤ R) → (∀ s, ∑ j, (B j s).card ≤ 2 * R) →
        (∀ a s, ∀ α ∈ A a s, ‖α‖ ≤ (q : ℝ) ^ (-th R)) → (∀ j s, ∀ β ∈ B j s, ‖β‖ ≤ (q : ℝ) ^ (-th (2 * R))) →
        ∃ c : ℕ → (Fin m → ℂ) × (Fin m' → ℂ) → ℂ, (∀ j, DifferentiableOn ℂ (c j) (Uset (th R) m m')) ∧
          (∀ z, Reg (th R) 0 z → ∀ e, ∀ h ∈ LocPoly (W0 T Tw n gc).n sp (ζ : ℂ) e,
            ∫ g, h g * LocalFactorOnLocalGroup (W0 T Tw n gc).n sp (ζ : ℂ) (PLc q A B z) g ∂μ' = ∑' j, c j z * ∫ g, h g * φ j g ∂μ') ∧
          True := by
    intro sp μ' h1 h2 ζ
    obtain ⟨φ, dg, a1, a2, a3, a4, a5, a6⟩ := hloc sp μ' h1 h2 ζ
    exact ⟨φ, dg, a1, a2, a3, a4, a5, fun q hq' m m' A B cA cB hA hB' => by
      obtain ⟨cc, d1, d2, -⟩ := a6 q hq' m m' A B cA cB hA hB'
      exact ⟨cc, d1, d2, trivial⟩⟩
  dsimp only [ArtinGalois.AutomorphicHeckeAnalysis.StripContinuationRootBounds.EvContB]
  intro i μ hμ f hmono hone hpure v c t
  have hth := th_pos R
  have hsumπ : ∑ a, (base T).rank (c.2.1 a) ≤ R := by rw [c.2.2]; exact hr'.2
  have hrankπ : ∀ a, (base T).rank (c.2.1 a) ≤ R := fun a =>
    le_trans (Finset.single_le_sum (f := fun a => (base T).rank (c.2.1 a)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ a)) hsumπ
  have erk : ∀ a, (base T).rank ((base T).star (c.2.1 a)) = (base T).rank (c.2.1 a) := fun a => (hstar (c.2.1 a)).2.1
  have hrankρ : ∀ a, (base T).rank ((base T).star (c.2.1 a)) ≤ R := fun a => by rw [erk a]; exact hrankπ a
  have hsumρ : ∑ a, (base T).rank ((base T).star (c.2.1 a)) ≤ 2 * R := by
    simp_rw [erk]; omega
  by_cases hvS : v ∈ (W0 T Tw n gc).S
  · have h1 : ∀ (u : ℂ) (x : (W0 T Tw n gc).K),
        ArtinGalois.AutomorphicHeckeAnalysis.L6.LocalExponentialFactor₂ (W0 T Tw n gc) i v (ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue.DualShiftDifference (W0 T Tw n gc) c.2.1 t u) x = 1 := fun u x =>
      localFactor_eq_one (W0 T Tw n gc) i v _ (fun p hp => dz_eq_zero_of_mem_S (W0 T Tw n gc) c.2.1 _ v hvS _ p hp) x
    refine ⟨fun _ => ∫ x, f v (x v) ∂(W0 T Tw n gc).μK, differentiableOn_const _, fun u hu => ?_⟩
    simp only [h1, mul_one]
  · obtain ⟨C, hC⟩ := fact_local (W0 T Tw n gc) hn6 i μ f hmono hone v
    choose rA hA1 hA2 hA3r using fun a => hroots R (c.2.1 a) (hrankπ a) v
    choose rB hB1 hB2 hB3 using fun j => hroots (2 * R) ((base T).star (c.2.1 j)) (le_trans (hrankρ j) (by omega)) v
    have cA : ∀ s, ∑ a, (rA a s).card ≤ R := fun s => le_trans (Finset.sum_le_sum fun a _ => hA1 a s) hsumπ
    have cB : ∀ s, ∑ j, (rB j s).card ≤ 2 * R := fun s => le_trans (Finset.sum_le_sum fun j _ => hB1 j s) hsumρ
    have hfv : f v = C • localMonomial (W0 T Tw n gc).n ((base T).split v) ((W0 T Tw n gc).ζ i v) (nuOf (B := base T) v μ) := by
      funext y; rw [hC y]; rfl
    obtain ⟨F, hF, hFeq⟩ := loc_cont (W0 T Tw n gc) R hq hprob hinv hloc' i v hvS c.2.1
      (fun a => (base T).star (c.2.1 a)) rA rB cA cB
      hA2 hB2 (fun a s k => hA3r a (mkP v s k) rfl) (fun j s k => hB3 j (mkP v s k) rfl) (f v)
      (localWeightedDegree (nuOf (B := base T) v μ)) (by rw [hfv]; exact Submodule.smul_mem _ C (lmono_mem _ _ _ _))
      (by rw [hfv]; exact (lmono_cont _ _ _ _).const_smul C)
    refine ⟨fun u => F (shiftedAntidiagonalLine t u), ?_, fun u hu => ?_⟩
    · refine hF.comp (differentiable_shiftedAntidiagonalLine t).differentiableOn fun u hu => exists_reg_shiftedAntidiagonalLine hth t u ?_
      have hu' : -th R / 8 < u.re := hu
      linarith
    · exact hFeq (shiftedAntidiagonalLine t u) (reg_zero_shiftedAntidiagonalLine t u hu)
end ArtinGaloisProofs.EigenvalueContinuity
