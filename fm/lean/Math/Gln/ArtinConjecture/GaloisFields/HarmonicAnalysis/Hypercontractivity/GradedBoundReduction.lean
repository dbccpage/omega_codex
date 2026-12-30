import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.ClassFunctions.Restriction
import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.ClassFunctions.ConjugationAverage
import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.ClassFunctionDegree.CompactnessAndTorus
import Gln.ArtinConjecture.GaloisFields.LFunctions.ExponentialSeries.Monomials
import Gln.ArtinConjecture.GaloisFields.Analysis.GaussianMoments.Statement
import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.Hypercontractivity.LpBoundOfL4Bound
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.BalanceStatements
noncomputable section
namespace ArtinGaloisProofs.FourthMomentBound

def GradedL2L4Bound : Prop := ∀ (M : ℕ) (nq : ℕ → ℕ) (ε : ℝ), 0 < ε → ∃ C : ℝ, ∀ (V : Type) [Fintype V] (G : V → Type)
  [∀ v, Group (G v)] [∀ v, TopologicalSpace (G v)] [∀ v, IsTopologicalGroup (G v)] [∀ v, CompactSpace (G v)]
  [∀ v, T2Space (G v)] [∀ v, SecondCountableTopology (G v)] [∀ v, MeasurableSpace (G v)] [∀ v, BorelSpace (G v)]
  (μ : ∀ v, Measure (G v)) [∀ v, IsProbabilityMeasure (μ v)] [∀ v, (μ v).IsMulLeftInvariant]
  (q : V → ℕ) (E : ∀ v, ℕ → Submodule ℂ (G v → ℂ)), Graded q E M nq → ∀ l : ℝ, 1 ≤ l → ∀ F ∈ BoundedLengthSpan q E l,
    ∫ x, ‖F x‖ ^ 4 ∂(Measure.pi μ) ≤ C * l ^ ε * (∫ x, ‖F x‖ ^ 2 ∂(Measure.pi μ)) ^ 2

theorem fourthMomentBound_of_core (hcore : GradedL2L4Bound) : ArtinGalois.PW.FirstCompactGroupLemmaClause := by
  intro hPl k k' L K _ _ _ _ hS T c
  refine ⟨0, ?_⟩
  intro Tw n gc D _ _ _
  intro W p hp ε hε
  by_cases hall : ∀ v, ∃ μ : Measure (grp W.n ((ArtinGalois.PW.base T).split v)),
      IsProbabilityMeasure μ ∧ μ.IsMulLeftInvariant
  · have hμv : ∀ v, W.hμ v = (hall v).choose := fun v => dif_pos (hall v)
    have hprob : ∀ v, IsProbabilityMeasure (W.hμ v) := fun v => by rw [hμv]; exact (hall v).choose_spec.1
    have hinv : ∀ v, (W.hμ v).IsMulLeftInvariant := fun v => by rw [hμv]; exact (hall v).choose_spec.2
    have hB : (ArtinGalois.PW.base T).toPlaces.HasBoundedNormMultiplicity := hPl k
    have hq : ∀ v, 2 ≤ (ArtinGalois.PW.base T).q v := hB.1
    have hP : IsProbabilityMeasure W.μK := by
      haveI := hprob
      exact (inferInstance : IsProbabilityMeasure (Measure.infinitePi W.hμ))
    refine lp_bound_of_l2_l4_bound W hB hP ?_ p hp ε hε
    intro ε₁ hε₁
    have hfin : ∀ Y : ℝ, {v | ((ArtinGalois.PW.base T).q v : ℝ) ≤ Y}.Finite := fun Y =>
      (((ArtinGalois.MeanValueTheory.mono_holds (ArtinGalois.PW.base T).toPlaces hB).2.1 Y).1.image pl).subset fun v hv =>
        ⟨⟨(v, false, 1), fun h => absurd h (by simp)⟩, by
          show (((ArtinGalois.PW.base T).q v ^ 1 : ℕ) : ℝ) ≤ Y
          rw [pow_one]; exact hv, rfl⟩
    let nq : ℕ → ℕ := fun x => {v | ((ArtinGalois.PW.base T).q v : ℝ) ≤ x}.ncard
    obtain ⟨C, hC⟩ := hcore (Fintype.card (ArtinGaloisProofs.ClassFunctionL1Bound.Var W.n)) nq (4 * ε₁) (by positivity)
    refine ⟨max C 1 ^ (1 / 4 : ℝ), fun i l hl f hf => ?_⟩
    let Vs : Finset (ArtinGalois.PW.base T).V := ((hfin l).subset
      (fun v (h : v ∉ W.S ∧ ((ArtinGalois.PW.base T).q v : ℝ) ≤ l) => h.2)).toFinset
    have hmem : ∀ v, v ∈ Vs ↔ (v ∉ W.S ∧ ((ArtinGalois.PW.base T).q v : ℝ) ≤ l) := fun v => Set.Finite.mem_toFinset _
    have hG : Graded (ArtinGaloisProofs.ClassFunctionL1Bound.qV Vs) (ArtinGaloisProofs.ClassFunctionL1Bound.LocalDegreeFiltration W Vs) (Fintype.card (ArtinGaloisProofs.ClassFunctionL1Bound.Var W.n)) nq := by
      refine ArtinGaloisProofs.ClassFunctionL1Bound.deg_graded (ArtinGaloisProofs.ClassFunctionL1Bound.qV Vs) (fun v : Vs => (ArtinGalois.PW.base T).split v.1) W.n nq
        (fun v => hq v.1) fun x => ?_
      show _ ≤ {v | ((ArtinGalois.PW.base T).q v : ℝ) ≤ x}.ncard
      rw [Set.ncard_eq_toFinset_card _ (hfin x), ← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
      refine Finset.card_le_card fun v hv => ?_
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hv
      simpa [ArtinGaloisProofs.ClassFunctionL1Bound.qV] using (Finset.mem_filter.1 hu).2
    obtain ⟨F, hF, -, rfl⟩ := ArtinGaloisProofs.ClassFunctionL1Bound.toG W hG hq i (fun v hv hl' => (hmem v).2 ⟨hv, hl'⟩) hf
    haveI : ∀ v : Vs, CompactSpace (grp W.n ((ArtinGalois.PW.base T).split v.1)) := fun v => ArtinGaloisProofs.A6Grp.cpt _ _
    haveI : ∀ v : Vs, IsProbabilityMeasure (W.hμ v.1) := fun v => hprob v.1
    haveI : ∀ v : Vs, (W.hμ v.1).IsMulLeftInvariant := fun v => hinv v.1
    have hcont := ArtinGaloisProofs.ClassFunctionL1Bound.continuous_of_mem_localLengthSpace hG hF
    have h := hC Vs (fun v => grp W.n ((ArtinGalois.PW.base T).split v.1)) (fun v => W.hμ v.1)
      (ArtinGaloisProofs.ClassFunctionL1Bound.qV Vs) (ArtinGaloisProofs.ClassFunctionL1Bound.LocalDegreeFiltration W Vs) hG l hl F hF
    have e4 : W.integralLpNorm 4 (fun g => F (ArtinGaloisProofs.ClassFunctionL1Bound.restrictToPlaces W Vs g)) =
        (∫ x, ‖F x‖ ^ 4 ∂(Measure.pi fun v : Vs => W.hμ v.1)) ^ (1 / (4 : ℝ)) := by
      unfold TowerWithFamilies.integralLpNorm
      have : ∀ x : ArtinGaloisProofs.ClassFunctionL1Bound.LocalGroupProduct W Vs, ‖F x‖ ^ (4 : ℝ) = ‖F x‖ ^ (4 : ℕ) := fun x => by
        rw [← Real.rpow_natCast]; norm_num
      simp only [this]
      rw [ArtinGaloisProofs.ClassFunctionL1Bound.integral_comp_restrict_eq_integral_pi W hprob Vs (F := fun x => ‖F x‖ ^ 4) (by fun_prop)]
    have e2 : W.integralLpNorm 2 (fun g => F (ArtinGaloisProofs.ClassFunctionL1Bound.restrictToPlaces W Vs g)) =
        (∫ x, ‖F x‖ ^ 2 ∂(Measure.pi fun v : Vs => W.hμ v.1)) ^ (1 / (2 : ℝ)) := by
      unfold TowerWithFamilies.integralLpNorm
      have : ∀ x : ArtinGaloisProofs.ClassFunctionL1Bound.LocalGroupProduct W Vs, ‖F x‖ ^ (2 : ℝ) = ‖F x‖ ^ (2 : ℕ) := fun x => by
        rw [← Real.rpow_natCast]; norm_num
      simp only [this]
      rw [ArtinGaloisProofs.ClassFunctionL1Bound.integral_comp_restrict_eq_integral_pi W hprob Vs (F := fun x => ‖F x‖ ^ 2) (by fun_prop)]
    rw [e4, e2]
    set I4 := ∫ x, ‖F x‖ ^ 4 ∂(Measure.pi fun v : Vs => W.hμ v.1)
    set I2 := ∫ x, ‖F x‖ ^ 2 ∂(Measure.pi fun v : Vs => W.hμ v.1)
    have hI4 : 0 ≤ I4 := integral_nonneg fun x => by positivity
    have hI2 : 0 ≤ I2 := integral_nonneg fun x => by positivity
    have hl0 : 0 ≤ l := by linarith
    have hL : 0 ≤ l ^ (4 * ε₁) := Real.rpow_nonneg hl0 _
    have hC1 : 0 ≤ max C 1 := le_trans zero_le_one (le_max_right _ _)
    have h' : I4 ≤ max C 1 * l ^ (4 * ε₁) * I2 ^ 2 :=
      h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hL) (sq_nonneg _))
    calc I4 ^ (1 / (4 : ℝ)) ≤ (max C 1 * l ^ (4 * ε₁) * I2 ^ 2) ^ (1 / (4 : ℝ)) :=
          Real.rpow_le_rpow hI4 h' (by norm_num)
      _ = max C 1 ^ (1 / 4 : ℝ) * l ^ ε₁ * I2 ^ (1 / (2 : ℝ)) := by
          rw [Real.mul_rpow (mul_nonneg hC1 hL) (sq_nonneg _), Real.mul_rpow hC1 hL,
            ← Real.rpow_mul hl0, ← Real.rpow_natCast, ← Real.rpow_mul hI2]
          have e1 : 4 * ε₁ * (1 / (4 : ℝ)) = ε₁ := by ring
          have e2 : ((2 : ℕ) : ℝ) * (1 / (4 : ℝ)) = 1 / 2 := by norm_num
          rw [e1, e2]
  · push_neg at hall
    obtain ⟨v₀, hv₀⟩ := hall
    have h0 : W.hμ v₀ = 0 := dif_neg (by
      rintro ⟨μ, h1, h2⟩
      exact hv₀ μ h1 h2)
    have hnp : ¬ ∀ v, IsProbabilityMeasure (W.hμ v) := fun h => by
      have := (h v₀).measure_univ
      rw [h0] at this
      simp at this
    have hK0 : W.μK = 0 := by
      unfold TowerWithFamilies.μK Measure.infinitePi
      exact dif_neg hnp
    refine ⟨0, fun i l _ f _ => ?_⟩
    have hz : ∀ r : ℝ, 1 ≤ r → W.integralLpNorm r f = 0 := fun r hr => by
      unfold TowerWithFamilies.integralLpNorm
      rw [hK0, integral_zero_measure]
      exact Real.zero_rpow (by positivity)
    rw [hz p hp, hz 1 le_rfl]; simp
end ArtinGaloisProofs.FourthMomentBound
