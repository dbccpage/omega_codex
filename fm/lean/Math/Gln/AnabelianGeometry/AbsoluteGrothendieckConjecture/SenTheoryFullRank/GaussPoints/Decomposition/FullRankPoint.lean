import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.GaussPoints.Decomposition.GroupRingComponents
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.BaseChange.PolynomialApproximation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.BaseChange.FromGenerators
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.BaseChange.Trace
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.DensityReduction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.KummerTheory.VariablesFromLinearForms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.TraceDecomposition.Embeddings.TraceReduction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.MainTheorems.Invariance

namespace AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.A

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift
  AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory MvPowerSeries Filter

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

def fullRankClosedField (S : W4Base p Cp G) : Subfield Cp :=
  (Subfield.closure ((closedGaussVariableField S : Set Cp) ∪ Set.range fun j : Fin S.d => S.ta j.succ)).topologicalClosure

theorem fullRankClosedField_closed (S : W4Base p Cp G) : IsClosed (fullRankClosedField S : Set Cp) :=
  Subfield.isClosed_topologicalClosure _

theorem C1_le_E (S : W4Base p Cp G) : closedGaussVariableField S ≤ fullRankClosedField S := fun _ hx =>
  Subfield.le_topologicalClosure _ (Subfield.subset_closure (Or.inl hx))

theorem C_le_fullRankClosedField (S : W4Base p Cp G) : S.C ≤ fullRankClosedField S :=
  (C_le_C1 S).trans (C1_le_E S)

theorem ta_mem_fullRankClosedField (S : W4Base p Cp G) (j : Fin (S.d + 1)) : S.ta j ∈ fullRankClosedField S := by
  refine Fin.cases ?_ (fun i => ?_) j
  · rw [S.auxiliary_zero_case]; exact one_mem _
  · exact Subfield.le_topologicalClosure _ (Subfield.subset_closure (Or.inr ⟨i, rfl⟩))

theorem fullRankClosedField_le_F' (S : W4Base p Cp G) : fullRankClosedField S ≤ S.F' := by
  refine Subfield.topologicalClosure_minimal _ ?_ S.F'_closed
  refine Subfield.closure_le.2 ?_
  rintro x (hx | ⟨i, rfl⟩)
  · exact ((closedGaussVariableField_le_E S).trans (closedBaseFunctionField_le_F' S)) hx
  · exact S.H'_le_F' (S.pointCoordMem _)

theorem E0_le_E (S : W4Base p Cp G) : closedBaseFunctionField S ≤ fullRankClosedField S := by
  refine Subfield.topologicalClosure_minimal _ ?_ (fullRankClosedField_closed S)
  refine Subfield.closure_le.2 ?_
  rintro x (hx | ⟨i, rfl⟩)
  · exact C_le_fullRankClosedField S hx
  · refine Fin.addCases (fun j => ?_) (fun l => ?_) i
    · refine Subfield.closure_le.2 ?_ (S.y_z j)
      rintro z (hz | ⟨k, rfl⟩)
      · exact C_le_fullRankClosedField S (S.K'_le_C hz)
      · exact ta_mem_fullRankClosedField S k
    · exact C1_le_E S (Subfield.le_topologicalClosure _
        (Subfield.subset_closure (Or.inr ⟨l, rfl⟩)))

theorem finOver_E (S : W4Base p Cp G) : isFinitelySpannedOver (fullRankClosedField S) S.F' := by
  obtain ⟨ι, hι, e, he⟩ := isFinitelySpannedOver_E S
  refine ⟨ι, hι, e, fun x hx => ?_⟩
  obtain ⟨a, ha, rfl⟩ := he x hx
  exact ⟨a, fun i => E0_le_E S (ha i), rfl⟩

theorem exists_eq_div_of_mem_parameterField (S : W4Base p Cp G) {b : Cp}
    (hb : b ∈ Subfield.closure ((closedGaussVariableField S : Set Cp) ∪ Set.range fun j : Fin S.d => S.ta j.succ)) :
    ∃ x ∈ parameterPolySubring S (closedGaussVariableField S), ∃ z ∈ parameterPolySubring S (closedGaussVariableField S), z ≠ 0 ∧ b = x / z := by
  obtain ⟨x, hx, z, hz, rfl⟩ := Subfield.mem_closure_iff.1 hb
  by_cases h0 : z = 0
  · exact ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, by rw [h0, div_zero, zero_div]⟩
  · exact ⟨x, hx, z, hz, h0, rfl⟩

theorem approxPolyZ_thm (S : W4Base p Cp G) :
    approxByLieCoordPoly S (fullRankClosedField S) (closedGaussVariableField S) := by
  classical
  intro s f hf ε hε
  set R := parameterPolySubring S (closedGaussVariableField S) with hR
  have hfT : ∀ a ∈ s, f a ∈ S.PolydiscTateAlgebra ⊤ := fun a ha => OP_le_top S _ (hf a ha)
  have hN : ∀ a, ∃ N : Finset (Fin S.g →₀ ℕ), a ∈ s → ∀ I ∉ N, gaussWeightTerm S (f a) I < ε := by
    intro a
    by_cases ha : a ∈ s
    · have hev : ∀ᶠ t in cofinite, gaussWeightTerm S (f a) t < ε :=
        (gaussWeightTerm_tendsto S (hfT a ha)).eventually (gt_mem_nhds hε)
      have hfin : {t | ¬ gaussWeightTerm S (f a) t < ε}.Finite := Filter.eventually_cofinite.1 hev
      refine ⟨hfin.toFinset, fun _ I hI => ?_⟩
      by_contra h
      exact hI (hfin.mem_toFinset.2 h)
    · exact ⟨∅, fun h => absurd h ha⟩
  choose N hNlt using hN
  have hα : ∀ (a : padicRationalSpace p S.h) (I : Fin S.g →₀ ℕ), ∃ x ∈ R, ∃ z ∈ R, z ≠ 0 ∧
      (a ∈ s → ‖coeff I (f a) - x / z‖ * I.prod (S.rad · ^ ·) < ε) := by
    intro a I
    by_cases ha : a ∈ s
    · have hc : coeff I (f a) ∈ _root_.closure
          ((Subfield.closure ((closedGaussVariableField S : Set Cp) ∪ Set.range fun j : Fin S.d => S.ta j.succ) :
            Subfield Cp) : Set Cp) :=
        (Subring.mem_inf.1 (hf a ha)).2 I
      have hpos := radPow_pos S I
      obtain ⟨b, hb, hdist⟩ := Metric.mem_closure_iff.1 hc (ε / I.prod (S.rad · ^ ·))
        (div_pos hε hpos)
      obtain ⟨x, hx, z, hz, hz0, rfl⟩ := exists_eq_div_of_mem_parameterField S hb
      refine ⟨x, hx, z, hz, hz0, fun _ => ?_⟩
      rw [dist_eq_norm] at hdist
      rwa [lt_div_iff₀ hpos] at hdist
    · exact ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, fun h => absurd h ha⟩
  choose x hxR z hzR hz0 hxz using hα
  set P : Finset (padicRationalSpace p S.h × (Fin S.g →₀ ℕ)) := s.sigma N |>.image (fun q => (q.1, q.2))
    with hP
  set Q : Cp := ∏ q ∈ P, z q.1 q.2 with hQ
  have hQ0 : Q ≠ 0 := Finset.prod_ne_zero_iff.2 fun q _ => hz0 q.1 q.2
  have hQR : Q ∈ R := prod_mem fun q _ => hzR q.1 q.2
  have hQα : ∀ q ∈ P, Q * (x q.1 q.2 / z q.1 q.2) ∈ R := by
    intro q hq
    have : Q * (x q.1 q.2 / z q.1 q.2) = x q.1 q.2 * ∏ r ∈ P.erase q, z r.1 r.2 := by
      rw [hQ, ← Finset.mul_prod_erase P (fun r => z r.1 r.2) hq]
      field_simp [hz0 q.1 q.2]
    rw [this]
    exact mul_mem (hxR _ _) (prod_mem fun r _ => hzR r.1 r.2)
  have hDex : ∀ q : padicRationalSpace p S.h × (Fin S.g →₀ ℕ), ∃ D : ℕ, q ∈ P → ∀ D' : ℕ, D ≤ D' →
      (C (Q * (x q.1 q.2 / z q.1 q.2)) * X 0 ^ D' : S.PS) ∈ lieCoordPolySubring S (closedGaussVariableField S) := by
    intro q
    by_cases hq : q ∈ P
    · obtain ⟨D, hD⟩ := exists_C_mul_X_pow_mem_lieCoordPolySubring S (closedGaussVariableField S) (hQα q hq)
      exact ⟨D, fun _ => hD⟩
    · exact ⟨0, fun h => absurd h hq⟩
  choose Dq hDq using hDex
  set D : ℕ := P.sup Dq with hD
  set q : S.PS := monomial (Finsupp.single 0 D) Q with hqdef
  have hQF' : Q ∈ S.F' := parameterPolySubring_le_F' S hQR
  have hqOP : q ∈ S.PolydiscTateAlgebra S.F' := monomial_mem_OP S _ hQF'
  have hqT : q ∈ S.PolydiscTateAlgebra ⊤ := OP_le_top S _ hqOP
  have hq0 : 0 < S.gauss q := by
    have h1 := gaussWeightTerm_le S hqT (Finsupp.single 0 D)
    have h2 : 0 < gaussWeightTerm S q (Finsupp.single 0 D) := by
      unfold gaussWeightTerm
      rw [hqdef, coeff_monomial, if_pos rfl]
      exact mul_pos (norm_pos_iff.2 hQ0) (radPow_pos S _)
    linarith
  let h : padicRationalSpace p S.h → S.PS := fun a => ∑ I ∈ N a, monomial I (x a I / z a I)
  have hcoeff_h : ∀ a J, coeff J (h a) = if J ∈ N a then x a J / z a J else 0 := by
    intro a J
    simp only [h, map_sum, coeff_monomial]
    rw [Finset.sum_ite_eq]
  have hhT : ∀ a, h a ∈ S.PolydiscTateAlgebra ⊤ := fun a =>
    sum_mem fun I _ => monomial_mem_OP S I (Subfield.mem_top _)
  refine ⟨q, hqOP, hq0, fun a => q * h a, fun a ha => ⟨?_, ?_⟩⟩
  · simp only [h, Finset.mul_sum]
    refine sum_mem fun I hI => ?_
    rw [hqdef, monomial_mul_monomial, monomial_mul_eq]
    have hmem : (a, I) ∈ P := by
      rw [hP, Finset.mem_image]
      exact ⟨⟨a, I⟩, Finset.mem_sigma.2 ⟨ha, hI⟩, rfl⟩
    refine mul_mem ?_ (monomial_one_mem S _ I)
    exact hDq (a, I) hmem D (Finset.le_sup hmem)
  · rw [← mul_sub, w_gauss_mul_eq S hqT (sub_mem (hfT a ha) (hhT a)), mul_comm ε]
    refine mul_le_mul_of_nonneg_left ?_ hq0.le
    refine w_gauss_le S fun I => ?_
    unfold gaussWeightTerm
    rw [map_sub, hcoeff_h]
    split_ifs with hI
    · exact (hxz a I ha).le
    · rw [sub_zero]
      exact (hNlt a ha I hI).le

theorem DecPolyZ_of (S : W4Base p Cp G) (hW : W4Norm S) (hDC : GroupRingComponentBound S) :
    ∃ K : ℝ, 0 ≤ K ∧ componentBoundLiePoly S (closedGaussVariableField S) K := by
  have hden : liePolyComponentsExpDense S (closedGaussVariableField S) :=
    expDense_of S _ (den1_of_gens S _ (w_gens_C1 S).1
      (w_gens_C1 S).2.1 (w_gens_C1 S).2.2)
  obtain ⟨K, hK⟩ := hDC hW
  refine ⟨max K 0, le_max_right _ _, fun n hT s g hg hdist => ?_⟩
  refine gauss_le_mul_snorm_of_approx S n s g
    (fun a ha => ⟨(hg a ha).1, lieCoordPolySubring_le S (closedGaussVariableField S) (hg a ha).2⟩)
    (max K 0) (le_max_right _ _) fun ε hε => ?_
  obtain ⟨s', c, hss', hs', happ, hsum⟩ := hden n hT s g hg hdist ε hε
  refine ⟨fun b => expSumComponentAt S s' c b, fun a ha => happ a ha, fun a ha => ?_⟩
  simp only
  rw [hsum]
  exact (hK n hT s' c (fun v hv => (hs' v hv).1) (fun v hv => (hs' v hv).2) a (hss' ha)).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel.snorm_nonneg₂ S _))

theorem decompositionFiniteExtension_thm (S : W4Base p Cp G) : DecompositionFiniteExtension S := by
  intro hW apply_eq_root_pow_mul F0 F hF0c hCF0 hta hFc hF'F hF0F hfin K hK
  obtain ⟨ι, hι, e, C0, hC⟩ := spectralCoordBound_of S F0 F
    (AbsoluteGrothendieck.LeafBundles.TraceDecomposition.hasTraceDualEmbeddings_of_isFinitelySpannedOver S F0 F hF0c hCF0 hta hFc hF'F hF0F hfin)
    (AbsoluteGrothendieck.LeafBundles.TraceDecomposition.embeddingActsOnSpectralNorm_of_le S F0 F hF0c hCF0 hta hFc hF'F hF0F)
  set K1 := max K 0
  set C1 := max C0 0
  refine ⟨(∑ i, ‖e i‖) * K1 * C1, fun n hT s f hf hd a ha => ?_⟩
  obtain ⟨g, hg, hfg, hsn⟩ := hC n hT s f hf hd
  have hx0 : 0 ≤ S.snorm (∑ b ∈ s, S.mono b (f b)) := AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel.snorm_nonneg₂ S _
  have hgi : ∀ i, S.gauss (g i a) ≤ K1 * (C1 * S.snorm (∑ b ∈ s, S.mono b (f b))) := by
    intro i
    have h1 := hK n hT s (g i) (fun b hb => ⟨(hf b hb).1, hg i b hb⟩) hd a ha
    have hs0 : 0 ≤ S.snorm (∑ b ∈ s, S.mono b (g i b)) := AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel.snorm_nonneg₂ S _
    calc S.gauss (g i a) ≤ K * S.snorm (∑ b ∈ s, S.mono b (g i b)) := h1
      _ ≤ K1 * S.snorm (∑ b ∈ s, S.mono b (g i b)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hs0
      _ ≤ K1 * (C1 * S.snorm (∑ b ∈ s, S.mono b (f b))) := by
          refine mul_le_mul_of_nonneg_left ((hsn i).trans ?_) (le_max_right _ _)
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) hx0
  have hOP : ∀ i, g i a ∈ S.PolydiscTateAlgebra ⊤ := fun i =>
    Subring.mem_inf.2 ⟨(Subring.mem_inf.1 (hg i a ha)).1, fun _ => Subfield.mem_top _⟩
  rw [hfg a ha]
  calc S.gauss (∑ i, C (e i) * g i a) ≤ ∑ i, ‖e i‖ * S.gauss (g i a) :=
        gauss_sum_C_mul_le S e (fun i => g i a) hOP
    _ ≤ ∑ i, ‖e i‖ * (K1 * (C1 * S.snorm (∑ b ∈ s, S.mono b (f b)))) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hgi i) (norm_nonneg _)
    _ = (∑ i, ‖e i‖) * K1 * C1 * S.snorm (∑ b ∈ s, S.mono b (f b)) := by
        rw [← Finset.sum_mul]; ring

theorem componentDecompositionBound_of (S : W4Base p Cp G) (hDC : GroupRingComponentBound S) : ComponentDecompositionBound S := by
  intro hW F hFc hF'F hF
  have apply_eq_root_pow_mul := AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.KummerSupNorm.supNormMultiplicative_holds S
  obtain ⟨K, hK0, hD⟩ := DecPolyZ_of S hW hDC
  have hE := componentBoundOver_of_goodApprox S hW apply_eq_root_pow_mul (fullRankClosedField_le_F' S) hK0
    (approxByBoundedComponents_of S (approxPolyZ_thm S) hD)
  exact decompositionFiniteExtension_thm S hW apply_eq_root_pow_mul (fullRankClosedField S) F (fullRankClosedField_closed S) (C_le_fullRankClosedField S)
    (ta_mem_fullRankClosedField S) hFc hF'F ((fullRankClosedField_le_F' S).trans hF'F)
    (isFinitelySpannedOver_trans (finOver_E S) (isFinitelySpannedOver_of_finOverF' S hF)) K hE

end

end AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.A
