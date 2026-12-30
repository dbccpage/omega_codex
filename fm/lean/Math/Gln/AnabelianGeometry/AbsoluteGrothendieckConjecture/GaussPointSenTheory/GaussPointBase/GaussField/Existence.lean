import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.GaussPointBase.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.GaussField.Basic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.GaussField.Completion

namespace AbsoluteGrothendieck.GaussPointSenTheory.G

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial MvPowerSeries UniformSpace

noncomputable section

variable (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] (d : ℕ)

instance fact_forall_unit_polyradius_pos : Fact (∀ i : Fin d, 0 < (fun _ : Fin d => (1 : ℝ)) i) :=
  ⟨fun _ => one_pos⟩

abbrev tateFractionGaussField : Type := tateGaussField K d (fun _ : Fin d => (1 : ℝ))

theorem finsupp_prod_unit_polyradius_pow_eq_one (t : Fin d →₀ ℕ) :
    t.prod (fun i n => (fun _ : Fin d => (1 : ℝ)) i ^ n) = 1 := by
  simp [Finsupp.prod]

theorem polyradiusGaussNorm_one_eq_iSup_norm_coeff (f : MvPowerSeries (Fin d) K) :
    polyradiusGaussNorm (fun _ : Fin d => (1 : ℝ)) f = ⨆ I, ‖MvPowerSeries.coeff I f‖ := by
  unfold polyradiusGaussNorm MvPowerSeries.gaussNorm
  congr 1
  ext I
  rw [finsupp_prod_unit_polyradius_pow_eq_one, mul_one]

theorem coe_mvPolynomial_mem_tateAlgebra_one (P : MvPolynomial (Fin d) K) :
    (P : MvPowerSeries (Fin d) K) ∈ polyradiusTateAlgebra K d (fun _ : Fin d => (1 : ℝ)) := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.coe_C]; exact MvPowerSeries.isRestricted_C _ a
  | add p q hp hq => rw [MvPolynomial.coe_add]; exact Subring.add_mem _ hp hq
  | mul_X p i hp =>
    rw [MvPolynomial.coe_mul, MvPolynomial.coe_X]
    refine Subring.mul_mem _ hp ?_
    rw [MvPowerSeries.X_def]
    exact MvPowerSeries.isRestricted_monomial _ _ _

def mvPolynomialToTateAlgebra : MvPolynomial (Fin d) K →+* polyradiusTateAlgebra K d (fun _ : Fin d => (1 : ℝ)) :=
  (MvPolynomial.coeToMvPowerSeries.ringHom (σ := Fin d) (R := K)).codRestrict _
    (coe_mvPolynomial_mem_tateAlgebra_one K d)

theorem mvPolynomialToTateAlgebra_coe (P : MvPolynomial (Fin d) K) :
    ((mvPolynomialToTateAlgebra K d P : polyradiusTateAlgebra K d (fun _ : Fin d => (1 : ℝ))) : MvPowerSeries (Fin d) K) =
      (P : MvPowerSeries (Fin d) K) := rfl

def mvPolynomialToTateFractionField : MvPolynomial (Fin d) K →+* tateFractionGaussField K d :=
  (algebraMap (polyradiusTateAlgebra K d (fun _ : Fin d => (1 : ℝ))) (tateFractionGaussField K d)).comp (mvPolynomialToTateAlgebra K d)

def mvPolynomialToGaussField : MvPolynomial (Fin d) K →+* Completion (tateFractionGaussField K d) :=
  Completion.coeRingHom.comp (mvPolynomialToTateFractionField K d)

theorem mvPolynomialToGaussField_apply (P : MvPolynomial (Fin d) K) :
    mvPolynomialToGaussField K d P = ((mvPolynomialToTateFractionField K d P : tateFractionGaussField K d) : Completion (tateFractionGaussField K d)) := rfl

theorem mvPolynomialToTateFractionField_norm (P : MvPolynomial (Fin d) K) :
    ‖mvPolynomialToTateFractionField K d P‖ = ⨆ I, ‖P.coeff I‖ := by
  change ‖algebraMap (polyradiusTateAlgebra K d (fun _ : Fin d => (1 : ℝ))) (tateFractionGaussField K d) (mvPolynomialToTateAlgebra K d P)‖ = _
  rw [norm_algebraMap_tateGaussField_eq_gaussNorm, mvPolynomialToTateAlgebra_coe, polyradiusGaussNorm_one_eq_iSup_norm_coeff]
  simp only [MvPolynomial.coeff_coe]

theorem mvPolynomialToGaussField_norm (P : MvPolynomial (Fin d) K) :
    ‖mvPolynomialToGaussField K d P‖ = ⨆ I, ‖P.coeff I‖ := by
  rw [mvPolynomialToGaussField_apply, Completion.norm_coe, mvPolynomialToTateFractionField_norm]

def constToGaussField : K →+* Completion (tateFractionGaussField K d) := (mvPolynomialToGaussField K d).comp MvPolynomial.C

def gaussFieldVariable : Fin d → Completion (tateFractionGaussField K d) := fun i => mvPolynomialToGaussField K d (MvPolynomial.X i)

theorem constToGaussField_norm (a : K) : ‖constToGaussField K d a‖ = ‖a‖ := by
  change ‖((algebraMap (polyradiusTateAlgebra K d (fun _ : Fin d => (1 : ℝ))) (tateFractionGaussField K d)
    (mvPolynomialToTateAlgebra K d (MvPolynomial.C a)) : tateFractionGaussField K d) : Completion (tateFractionGaussField K d))‖ = _
  rw [Completion.norm_coe, norm_algebraMap_tateGaussField_eq_gaussNorm, mvPolynomialToTateAlgebra_coe, MvPolynomial.coe_C]
  exact polyradiusGaussNorm_C _ a

theorem eval_gaussFieldVariable_eq_mvPolynomialToGaussField (P : MvPolynomial (Fin d) K) :
    MvPolynomial.eval₂ (constToGaussField K d) (gaussFieldVariable K d) P = mvPolynomialToGaussField K d P := by
  have h : MvPolynomial.eval₂Hom (constToGaussField K d) (gaussFieldVariable K d) = mvPolynomialToGaussField K d :=
    MvPolynomial.ringHom_ext (fun a => by simp [constToGaussField]) (fun i => by simp [gaussFieldVariable])
  rw [← MvPolynomial.coe_eval₂Hom, h]

theorem exists_mvPolynomial_norm_coeff_sub_lt (f : MvPowerSeries (Fin d) K)
    (hf : MvPowerSeries.IsRestricted (fun _ : Fin d => (1 : ℝ)) f) (δ : ℝ) (hδ : 0 < δ) :
    ∃ P : MvPolynomial (Fin d) K,
      ∀ I, ‖MvPowerSeries.coeff I (f - (P : MvPowerSeries (Fin d) K))‖ < δ := by
  classical
  have hfin : {t | ¬ ‖MvPowerSeries.coeff t f‖ * t.prod (fun i n => (fun _ : Fin d => (1 : ℝ)) i ^ n) < δ}.Finite :=
    Filter.eventually_cofinite.mp (hf.eventually (gt_mem_nhds hδ))
  refine ⟨∑ I ∈ hfin.toFinset, MvPolynomial.monomial I (MvPowerSeries.coeff I f), fun I => ?_⟩
  rw [map_sub, MvPolynomial.coeff_coe, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · simpa using hδ
  · rw [sub_zero]
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not, finsupp_prod_unit_polyradius_pow_eq_one, mul_one] at h
    exact h

theorem exists_norm_sub_mvPolynomialToGaussRatFunc_lt (a : polyradiusTateAlgebra K d (fun _ : Fin d => (1 : ℝ))) (δ : ℝ) (hδ : 0 < δ) :
    ∃ P : MvPolynomial (Fin d) K,
      ‖algebraMap (polyradiusTateAlgebra K d (fun _ : Fin d => (1 : ℝ))) (tateFractionGaussField K d) a - mvPolynomialToTateFractionField K d P‖ < δ := by
  obtain ⟨P, hP⟩ := exists_mvPolynomial_norm_coeff_sub_lt K d (a : MvPowerSeries (Fin d) K) a.2 (δ / 2) (half_pos hδ)
  refine ⟨P, ?_⟩
  change ‖algebraMap (polyradiusTateAlgebra K d (fun _ : Fin d => (1 : ℝ))) (tateFractionGaussField K d) a -
    algebraMap (polyradiusTateAlgebra K d (fun _ : Fin d => (1 : ℝ))) (tateFractionGaussField K d) (mvPolynomialToTateAlgebra K d P)‖ < δ
  rw [← map_sub, norm_algebraMap_tateGaussField_eq_gaussNorm]
  have hc : ((a - mvPolynomialToTateAlgebra K d P : polyradiusTateAlgebra K d (fun _ : Fin d => (1 : ℝ))) :
      MvPowerSeries (Fin d) K) = (a : MvPowerSeries (Fin d) K) - (P : MvPowerSeries (Fin d) K) := by
    rfl
  rw [hc, polyradiusGaussNorm_one_eq_iSup_norm_coeff]
  refine lt_of_le_of_lt (ciSup_le fun I => (hP I).le) (half_lt_self hδ)

theorem exists_dist_div_div_lt_of_norm_sub_lt {F : Type*} [NormedField F] (A B : F) (hB : B ≠ 0) (ε : ℝ)
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ u v : F, ‖A - u‖ < δ → ‖B - v‖ < δ → dist (u / v) (A / B) < ε := by
  have hc : ContinuousAt (fun q : F × F => q.1 / q.2) (A, B) :=
    continuousAt_fst.div continuousAt_snd hB
  obtain ⟨δ, hδ, hδc⟩ := Metric.continuousAt_iff.mp hc ε hε
  refine ⟨δ, hδ, fun u v hu hv => ?_⟩
  have hd : dist (u, v) (A, B) < δ := by
    rw [Prod.dist_eq, max_lt_iff, dist_comm, dist_eq_norm, dist_comm v, dist_eq_norm]
    exact ⟨hu, hv⟩
  exact hδc hd

theorem exists_dist_mvPolynomialToGaussRatFunc_div_lt (y : tateFractionGaussField K d) (ε : ℝ) (hε : 0 < ε) :
    ∃ P Q : MvPolynomial (Fin d) K, mvPolynomialToTateFractionField K d Q ≠ 0 ∧
      dist (mvPolynomialToTateFractionField K d P / mvPolynomialToTateFractionField K d Q) y < ε := by
  obtain ⟨a, b, hb, rfl⟩ :=
    IsFractionRing.div_surjective (A := polyradiusTateAlgebra K d (fun _ : Fin d => (1 : ℝ))) y
  have hB : algebraMap (polyradiusTateAlgebra K d (fun _ : Fin d => (1 : ℝ))) (tateFractionGaussField K d) b ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  obtain ⟨δ, hδ, hδc⟩ := exists_dist_div_div_lt_of_norm_sub_lt _ _ hB ε hε
  have hBpos := norm_pos_iff.mpr hB
  obtain ⟨P, hP⟩ := exists_norm_sub_mvPolynomialToGaussRatFunc_lt K d a δ hδ
  obtain ⟨Q, hQ⟩ := exists_norm_sub_mvPolynomialToGaussRatFunc_lt K d b (min δ _) (lt_min hδ hBpos)
  refine ⟨P, Q, ?_, hδc _ _ hP (hQ.trans_le (min_le_left _ _))⟩
  intro h0
  have := hQ.trans_le (min_le_right _ _)
  rw [h0, sub_zero] at this
  exact lt_irrefl _ this

theorem exists_norm_sub_mvPolynomialToGaussField_div_lt (x : Completion (tateFractionGaussField K d)) (ε : ℝ) (hε : 0 < ε) :
    ∃ P Q : MvPolynomial (Fin d) K, mvPolynomialToGaussField K d Q ≠ 0 ∧
      ‖x - mvPolynomialToGaussField K d P / mvPolynomialToGaussField K d Q‖ < ε := by
  obtain ⟨y, hy⟩ := Completion.denseRange_coe.exists_dist_lt x (half_pos hε)
  obtain ⟨P, Q, hQ, hPQ⟩ := exists_dist_mvPolynomialToGaussRatFunc_div_lt K d y (ε / 2) (half_pos hε)
  refine ⟨P, Q, ?_, ?_⟩
  · rw [mvPolynomialToGaussField_apply]
    intro h
    exact hQ (Completion.coe_eq_zero_iff.mp h)
  · have hdiv : ((mvPolynomialToTateFractionField K d P / mvPolynomialToTateFractionField K d Q : tateFractionGaussField K d) : Completion (tateFractionGaussField K d)) =
        ((mvPolynomialToTateFractionField K d P : tateFractionGaussField K d) : Completion (tateFractionGaussField K d)) /
          ((mvPolynomialToTateFractionField K d Q : tateFractionGaussField K d) : Completion (tateFractionGaussField K d)) :=
      map_div₀ (Completion.coeRingHom (α := tateFractionGaussField K d)) _ _
    rw [mvPolynomialToGaussField_apply, mvPolynomialToGaussField_apply, ← hdiv, ← dist_eq_norm]
    calc dist x ((mvPolynomialToTateFractionField K d P / mvPolynomialToTateFractionField K d Q : tateFractionGaussField K d) : Completion (tateFractionGaussField K d))
        ≤ dist x (y : Completion (tateFractionGaussField K d)) +
          dist (y : Completion (tateFractionGaussField K d))
            ((mvPolynomialToTateFractionField K d P / mvPolynomialToTateFractionField K d Q : tateFractionGaussField K d) : Completion (tateFractionGaussField K d)) :=
          dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := by
          refine add_lt_add hy ?_
          rw [Completion.dist_eq, dist_comm]
          exact hPQ
      _ = ε := add_halves ε

theorem gaussRatFuncField_exists_norm_eq_norm_const (y : tateFractionGaussField K d) (hy : y ≠ 0) : ∃ c : K, ‖y‖ = ‖c‖ := by
  obtain ⟨a, b, hb, rfl⟩ :=
    IsFractionRing.div_surjective (A := polyradiusTateAlgebra K d (fun _ : Fin d => (1 : ℝ))) y
  have hB : algebraMap (polyradiusTateAlgebra K d (fun _ : Fin d => (1 : ℝ))) (tateFractionGaussField K d) b ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  have hA : algebraMap (polyradiusTateAlgebra K d (fun _ : Fin d => (1 : ℝ))) (tateFractionGaussField K d) a ≠ 0 := by
    intro h; apply hy; rw [h, zero_div]
  have ha0 : (a : MvPowerSeries (Fin d) K) ≠ 0 := by
    intro h; apply hA
    rw [show a = 0 from Subtype.ext h, map_zero]
  have hb0 : (b : MvPowerSeries (Fin d) K) ≠ 0 := by
    intro h; apply hB
    rw [show b = 0 from Subtype.ext h, map_zero]
  obtain ⟨I, hI⟩ := exists_norm_coeff_mul_eq_polyradiusGaussNorm (fun _ => one_pos) a.2 ha0
  obtain ⟨J, hJ⟩ := exists_norm_coeff_mul_eq_polyradiusGaussNorm (fun _ => one_pos) b.2 hb0
  rw [finsupp_prod_unit_polyradius_pow_eq_one, mul_one] at hI hJ
  refine ⟨MvPowerSeries.coeff I (a : MvPowerSeries (Fin d) K) /
    MvPowerSeries.coeff J (b : MvPowerSeries (Fin d) K), ?_⟩
  rw [norm_div, norm_div, norm_algebraMap_tateGaussField_eq_gaussNorm, norm_algebraMap_tateGaussField_eq_gaussNorm, hI, hJ]

theorem completion_gaussRatFuncField_exists_norm_eq_norm_const (x : Completion (tateFractionGaussField K d)) (hx : x ≠ 0) : ∃ c : K, ‖x‖ = ‖c‖ := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  obtain ⟨y, hy⟩ := Completion.denseRange_coe.exists_dist_lt x hpos
  rw [dist_eq_norm] at hy
  set z : Completion (tateFractionGaussField K d) := (y : Completion (tateFractionGaussField K d)) with hz
  have h1 : ‖z‖ ≤ ‖x‖ := by
    have h := IsUltrametricDist.norm_add_le_max x (-(x - z))
    rw [norm_neg, show x + -(x - z) = z by ring] at h
    exact h.trans (max_le le_rfl hy.le)
  have h2 : ‖x‖ ≤ ‖z‖ := by
    have h := IsUltrametricDist.norm_add_le_max z (x - z)
    rw [show z + (x - z) = x by ring] at h
    rcases le_max_iff.mp h with h' | h'
    · exact h'
    · exact absurd (h'.trans_lt hy) (lt_irrefl _)
  have hyz : ‖y‖ = ‖x‖ := by rw [← Completion.norm_coe]; exact le_antisymm h1 h2
  have hy0 : y ≠ 0 := by
    intro h; rw [h, norm_zero] at hyz; exact hpos.ne hyz
  obtain ⟨c, hc⟩ := gaussRatFuncField_exists_norm_eq_norm_const K d y hy0
  exact ⟨c, hyz.symm.trans hc⟩

theorem gauss_exists_of [CharZero K] : Nonempty (GaussField K d) :=
  ⟨{ H := Completion (tateFractionGaussField K d)
     instNF := inferInstance
     instUltrametric := inferInstance
     instCS := inferInstance
     charZeroInstance := charZero_of_injective_ringHom (constToGaussField K d).injective
     iK := constToGaussField K d
     baseEmbedding_norm := constToGaussField_norm K d
     ta := gaussFieldVariable K d
     mono := fun P => (congrArg norm (eval_gaussFieldVariable_eq_mvPolynomialToGaussField K d P)).trans (mvPolynomialToGaussField_norm K d P)
     dense := fun x ε hε => by
       obtain ⟨P, Q, h1, h2⟩ := exists_norm_sub_mvPolynomialToGaussField_div_lt K d x ε hε
       refine ⟨P, Q, ?_, ?_⟩
       · rw [eval_gaussFieldVariable_eq_mvPolynomialToGaussField]; exact h1
       · rw [eval_gaussFieldVariable_eq_mvPolynomialToGaussField, eval_gaussFieldVariable_eq_mvPolynomialToGaussField]; exact h2
     val := completion_gaussRatFuncField_exists_norm_eq_norm_const K d }⟩

end

end AbsoluteGrothendieck.GaussPointSenTheory.G
