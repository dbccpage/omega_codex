import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.CauchySchwarzBound.BoundedLengthSpan
set_option autoImplicit false
set_option linter.unusedSectionVars false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.hCS
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.GaussianLocalMoments

instance grpBorel' (n : ℕ) (sp : Prop) : BorelSpace (grp n sp) := ⟨rfl⟩

variable {B : Base} (W : TowerWithFamilies B)

theorem finite_setOf_nm_le₂ (hA : B.toPlaces.HasBoundedNormMultiplicity) (t : ℝ) : {p : B.P | (nm p : ℝ) ≤ t}.Finite := by
  refine Set.Finite.subset (Set.Finite.biUnion (Finset.range (⌊t⌋₊ + 1)).finite_toSet
    fun m _ => (hA.2.choose_spec m).1) fun p hp => ?_
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.coe_range, Set.mem_Iio]
  refine ⟨nm p, ?_, rfl⟩
  have : nm p ≤ ⌊t⌋₊ := Nat.le_floor hp
  omega

def p1 (v : B.V) : B.P := ⟨(v, false, 1), fun h => absurd h (by simp)⟩

theorem primeNorm_degreeOnePrime (v : B.V) : nm (p1 v) = B.q v := by simp [p1, nm, deg, pl]

theorem place_degreeOnePrime (v : B.V) : pl (p1 v) = v := rfl

theorem finV (hA : B.toPlaces.HasBoundedNormMultiplicity) (t : ℝ) : {v : B.V | (B.q v : ℝ) ≤ t}.Finite := by
  refine ((finite_setOf_nm_le₂ hA t).image pl).subset fun v hv => ⟨p1 v, ?_, place_degreeOnePrime v⟩
  simp only [Set.mem_ofPred_eq, primeNorm_degreeOnePrime]; exact hv

theorem q_two (hA : B.toPlaces.HasBoundedNormMultiplicity) (v : B.V) : 2 ≤ B.q v := hA.1 v

theorem sum_q_rpow_neg_two_bounded (hA : B.toPlaces.HasBoundedNormMultiplicity) : ∃ Sq : ℝ, ∀ Vs : Finset B.V, ∑ v ∈ Vs, (B.q v : ℝ) ^ (-2 : ℝ) ≤ Sq := by
  obtain ⟨Mc, hMc⟩ := hA.2
  have hsum : Summable (fun m : ℕ => (m : ℝ) ^ (-2 : ℝ)) := Real.summable_nat_rpow.mpr (by norm_num)
  refine ⟨Mc * ∑' m : ℕ, (m : ℝ) ^ (-2 : ℝ), fun Vs => ?_⟩
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun v => B.q v) (t := Vs.image fun v => B.q v)
    (fun v hv => Finset.mem_image_of_mem _ hv)]
  have exists_place_above₆ : ∀ m ∈ Vs.image (fun v => B.q v),
      ∑ v ∈ Vs.filter (fun v => B.q v = m), (B.q v : ℝ) ^ (-2 : ℝ) ≤ Mc * (m : ℝ) ^ (-2 : ℝ) := by
    intro m _
    rw [Finset.sum_congr rfl fun v hv => by rw [(Finset.mem_filter.mp hv).2], Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hinj : ((Vs.filter fun v => B.q v = m).card : ℕ) ≤ {p : B.P | nm p = m}.ncard := by
      rw [← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard_of_injOn p1 (fun v hv => ?_) (fun v _ w _ h => ?_) (hMc m).1
      · simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hv; simp [primeNorm_degreeOnePrime, hv.2]
      · have := congrArg pl h; simpa [place_degreeOnePrime] using this
    exact_mod_cast hinj.trans (hMc m).2
  refine (Finset.sum_le_sum exists_place_above₆).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  exact hsum.sum_le_tsum _ fun m _ => Real.rpow_nonneg (Nat.cast_nonneg _) _

theorem cont_tr {n : ℕ} {sp : Prop} (z : ℂ) (m : ℕ) : Continuous fun h : grp n sp => ((z • h.val.val) ^ m).trace := by
  have h0 : Continuous fun h : grp n sp => h.val.val := continuous_subtype_val.comp continuous_subtype_val
  exact (((continuous_const (y := z)).smul h0).pow m).matrix_trace

theorem meas_x (i : W.Fam) (p : B.P) : Measurable (W.x i p) := by
  have hc : Continuous fun h : grp W.n (B.split (pl p)) =>
      ((if B.split (pl p) then
        (if p.1.2.1 then conj (((W.ζ i (pl p) : ℂ) • h.val.val) ^ deg p).trace
          else (((W.ζ i (pl p) : ℂ) • h.val.val) ^ deg p).trace)
      else (h.val.val ^ deg p).trace) - mu p) / (Real.sqrt (deg p) : ℂ) := by
    refine Continuous.div_const (Continuous.sub ?_ continuous_const) _
    split_ifs
    · exact Complex.continuous_conj.comp (cont_tr _ _)
    · exact cont_tr _ _
    · simpa using cont_tr (n := W.n) (sp := B.split (pl p)) 1 (deg p)
  exact hc.measurable.comp (measurable_pi_apply (pl p))

theorem measurable_gpt (v : B.V) : Measurable (associatedPoint W v) := measurable_update _


theorem BM_localGroupFactor (i : W.Fam) (v : B.V) (b : B.P → ℂ) (Ps : Finset B.P) (hb : ∀ p ∉ Ps, b p = 0) :
    BoundedMeasurable (LocalGroupFactor W i v b) := by
  have e1 : ∀ h, LocalGroupFactor W i v b h = exp (∑ p ∈ Ps.filter (fun p => pl p = v), b p * W.x i p (associatedPoint W v h) -
      (∑ p ∈ Ps.filter (fun p => pl p = v), b p * b (bar p)) / 2) := fun h => by
    have := localGroupFactor_fin W i v b Ps hb (associatedPoint W v h)
    simpa [associatedPoint] using this
  refine ⟨?_, Real.exp (∑ p ∈ Ps.filter (fun p => pl p = v), ‖b p‖ * (2 * W.n + 2) +
      ‖(∑ p ∈ Ps.filter (fun p => pl p = v), b p * b (bar p)) / 2‖), fun h => ?_⟩
  · have : LocalGroupFactor W i v b = fun h => exp (∑ p ∈ Ps.filter (fun p => pl p = v), b p * W.x i p (associatedPoint W v h) -
        (∑ p ∈ Ps.filter (fun p => pl p = v), b p * b (bar p)) / 2) := funext e1
    rw [this]
    refine Complex.measurable_exp.comp (Measurable.sub ?_ measurable_const)
    exact Finset.measurable_sum _ fun p _ => measurable_const.mul ((meas_x W i p).comp (measurable_gpt W v))
  · rw [e1, Complex.norm_exp]
    refine Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ((norm_sub_le _ _).trans (add_le_add ?_ le_rfl)))
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (x_le W i p _) (norm_nonneg _)

theorem integral_restrict_eq_integral_pi (hp : ∀ v, IsProbabilityMeasure (W.hμ v)) (Vs : Finset B.V)
    (Φ : (∀ v : Vs, grp W.n (B.split v.1)) → ℂ) (hΦ : Measurable Φ) :
    ∫ g, Φ (fun v => g v.1) ∂W.μK = ∫ y, Φ y ∂Measure.pi (fun v : Vs => W.hμ v.1) := by
  haveI := hp
  unfold TowerWithFamilies.μK
  rw [← Measure.infinitePi_map_restrict (μ := W.hμ) (I := Vs)]
  exact (integral_map (Finset.measurable_restrict Vs).aemeasurable hΦ.aestronglyMeasurable).symm

theorem integral_restrict_eq_integral_pi_real (hp : ∀ v, IsProbabilityMeasure (W.hμ v)) (Vs : Finset B.V)
    (Φ : (∀ v : Vs, grp W.n (B.split v.1)) → ℝ) (hΦ : Measurable Φ) :
    ∫ g, Φ (fun v => g v.1) ∂W.μK = ∫ y, Φ y ∂Measure.pi (fun v : Vs => W.hμ v.1) := by
  haveI := hp
  unfold TowerWithFamilies.μK
  rw [← Measure.infinitePi_map_restrict (μ := W.hμ) (I := Vs)]
  exact (integral_map (Finset.measurable_restrict Vs).aemeasurable hΦ.aestronglyMeasurable).symm
end ArtinGaloisProofs.hCS
