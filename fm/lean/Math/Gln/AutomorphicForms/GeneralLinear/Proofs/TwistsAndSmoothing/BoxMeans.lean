import Gln.AutomorphicForms.GeneralLinear.Proofs.TwistsAndSmoothing.IntegralBasisCoordinates

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology NNReal Pointwise

noncomputable section
namespace GeneralLinearForms.Proofs₂.SmoothingBoxMeans
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.TwistsAndSmoothing

variable {k : Type} [Field k] [NumberField k]

theorem avg_eq [AdeleTopologyProperties k] {ι : Type} [Fintype ι] (B : AdeleComponentProperties k) (hH : (muA k).IsAddHaarMeasure) (hD : MeasurableSet (D0 k))
    (hmap : ((muA k).restrict (D0 k)).map (fun x => co k (pinf x)) = (volume : Measure (J k → ℝ)).restrict (Set.Icc 0 1))
    (G : (ι → Ad k) → ℂ) (G' : (ι → J k → ℝ) → ℂ) (hG' : Continuous G')
    (h : ∀ x ∈ Set.univ.pi fun _ : ι => D0 k, G x = G' fun i => co k (pinf (x i))) :
    avg G = ∫ t in Set.Icc (0 : ι → J k → ℝ) 1, G' t := by
  have hm : Measurable (fun x : Ad k => co k (pinf x)) := (co k).continuous.measurable.comp B.cont.1.measurable
  have hp : MeasurePreserving (fun (x : ι → Ad k) i => co k (pinf (x i)))
      (Measure.pi fun _ : ι => (muA k).restrict (D0 k))
      (Measure.pi fun _ : ι => (volume : Measure (J k → ℝ)).restrict (Set.Icc 0 1)) :=
    measurePreserving_pi _ _ fun _ => ⟨hm, hmap⟩
  have hR : (volume : Measure (ι → J k → ℝ)).restrict (Set.Icc 0 1) =
      Measure.pi fun _ : ι => (volume : Measure (J k → ℝ)).restrict (Set.Icc 0 1) := by
    rw [volume_pi, ← Set.pi_univ_Icc, Measure.restrict_pi_pi]
    rfl
  unfold avg muP
  rw [setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => hD) h, Measure.restrict_pi_pi, hR, ← hp.map_eq,
    integral_map hp.measurable.aemeasurable hG'.aestronglyMeasurable]

theorem smulIcc {ι κ : Type} (L : ℝ) (hL : 0 < L) :
    L • Set.Icc (0 : ι → κ → ℝ) 1 = Set.Icc (0 : ι → κ → ℝ) fun _ _ => L := by
  ext t
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hL.ne']
  simp only [Set.mem_Icc, Pi.le_def, Pi.zero_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i j => ?_, fun i j => ?_⟩
    · have := h1 i j
      exact (mul_nonneg_iff_of_pos_left (inv_pos.2 hL)).1 this
    · have := h2 i j
      rwa [inv_mul_le_iff₀ hL, mul_one] at this
  · rintro ⟨h1, h2⟩
    refine ⟨fun i j => mul_nonneg (inv_pos.2 hL).le (h1 i j), fun i j => ?_⟩
    rw [inv_mul_le_iff₀ hL, mul_one]
    exact h2 i j

theorem main : NumberFieldPlaces.St_q1 → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_sa → AdelicAnalysis.St_mu → AdelicAnalysis.St_avg → RealBoxMeanFormula := by
  intro _ hbas _ hsa hmu havg k _ _ _ ι _ F L hL hF hPer hinv
  have B := hbas k
  obtain ⟨hH, hm1, c, -, hc⟩ := hmu k
  have hD : MeasurableSet (D0 k) := (hsa k).2.1
  have hmap := map_restrict_coordinates_eq_volume_Icc B hm1 c hc
  have hLr : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero hL)
  set f : (ι → J k → ℝ) → ℂ := fun t => F fun i => infiniteInclusion (pt (t i)) with hf
  have hfc : Continuous f := hF.comp (continuous_pi fun i => B.cont.2.1.comp (pt_cont.comp (continuous_apply i)))
  have hLk : (L : k) ≠ 0 := Nat.cast_ne_zero.2 hL
  let γ : GL ι k := Units.map (algebraMap k (Matrix ι ι k)).toMonoidHom (Units.mk0 (L : k) hLk)
  have hγ : ∀ x : ι → Ad k, γ.val.map (algebraMap k (Ad k)) *ᵥ x = L • x := by
    intro x
    have : γ.val.map (algebraMap k (Ad k)) = (L : Ad k) • (1 : Matrix ι ι (Ad k)) := by
      ext a b
      by_cases hab : a = b <;> simp [γ, Matrix.natCast_apply, hab]
    rw [this, Matrix.smul_mulVec, Matrix.one_mulVec]
    ext i
    simp
  have h1 : avg (fun x => F (L • x)) = avg F := by
    have := (havg k ι).lin F γ hF hPer
    simpa only [hγ] using this
  have h2 : avg (fun x => F (L • x)) = ∫ t in Set.Icc (0 : ι → J k → ℝ) 1, f ((L : ℝ) • t) := by
    refine avg_eq B hH hD hmap _ _ (hfc.comp (continuous_const_smul _)) fun x hx => ?_
    have hx' : ∀ i, x i ∈ D0 k := fun i => hx i (Set.mem_univ i)
    set y : ι → Ad k := fun i => x i - infiniteInclusion (pinf (x i)) with hy
    have hy1 : ∀ i, pinf (y i) = 0 ∧ IsIntegralAdele₂ (y i) := by
      intro i
      refine ⟨by simp [hy, (B.infiniteEmbeddingComponents _).1], fun v => ?_⟩
      simp only [hy, map_sub, (B.infiniteEmbeddingComponents _).2 v, sub_zero]
      exact (hx' i).2 v
    have e1 : x = (fun i => infiniteInclusion (pinf (x i))) + y := by
      ext i; simp [hy]
    have e2 : F (L • x) = F (L • fun i => infiniteInclusion (pinf (x i))) := by
      conv_lhs => rw [e1, smul_add]
      exact hinv _ _ hy1
    rw [e2]
    simp only [hf]
    congr 1
    ext i
    show L • infiniteInclusion (pinf (x i)) = infiniteInclusion (pt ((L : ℝ) • co k (pinf (x i))))
    rw [pt_smul, pt_co, Nat.cast_smul_eq_nsmul, map_nsmul]
  have h3 := Measure.setIntegral_comp_smul_of_pos (volume : Measure (ι → J k → ℝ)) f (Set.Icc 0 1) hLr
  rw [smulIcc L hLr] at h3
  have hdim : Module.finrank ℝ (ι → J k → ℝ) = Fintype.card ι * Module.finrank ℚ k := by
    rw [Module.finrank_pi_fintype]
    simp only [Module.finrank_fintype_fun_eq_card, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [← RingOfIntegers.rank k, Module.finrank_eq_card_chooseBasisIndex]
  rw [← h1, h2, h3, hdim]
  have hne : ((L : ℝ) ^ (Fintype.card ι * Module.finrank ℚ k)) ≠ 0 := pow_ne_zero _ hLr.ne'
  rw [Complex.real_smul]
  push_cast
  rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hne), one_mul]

end GeneralLinearForms.Proofs₂.SmoothingBoxMeans
