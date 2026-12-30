import Gln.ArtinConjecture.GaloisFields.PadicGroups.SupercuspidalTestFunctions.HaarIntegral
import Gln.ArtinConjecture.GaloisFields.PadicGroups.SupercuspidalTestFunctions.Periods
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.SupercuspidalFixedPlace
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.G1 WhittakerFunctionals LocalCorrespondence LocalCorrespondence.LF
set_option linter.unusedSectionVars false
variable {x : LocalCorrespondence.LF} {m n : ℕ}

def InCentralPeriodShell (g : x.G n) : Prop := (x.q : ℝ) ^ (-(n : ℤ)) < ‖g.val.det‖ ∧ ‖g.val.det‖ ≤ 1

theorem sd_mul {d g : x.G n} (h : ‖d.val.det‖ = 1) : (InCentralPeriodShell (d * g) ↔ InCentralPeriodShell g) ∧ (InCentralPeriodShell (g * d) ↔ InCentralPeriodShell g) := by
  simp only [InCentralPeriodShell, Units.val_mul, det_mul, norm_mul, h, one_mul, mul_one, and_self]

theorem q_gt (x : LocalCorrespondence.LF) : (1 : ℝ) < (x.q : ℝ) := by
  have := one_lt_residueCard₇ x.v
  simpa [qv, LF.q] using this

theorem sd_one (hn : 0 < n) : InCentralPeriodShell (1 : x.G n) := by
  refine ⟨?_, by simp⟩
  rw [Units.val_one, det_one, norm_one, _root_.zpow_neg, zpow_natCast]
  exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ (q_gt x) hn.ne')

theorem lc_right {M : Type} {f : x.G n → M} {V : Set (x.G n)} (hV : V ∈ 𝓝 1) (h : ∀ g : x.G n, ∀ a ∈ V, f (g * a) = f g) :
    IsLocallyConstant f := by
  refine (IsLocallyConstant.iff_eventually_eq f).2 fun g => ?_
  have t : Tendsto (fun y : x.G n => g⁻¹ * y) (𝓝 g) (𝓝 1) := by
    simpa using (continuous_const_mul g⁻¹).tendsto g
  filter_upwards [t hV] with y hy
  rw [← h g _ hy, mul_inv_cancel_left]

open scoped Classical in
def cut (f : Matrix (Fin n) (Fin n) x.K → ℂ) (g : x.G n) : ℂ := if InCentralPeriodShell g then f g.val else 0

theorem sd_lc : IsLocallyConstant (InCentralPeriodShell (x := x) (n := n)) :=
  lc_right (integralGLSubgroup_open.mem_nhds (one_mem _)) fun g a ha => propext (sd_mul (norm_det_integralGLSubgroup ha)).2

theorem cut_lc {f : Matrix (Fin n) (Fin n) x.K → ℂ} (hf : IsLocallyConstant fun g : x.G n => f g.val) :
    IsLocallyConstant (cut f) := by
  classical
  exact (sd_lc.prodMk hf).comp fun p : Prop × ℂ => if p.1 then p.2 else 0

theorem cut_cs {f : Matrix (Fin n) (Fin n) x.K → ℂ} {C : Set (Matrix (Fin n) (Fin n) x.K)} (hn : 0 < n)
    (hC : IsCompact C) (hu : ∀ s ∈ C, IsUnit s.det)
    (h : ∀ g : x.G n, f g.val ≠ 0 → ∃ z : x.Kˣ, (z : x.K) • g.val ∈ C) : HasCompactSupport (cut f) := by
  obtain ⟨B, hB⟩ := (hC.image (f := fun s => ‖s.det‖) continuous_id.matrix_det.norm).bddAbove
  obtain ⟨B', hB'⟩ := (hC.image_of_continuousOn (f := fun s => ‖s.det‖⁻¹)
    (continuous_id.matrix_det.norm.continuousOn.inv₀ fun s hs => norm_ne_zero_iff.2 (hu s hs).ne_zero)).bddAbove
  set r := (x.q : ℝ) ^ (-(n : ℤ)) with hr
  have r0 : 0 < r := zpow_pos (zero_lt_one.trans (q_gt x)) _
  let A : Set x.K := Metric.closedBall 0 (max 1 B') ∩ {a | min 1 (r / max 1 B) ≤ ‖a‖}
  have hA : IsCompact A := (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  let K : Set (Matrix (Fin n) (Fin n) x.K) := (fun p : x.K × Matrix (Fin n) (Fin n) x.K => p.1 • p.2) '' (A ×ˢ C)
  have hK : IsCompact K := (hA.prod hC).image (continuous_fst.smul continuous_snd)
  have hKu : ∀ s ∈ K, IsUnit s.det := by
    rintro _ ⟨⟨a, c⟩, ⟨⟨-, ha⟩, hc⟩, rfl⟩
    rw [det_smul]
    refine IsUnit.mul (IsUnit.pow _ (isUnit_iff_ne_zero.2 (norm_pos_iff.1 (lt_of_lt_of_le ?_ ha)))) (hu c hc)
    exact lt_min one_pos (div_pos r0 (zero_lt_one.trans_le (le_max_left _ _)))
  have he : Topology.IsEmbedding (Units.val : x.G n → Matrix (Fin n) (Fin n) x.K) :=
    Units.isEmbedding_val_mk' (f := fun M => M⁻¹)
      (fun M hM => (continuousAt_matrix_inv M (by
        rw [Ring.inverse_eq_inv']
        exact continuousAt_inv₀ ((Matrix.isUnit_iff_isUnit_det M).1 hM).ne_zero)).continuousWithinAt)
      fun u => (Matrix.coe_units_inv u).symm
  have hT : IsCompact ((Units.val : x.G n → Matrix (Fin n) (Fin n) x.K) ⁻¹' K) := by
    rw [he.isCompact_iff, Set.image_preimage_eq_inter_range, Set.inter_eq_left.2
      (show K ⊆ Set.range (Units.val : x.G n → Matrix (Fin n) (Fin n) x.K) from fun s hs =>
      ⟨((Matrix.isUnit_iff_isUnit_det s).2 (hKu s hs)).unit, IsUnit.unit_spec _⟩)]
    exact hK
  refine HasCompactSupport.intro hT fun g hg => ?_
  by_contra h0
  have hs : InCentralPeriodShell g := by by_contra e; exact h0 (by simp [cut, e])
  obtain ⟨z, hz⟩ := h g (by simpa [cut, hs] using h0)
  have hd : ‖(z : x.K)‖ ^ n * ‖g.val.det‖ = ‖((z : x.K) • g.val).det‖ := by
    rw [det_smul, norm_mul, norm_pow, Fintype.card_fin]
  have z0 : 0 < ‖(z : x.K)‖ := norm_pos_iff.2 z.ne_zero
  have d0 : 0 < ‖g.val.det‖ := r0.trans hs.1
  have c0 : 0 < ‖((z : x.K) • g.val).det‖ := hd ▸ mul_pos (pow_pos z0 _) d0
  refine hg ⟨((z : x.K)⁻¹, _), ⟨⟨?_, ?_⟩, hz⟩, by simp [smul_smul]⟩
  · rw [mem_closedBall_zero_iff, norm_inv]
    rcases le_total 1 ‖(z : x.K)‖ with l | l
    · exact (inv_le_one_of_one_le₀ l).trans (le_max_left _ _)
    · refine le_max_of_le_right (le_trans (inv_anti₀ c0 ?_) (hB' ⟨_, hz, rfl⟩))
      rw [← hd]
      exact (mul_le_of_le_one_right (pow_nonneg z0.le _) hs.2).trans (pow_le_of_le_one z0.le l hn.ne')
  · show min 1 (r / max 1 B) ≤ ‖(z : x.K)⁻¹‖
    rw [norm_inv]
    rcases le_total 1 ‖(z : x.K)‖ with l | l
    · refine (min_le_right _ _).trans ((div_le_iff₀ (zero_lt_one.trans_le (le_max_left _ _))).2 ?_)
      rw [inv_mul_eq_div, le_div_iff₀ z0]
      refine le_trans ?_ ((hB ⟨_, hz, rfl⟩).trans (le_max_right 1 B))
      beta_reduce
      rw [← hd, mul_comm]
      exact mul_le_mul (le_self_pow₀ l hn.ne') hs.1.le r0.le (pow_nonneg z0.le _)
    · exact (min_le_left _ _).trans ((one_le_inv₀ z0).2 l)

theorem swap {H : x.G n → ℂ} (hl : IsLocallyConstant H) (hH : HasCompactSupport H) {A : x.G m → ℂ}
    (hA : LocalHarmonicAnalysis.Ja.HasCompactSupportModN (v := x.v) A) (φ : x.G n → x.G m → ℂ) (hφ : IsLocallyConstant φ) (hc : ∀ g, Continuous (φ g)) :
    ∫ g, H g * AutomorphicRepresentationsGL.intN (v := x.v) (fun h => A h * φ g h) ∂hG x n =
      AutomorphicRepresentationsGL.intN (v := x.v) fun h => A h * ∫ g, H g * φ g h ∂hG x n := by
  obtain ⟨s, r, c, e⟩ := fsum hH φ hl hφ
  rw [e fun η => AutomorphicRepresentationsGL.intN (v := x.v) fun h => A h * η h, ← unipotentQuotientIntegral_sum hA s c _ fun i => hc (r i)]
  refine congrArg AutomorphicRepresentationsGL.intN (funext fun h => congrArg _ ?_)
  exact (e fun η => η h).symm

theorem inv_pi (D : LocalCorrespondence.Ms x) {f : x.G n → ℂ} (hf : Continuous f) :
    ∫ b, f (uM b)⁻¹ ∂(Measure.pi fun _ : ArtinGalois.EllipticWhittakerLocal.QL.Tri n => D.dx) =
      ∫ b, f (uM b) ∂(Measure.pi fun _ : ArtinGalois.EllipticWhittakerLocal.QL.Tri n => D.dx) := by
  have : SecondCountableTopology (GL (Fin n) (Fv x.F x.v)) := glSecondCountable
  have := locallyCompactSpace_closed_subgroup (H := UpperUnipotentGroup n x.v) isClosed_unitriangularGroup
  have := secondCountable_subgroup (UpperUnipotentGroup n x.v)
  let ν := haarAny (UpperUnipotentGroup n x.v)
  have : ν.IsMulRightInvariant := haar_right_uni isClosed_unitriangularGroup (fun u hu => hu) ν
  have : ν.IsInvInvariant := haar_inv_of_right ν
  obtain ⟨c, c0, hc⟩ := nu_eq D ν
  have hm : Continuous fun b : ArtinGalois.EllipticWhittakerLocal.QL.Tri n → x.K => (⟨uM b, uniT_uM b⟩ : UpperUnipotentGroup n x.v) :=
    continuous_unipotentChart.subtype_mk _
  have e : ∀ p : UpperUnipotentGroup n x.v → ℂ, Continuous p →
      ∫ u, p u ∂ν = (c : ℂ) * ∫ b, p ⟨uM b, uniT_uM b⟩ ∂(Measure.pi fun _ : ArtinGalois.EllipticWhittakerLocal.QL.Tri n => D.dx) := fun p hp => by
    rw [hc, integral_smul_nnreal_measure, integral_map hm.measurable.aemeasurable hp.aestronglyMeasurable,
      NNReal.smul_def, Complex.real_smul]
  have h := integral_inv_eq_self (fun u : UpperUnipotentGroup n x.v => f u.1) ν
  rw [e (fun u => f u⁻¹.1) (hf.comp (continuous_subtype_val.comp continuous_inv)),
    e (fun u => f u.1) (hf.comp continuous_subtype_val)] at h
  exact mul_left_cancel₀ (by exact_mod_cast c0) h

theorem unipotentQuotientIntegral_nonneg₂ (D : LocalCorrespondence.Ms x) {f : x.G m → ℂ} (h : ∀ g, ∃ r : ℝ, 0 ≤ r ∧ f g = r) :
    ∃ r : ℝ, 0 ≤ r ∧ LocalCorrespondence.iwasawaIntegral₂ D f = r := by
  have he : ∀ M, ∃ r : ℝ, 0 ≤ r ∧ LocalCorrespondence.ev f M = r := fun M => by
    unfold LocalCorrespondence.ev
    split_ifs with d
    · exact h _
    · exact ⟨0, le_rfl, by simp⟩
  choose R R0 hR using he
  refine ⟨∑' a : Fin m → ℤ, (∏ i, (x.q : ℝ) ^ (((m : ℤ) - 1 - 2 * i.val) * a i)) *
    ∫ k, R (diagonal (fun i => (D.ϖ ^ a i).val) * k.1.val) ∂D.dk m, tsum_nonneg fun a =>
      mul_nonneg (Finset.prod_nonneg fun i _ => zpow_nonneg (Nat.cast_nonneg _) _)
        (integral_nonneg fun k => R0 _), ?_⟩
  rw [LocalCorrespondence.iwasawaIntegral₂, Complex.ofReal_tsum]
  refine tsum_congr fun a => ?_
  simp only [hR, integral_complex_ofReal]
  push_cast
  rfl

theorem sq_nn (z : ℂ) : ∃ r : ℝ, 0 ≤ r ∧ z * conj z = r :=
  ⟨Complex.normSq z, Complex.normSq_nonneg z, Complex.mul_conj z⟩

theorem haar_pos {H : x.G n → ℂ} (hl : IsLocallyConstant H) (hH : HasCompactSupport H) (h1 : H 1 ≠ 0) :
    ∫ g, H g * conj (H g) ∂hG x n ≠ 0 := by
  simp only [Complex.mul_conj, integral_complex_ofReal, ne_eq, Complex.ofReal_eq_zero]
  have hc : Continuous fun g => Complex.normSq (H g) := Complex.continuous_normSq.comp hl.continuous
  exact (hc.integral_pos_of_hasCompactSupport_nonneg_nonzero (hH.comp_left (g := Complex.normSq) (map_zero _))
    (fun g => Complex.normSq_nonneg _) (x := 1) (Complex.normSq_eq_zero.not.2 h1)).ne'

end ArtinGaloisProofs.SupercuspidalFixedPlace
