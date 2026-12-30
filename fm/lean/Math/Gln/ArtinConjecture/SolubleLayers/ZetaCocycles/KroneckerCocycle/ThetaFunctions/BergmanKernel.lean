import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ThetaFunctions.FiniteDimension
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ThetaFunctions.ThetaSeries
noncomputable section
open Matrix Filter Topology Set MeasureTheory Module
open scoped Real ComplexOrder ComplexConjugate
namespace ArtinSoluble.Z.K.Th
variable {J : Type} [Fintype J] {L : Submodule ℤ (J → ℂ)} {H H' H'' : Matrix J J ℂ} {θ θ' f : (J → ℂ) → ℂ} {a b z w : J → ℂ}

theorem integral_comp (A : (J → ℂ) →ₗ[ℂ] J → ℂ) (hA : A.det ≠ 0) (hf : Continuous f) :
    ∫ w, f (A w) = (Complex.normSq A.det : ℂ)⁻¹ * ∫ w, f w := by
  have d : (A.restrictScalars ℝ).det = Complex.normSq A.det := by
    rw [LinearMap.det_restrictScalars, Algebra.norm_complex_apply]
  have := Measure.map_linearMap_addHaar_eq_smul_addHaar volume (f := A.restrictScalars ℝ) (by simpa [d])
  rw [LinearMap.coe_restrictScalars, d] at this
  rw [← integral_map A.continuous_of_finiteDimensional.aemeasurable hf.aestronglyMeasurable, this, integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _), abs_inv, abs_of_nonneg (Complex.normSq_nonneg _)]
  simp

open scoped MatrixOrder in
theorem integral_gauss [DecidableEq J] (h : H.PosDef) : ∫ w, Complex.exp (-(π * herm H w w)) = H.det⁻¹ := by
  have h0 := h.det_pos.ne'
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_mul_star_self.1 h.posSemidef.nonneg
  have e : H = pullbackHermitianForm Bᵀ 1 := by rw [pullbackHermitianForm, transpose_transpose, mul_one]; exact hB
  have d : H.det = Complex.normSq B.det := by
    rw [hB, det_mul, star_eq_conjTranspose, det_conjTranspose]; exact Complex.mul_conj _
  have := integral_comp (f := fun w => Complex.exp (-(π * herm 1 w w))) (toLin' Bᵀ) (by simpa [d] using h0) (by fun_prop)
  simp only [toLin'_apply, ← herm_pullbackHermitianForm, ← e, LinearMap.det_toLin', det_transpose, ← d] at this
  have e1 (w : J → ℂ) : Complex.exp (-(π * herm 1 w w)) = ∏ j, Complex.exp (-π * (‖w j‖ : ℂ) ^ 2) := by
    simp [← Complex.exp_sum, herm, dotProduct, Complex.mul_conj', Finset.mul_sum]
  simp only [this, e1]
  rw [integral_fintype_prod_volume_eq_pow fun x : ℂ => Complex.exp (-π * (‖x‖ : ℂ) ^ 2),
    GaussianFourier.integral_cexp_neg_mul_sq_norm (by simp [Real.pi_pos])]
  simp

theorem posDef_half (h : H.PosDef) : ((2⁻¹ : ℂ) • H).PosDef := h.smul (by simp)

theorem integrable_gauss (h : H.PosDef) : Integrable fun w => Complex.exp (-(π * herm H w w / 2)) := by
  classical
  refine .of_integral_ne_zero (ne_of_eq_of_ne ?_ (inv_ne_zero (posDef_half h).det_pos.ne'))
  rw [← integral_gauss (posDef_half h)]; simp only [herm_smul]; congr! 3; ring

theorem mean_value [DecidableEq J] (h : H.PosDef) (hf : Differentiable ℂ f) {M : ℝ} (hM : ∀ w, ‖normalisedValue H f w‖ ≤ M) :
    ∫ w, normalisedValue H f w * Complex.exp (-(π * herm H w w / 2)) = H.det⁻¹ * f 0 := by
  have hc := hf.continuous
  have u (t : ℝ) (w : J → ℂ) : herm H (circleMap 0 1 t • w) (circleMap 0 1 t • w) = herm H w w := by
    rw [herm_smul_left, herm_smul_right, ← mul_assoc, Complex.star_def, Complex.mul_conj']; simp
  have := integral_integral_swap (μ := volume.restrict (Ioc 0 (2 * π))) (ν := volume)
    (f := fun (t : ℝ) (w : J → ℂ) => normalisedValue H f (circleMap 0 1 t • w) * Complex.exp (-(π * herm H w w / 2)))
    (((integrable_gauss h).comp_snd _).bdd_mul (c := M) (Continuous.aestronglyMeasurable (by unfold normalisedValue; fun_prop))
      (.of_forall fun _ => hM _))
  have e1 (t : ℝ) : ∫ w, normalisedValue H f (circleMap 0 1 t • w) * Complex.exp (-(π * herm H w w / 2)) =
      ∫ w, normalisedValue H f w * Complex.exp (-(π * herm H w w / 2)) := by
    have := integral_comp (f := fun w => normalisedValue H f w * Complex.exp (-(π * herm H w w / 2))) (circleMap 0 1 t • .id)
      (by simp) (by unfold normalisedValue; fun_prop)
    simp only [LinearMap.smul_apply, LinearMap.id_apply, u] at this
    rw [this]; simp [Complex.normSq_eq_norm_sq]
  have e2 (w : J → ℂ) : ∫ t in Ioc 0 (2 * π), normalisedValue H f (circleMap 0 1 t • w) * Complex.exp (-(π * herm H w w / 2)) =
      (2 * π) • (Complex.exp (-(π * herm H w w)) * f 0) := by
    have := DiffContOnCl.circleAverage (f := fun s : ℂ => f (s • w)) (c := 0) (R := 1) (Differentiable.diffContOnCl (by fun_prop))
    rw [Real.circleAverage, inv_smul_eq_iff₀ (by positivity), intervalIntegral.integral_of_le (by positivity)] at this
    simp only [normalisedValue, u]
    rw [integral_mul_const, integral_const_mul, this, zero_smul, mul_right_comm, ← Complex.exp_add, mul_smul_comm]
    congr 3; ring
  simp only [e1, e2] at this
  rw [integral_smul, integral_mul_const (f 0), integral_gauss h, setIntegral_const,
    Real.volume_real_Ioc_of_le (by positivity), sub_zero] at this
  exact smul_right_injective ℂ (by positivity) this

theorem theta_reproducing_formula [DecidableEq J] (h : IsPol L H) (hθ : θ ∈ theta L H) (z : J → ℂ) :
    (Integrable fun w => Complex.exp (π * herm H z w - π * herm H w w) * θ w) ∧
      ∫ w, Complex.exp (π * herm H z w - π * herm H w w) * θ w = H.det⁻¹ * θ z := by
  obtain ⟨x, hx⟩ := exists_max_norm_normalizedValue h hθ
  have hM (w) : ‖normalisedValue H (shift H z θ) w‖ ≤ ‖normalisedValue H θ x‖ := by rw [norm_normalisedValue_shift h.pos.1]; exact hx _
  have hc := (diff_shift hθ z).continuous
  let g (w) := normalisedValue H (shift H z θ) w * Complex.exp (-(π * herm H w w / 2))
  have hi : Integrable g :=
    (integrable_gauss h.pos).bdd_mul (Continuous.aestronglyMeasurable (by unfold normalisedValue; fun_prop)) (.of_forall hM)
  have e (w) : Complex.exp (π * herm H z w - π * herm H w w) * θ w = Complex.exp (π * herm H z z / 2) * g (w + -z) := by
    simp only [g, normalisedValue, shift_apply, neg_add_cancel_right, ← mul_assoc, mul_right_comm _ (θ w), ← Complex.exp_add,
      herm_add_left, herm_add_right, herm_neg_left, herm_neg_right]
    congr 2; ring
  simp only [e]
  refine ⟨(hi.comp_add_right _).const_mul _, ?_⟩
  rw [integral_const_mul, integral_add_right_eq_self g, mean_value h.pos (diff_shift hθ z) hM, ← normalizedValue_eq_shift_zero,
    mul_left_comm, ← eq_exp_mul_normalizedValue]

theorem herm_ge (h : H.PosDef) : ∃ δ > 0, ∀ z, δ * ‖z‖ ^ 2 ≤ (herm H z z).re := by
  obtain ⟨δ, hδ, hb⟩ := (isCompact_sphere (0 : J → ℂ) 1).exists_forall_le' (f := fun z => (herm H z z).re) (a := 0)
    (Continuous.continuousOn (by fun_prop)) fun z hz => herm_pos h (by rintro rfl; simp at hz)
  refine ⟨δ, hδ, fun z => ?_⟩
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have := hb (((‖z‖⁻¹ : ℝ) : ℂ) • z) (by simp [norm_smul, hz])
  simp only [herm_smul_left, herm_smul_right, Complex.star_def, Complex.conj_ofReal, Complex.re_ofReal_mul] at this
  rw [← le_div_iff₀ (by positivity)]; exact this.trans_eq (by ring)

theorem exists_norm_hermitianFormLeftLinear_le (H : Matrix J J ℂ) : ∃ C : ℝ, ∀ w, ‖hermitianFormLeftLinear H w‖ ≤ C * ‖w‖ := by
  let l : (J → ℂ) →ₗ[ℝ] (J → ℂ) →L[ℂ] ℂ := ⟨⟨hermitianFormLeftLinear H, fun _ _ => by ext; simp⟩, fun c w => by
    ext z; show herm H z ((c : ℂ) • w) = c * herm H z w
    rw [herm_smul_right]; simp⟩
  exact ⟨_, l.toContinuousLinearMap.le_opNorm⟩

def term (H : Matrix J J ℂ) (w a : J → ℂ) : (J → ℂ) → ℂ := shift H a fun z => Complex.exp (π * herm H z w)

theorem term_eq : term H w a z =
    Complex.exp (π * (herm H z w + herm H a w - herm H z a - herm H a a / 2)) := by
  simp only [term, shift_apply, ← Complex.exp_add, herm_add_left]; congr 1; ring

theorem term_eq' (z : J → ℂ) : term H w a z = term H w a 0 * Complex.exp (((π : ℂ) • hermitianFormLeftLinear H (w + -a)) z) := by
  simp only [term_eq, ← Complex.exp_add]; congr 1; simp; ring

theorem summable_major (h : IsPol L H) (w : J → ℂ) (R : ℝ) (hR : 0 ≤ R) :
    Summable fun a : L => ‖term H w a 0‖ * Real.exp (‖(π : ℂ) • hermitianFormLeftLinear H (w + -a)‖ * R) := by
  have := h.lat.discrete
  obtain ⟨δ, hδ, hb⟩ := herm_ge h.pos
  obtain ⟨C, hC⟩ := exists_norm_hermitianFormLeftLinear_le H
  refine .of_nonneg_of_le (fun _ => by positivity) (fun a => ?_)
    ((summable_gauss L (δ := π * δ / 2) (by positivity) (π * (‖hermitianFormLeftLinear H w‖ + C * R))).mul_left (Real.exp (π * ‖hermitianFormLeftLinear H w‖ * R)))
  have h1 : (herm H a w).re ≤ _ := (Complex.re_le_norm _).trans ((hermitianFormLeftLinear H w).le_opNorm a)
  have h2 : ‖hermitianFormLeftLinear H (w + -a)‖ ≤ ‖hermitianFormLeftLinear H w‖ + C * ‖a.1‖ := by
    rw [show hermitianFormLeftLinear H (w + -a) = hermitianFormLeftLinear H w - hermitianFormLeftLinear H a by ext; simp [sub_eq_add_neg]]
    exact norm_sub_le_of_le le_rfl (hC a)
  rw [term_eq, Complex.norm_exp, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, norm_smul, Complex.re_ofReal_mul,
    Complex.norm_of_nonneg Real.pi_pos.le, ← Submodule.norm_coe]
  simp only [herm_zero_left, zero_add, sub_zero, Complex.sub_re, Complex.div_ofNat_re]
  linear_combination π * h1 + π * R * h2 + π / 2 * hb a

def thetaPoincareSeries (L : Submodule ℤ (J → ℂ)) (H : Matrix J J ℂ) (w z : J → ℂ) : ℂ := ∑' a : L, term H w a z

theorem poincareSeries_mem_theta (h : IsPol L H) (w : J → ℂ) : thetaPoincareSeries L H w ∈ theta L H := by
  refine ⟨fun z => ?_, fun b hb => funext fun z => ?_⟩
  · exact (analyticAt_tsum_exp _ _ (summable_major h w) z).congr (.of_forall fun z => tsum_congr fun a => (term_eq' z).symm)
  · rw [shift_apply, thetaPoincareSeries, thetaPoincareSeries, ← tsum_mul_left, eq_comm, ← (Equiv.addLeft (⟨b, hb⟩ : L)).tsum_eq]
    refine tsum_congr fun a => ?_
    rw [← shift_apply, term, term, shift_shift h.pos.1, h.phase_eq_one hb a.2, one_smul]; rfl

theorem poincareSeries_conj_symm (h : IsPol L H) (w z : J → ℂ) : thetaPoincareSeries L H w z = conj (thetaPoincareSeries L H z w) := by
  have e (a b) : conj (herm H a b) = herm H b a := (herm_swap h.pos.1 a b).symm
  rw [thetaPoincareSeries, thetaPoincareSeries, Complex.conj_tsum, ← (Equiv.neg L).tsum_eq]
  refine tsum_congr fun a => ?_
  simp only [term_eq, ← Complex.exp_conj, map_mul, Complex.conj_ofReal]; congr 2; simp [e, map_ofNat]; ring

variable {F : Set (J → ℂ)}

theorem integral_poincareSeries_mul_theta [DecidableEq J] (h : IsPol L H) (hF : IsAddFundamentalDomain L.toAddSubgroup F) (hθ : θ ∈ theta L H)
    (z : J → ℂ) : ∫ w in F, Complex.exp (-(π * herm H w w)) * thetaPoincareSeries L H w z * θ w = H.det⁻¹ * θ z := by
  have := h.lat.discrete; have : IsZLattice ℝ L := ⟨h.lat.span⟩
  have : Countable L.toAddSubgroup := inferInstanceAs (Countable L)
  obtain ⟨hi, e⟩ := theta_reproducing_formula h hθ z
  rw [← e, hF.integral_eq_tsum' _ hi, ← integral_tsum]
  · refine integral_congr_ae (.of_forall fun w => ?_)
    dsimp only
    rw [thetaPoincareSeries, ← tsum_mul_left, ← tsum_mul_right]
    refine tsum_congr fun a => ?_
    show _ = Complex.exp (π * herm H z (-a.1 + w) - π * herm H (-a.1 + w) (-a.1 + w)) * θ (-a.1 + w)
    rw [add_comm _ w, theta_add_period hθ (neg_mem a.2)]
    simp only [term_eq, ← mul_assoc, ← Complex.exp_add, herm_add_left, herm_add_right, herm_neg_left, herm_neg_right]
    congr 2; ring
  · exact fun a => (hi.comp_add_left (-a.1)).1.restrict
  · exact (hF.lintegral_eq_tsum' fun w => ‖Complex.exp (π * herm H z w - π * herm H w w) * θ w‖ₑ).symm.trans_ne hi.2.ne

theorem integral_heisenbergCommutator_eq_zero (h : IsPol L H) (hF : IsAddFundamentalDomain L.toAddSubgroup F) (hL : a ∈ L) (ha : a ≠ 0) :
    ∫ w in F, heisenbergCommutator H w a = 0 := by
  have := h.lat.discrete; have : IsZLattice ℝ L := ⟨h.lat.span⟩
  have : Countable L.toAddSubgroup := inferInstanceAs (Countable L)
  obtain ⟨v, hv⟩ : ∃ v, heisenbergCommutator H v a = -1 := by
    have : herm H a a ≠ 0 := fun e => by simpa [e] using herm_pos h.pos ha
    refine ⟨(-Complex.I / 2 / herm H a a) • a, ?_⟩
    rw [heisenbergCommutator, herm_smul_left, div_mul_cancel₀ _ this, ← Complex.exp_pi_mul_I]; congr 1; simp; ring
  have e := hF.setIntegral_eq (hF.vadd_of_comm v) (f := fun w => heisenbergCommutator H w a) fun b w => by
    obtain ⟨m, e⟩ := h.even _ b.2 a hL
    show heisenbergCommutator H (b.1 + w) a = _
    rw [heisenbergCommutator_add_left, heisenbergCommutator_eq_one_iff.2 ⟨2 * m, by simpa⟩, one_mul]
  have e' := e.trans ((measurePreserving_add_left volume v).setIntegral_image_emb (measurableEmbedding_addLeft v) _ F)
  simp only [heisenbergCommutator_add_left, hv, integral_const_mul] at e'
  linear_combination e' / 2

theorem finrank_eq [DecidableEq J] (h : IsPol L H) : (finrank ℂ (theta L H) : ℂ) = H.det * ZLattice.covolume L := by
  have := h.lat.discrete; have : IsZLattice ℝ L := ⟨h.lat.span⟩
  obtain ⟨F, hF, hB⟩ : ∃ F : Set (J → ℂ), IsAddFundamentalDomain L F ∧ Bornology.IsBounded F :=
    ⟨_, ZLattice.isAddFundamentalDomain (Free.chooseBasis ℤ L) volume, ZSpan.fundamentalDomain_isBounded _⟩
  have hI {g : (J → ℂ) → ℂ} (hg : Continuous g) : Integrable g (volume.restrict F) :=
    (hg.continuousOn.integrableOn_compact hB.isCompact_closure).mono_set subset_closure
  obtain ⟨x, b, hb, hd, hs⟩ := tensor h dense_univ
  rw [← inv_mul_eq_iff_eq_mul₀ h.pos.det_pos.ne', ZLattice.covolume_eq_measure_fundamentalDomain L volume hF]
  calc _ = ∑ i, H.det⁻¹ * normalisedValue H (b i) (x i) := by simp [hd, mul_comm]
    _ = ∑ i, ∫ w in F, Complex.exp (-(π * herm H w w)) * (normalisedValue H (thetaPoincareSeries L H w) (x i) * b i w) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [normalisedValue, mul_left_comm, ← integral_poincareSeries_mul_theta h hF (hb i).2, ← integral_const_mul]
      congr! 2; rw [normalisedValue]; ring
    _ = ∫ w in F, Complex.exp (-(π * herm H w w)) * thetaPoincareSeries L H w w := by
      rw [← integral_finsetSum]
      · congr! 2 with w
        conv_rhs => rw [hs _ (poincareSeries_mem_theta h w)]
        simp [Finset.mul_sum]
      · refine fun i _ => hI ?_
        have := (diff (hb i).2).continuous; have := (diff (poincareSeries_mem_theta h (x i))).continuous
        simp only [normalisedValue, poincareSeries_conj_symm h _ (x i)]; fun_prop
    _ = ∫ w in F, ∑' a : L, term H 0 a 0 * heisenbergCommutator H w a := by
      congr! 2 with w
      rw [thetaPoincareSeries, ← tsum_mul_left]
      refine tsum_congr fun a => ?_
      simp only [term_eq, heisenbergCommutator_eq_exp h.pos.1, ← Complex.exp_add, herm_zero_left, herm_zero_right]; congr 1; ring
    _ = _ := by
      rw [← integral_tsum_of_summable_integral_norm, tsum_eq_single 0]
      · simp [term_eq, heisenbergCommutator]
      · intro a ha; rw [integral_const_mul, integral_heisenbergCommutator_eq_zero h hF a.2 (by simpa), mul_zero]
      · exact fun a => hI (by unfold heisenbergCommutator; fun_prop)
      · simp only [norm_mul, norm_heisenbergCommutator, mul_one, integral_const, smul_eq_mul]
        exact .mul_left _ (.of_nonneg_of_le (fun _ => norm_nonneg _) (by simp) (summable_major h 0 0 le_rfl))

theorem ne_bot (h : IsPol L H) : theta L H ≠ ⊥ := fun e => by
  classical
  have := h.lat.discrete; have : IsZLattice ℝ L := ⟨h.lat.span⟩
  have := finrank_eq h
  rw [e] at this
  simp [h.pos.det_pos.ne', ZLattice.covolume_ne_zero L volume] at this

theorem finrank_smul (h : IsPol L H) {m : ℕ} (hm : m ≠ 0) :
    finrank ℂ (theta L (m • H)) = m ^ Fintype.card J * finrank ℂ (theta L H) := by
  classical
  rw [← Nat.cast_inj (R := ℂ), Nat.cast_mul, finrank_eq h, finrank_eq (h.nsmul hm), ← Nat.cast_smul_eq_nsmul ℂ, det_smul,
    Nat.cast_pow, mul_assoc]

end ArtinSoluble.Z.K.Th
