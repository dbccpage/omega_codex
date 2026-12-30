import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaSeries.Holomorphy

open Complex Matrix Filter Topology
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

lemma expTwoPiI_add_eq_mul (a b : ℝ) : ee (a + b) = ee a * ee b := by
  unfold ee; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma expTwoPiI_intCast_eq_one (k : ℤ) : ee (k : ℝ) = 1 := by
  unfold ee
  rw [show (2 * (Real.pi : ℂ) * I * (((k : ℝ) : ℂ))) = (k : ℂ) * (2 * Real.pi * I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I k

lemma expTwoPiI_zero_eq_one : ee 0 = 1 := by unfold ee; simp

lemma norm_expTwoPiI_real (t : ℝ) : ‖ee t‖ = 1 := by
  unfold ee
  rw [show (2 * (Real.pi : ℂ) * I * (t : ℂ)) = ((2 * Real.pi * t : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma neg_one_zpow_eq_exp_half (e : ℤ) : (-1 : ℂ) ^ e = ee ((e : ℝ) / 2) := by
  unfold ee
  rw [show (2 * (Real.pi : ℂ) * I * (((e : ℝ) / 2 : ℝ) : ℂ)) = (e : ℂ) * (Real.pi * I) by push_cast; ring]
  rw [Complex.exp_int_mul, Complex.exp_pi_mul_I]

lemma theta_translate_smul (b : Fin (g + g) → ℝ) (c : ℂ) (F : (Fin (g + g) → ℝ) → ℂ) :
    tr b (c • F) = c • tr b F := by
  funext x; simp only [tr, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul]; ring

lemma symplecticForm_eq_neg_swap (a b : Fin (g + g) → ℝ) : RealAlternatingForm a b = - RealAlternatingForm b a := by
  rw [realSymplecticForm_eq_dotProduct_sub, realSymplecticForm_eq_dotProduct_sub, dotProduct_comm (fs a), dotProduct_comm (sn a)]; ring

lemma symplecticForm_intCast_div (u w : Fin (g + g) → ℤ) (A B : ℝ) :
    RealAlternatingForm (fun i => (u i : ℝ) / A) (fun i => (w i : ℝ) / B) =
      ((fs u ⬝ᵥ sn w - sn u ⬝ᵥ fs w : ℤ) : ℝ) / (A * B) := by
  rw [realSymplecticForm_eq_dotProduct_sub]; simp only [fs, sn, dotProduct]; push_cast
  rw [sub_div, Finset.sum_div, Finset.sum_div]
  congr 1 <;> (apply Finset.sum_congr rfl; intro i _; ring)

lemma exists_expTwoPiI_div_thirtyTwo_eq (K : ℤ) : ∃ j : Fin 32, ee ((K : ℝ) / 32) = ee (((j : ℕ) : ℝ) / 32) := by
  have h0 : 0 ≤ K % 32 := Int.emod_nonneg _ (by norm_num)
  have h1 : K % 32 < 32 := Int.emod_lt_of_pos _ (by norm_num)
  refine ⟨⟨(K % 32).toNat, by omega⟩, ?_⟩
  have h2 : (((K % 32).toNat : ℕ) : ℤ) = K % 32 := Int.toNat_of_nonneg h0
  have h3 : (((K % 32).toNat : ℕ) : ℝ) = ((K % 32 : ℤ) : ℝ) := by exact_mod_cast h2
  have h4 : K % 32 + 32 * (K / 32) = K := Int.emod_add_mul_ediv K 32
  simp only [Fin.val_mk]
  rw [h3]
  have h5 : (K : ℝ) / 32 = ((K % 32 : ℤ) : ℝ) / 32 + ((K / 32 : ℤ) : ℝ) := by
    have : (K : ℝ) = ((K % 32 : ℤ) : ℝ) + 32 * ((K / 32 : ℤ) : ℝ) := by exact_mod_cast h4.symm
    rw [this]; ring
  rw [h5, expTwoPiI_add_eq_mul, expTwoPiI_intCast_eq_one, mul_one]

lemma quasiperiodic_thetaCoordinate (hF : Facts g) {Ω : Mat ℂ g} (h : Sieg Ω) : AuxiliaryFunctionProperty (X0 Ω) := by
  intro β l
  show tr (zr (8 • l)) (tr (ch β) (thetaConstantWithChar Ω)) = tr (ch β) (thetaConstantWithChar Ω)
  have heven : Even (fs (8 • l) ⬝ᵥ sn (8 • l)) := by
    have e1 : fs (8 • l) = 8 • fs l := rfl
    have e2 : sn (8 • l) = 8 • sn l := rfl
    rw [e1, e2, smul_dotProduct, dotProduct_smul]
    exact ⟨32 * (fs l ⬝ᵥ sn l), by simp only [nsmul_eq_mul]; push_cast; ring⟩
  have hp : tr (zr (8 • l)) (thetaConstantWithChar Ω) = thetaConstantWithChar Ω := by
    rw [hF.per Ω h, Even.neg_one_zpow heven, one_smul]
  have h1 := tr_tr (zr (8 • l)) (ch β) (thetaConstantWithChar Ω)
  have h2 := tr_tr (ch β) (zr (8 • l)) (thetaConstantWithChar Ω)
  rw [hp] at h2
  rw [h1, add_comm (zr (8 • l)) (ch β)]
  conv_rhs => rw [h2]
  congr 1
  have key : RealAlternatingForm (ch β) (zr (8 • l)) = ((2 * (fs (fun i => ((β i : ℕ) : ℤ)) ⬝ᵥ sn l) -
      2 * (sn (fun i => ((β i : ℕ) : ℤ)) ⬝ᵥ fs l) : ℤ) : ℝ) := by
    rw [realSymplecticForm_eq_dotProduct_sub]; simp only [fs, sn, ch, zr, dotProduct, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul]; push_cast
    rw [Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> (apply Finset.sum_congr rfl; intro i _; ring)
  rw [show RealAlternatingForm (ch β) (zr (8 • l)) / 2 = RealAlternatingForm (zr (8 • l)) (ch β) / 2 + RealAlternatingForm (ch β) (zr (8 • l)) by
    rw [symplecticForm_eq_neg_swap (zr (8 • l)) (ch β)]; ring]
  rw [expTwoPiI_add_eq_mul, key, expTwoPiI_intCast_eq_one, mul_one]

noncomputable def characteristicNormSqSum (v : CharacteristicVector₂ (g + g) → ℂ) : ℝ := ∑ β, ‖v β‖ ^ 2
noncomputable def characteristicInnerProduct (v w : CharacteristicVector₂ (g + g) → ℂ) : ℂ := ∑ β, (starRingEnd ℂ) (v β) * w β
noncomputable def thetaCoordinateVector (Ω : Mat ℂ g) (x : Fin (g + g) → ℝ) : CharacteristicVector₂ (g + g) → ℂ := fun β => X0 Ω β x

lemma continuous_characteristicNormSqSum : Continuous (characteristicNormSqSum (g := g)) := by
  unfold characteristicNormSqSum; fun_prop

lemma continuous_characteristicInnerProduct : Continuous (fun q : (CharacteristicVector₂ (g + g) → ℂ) × (CharacteristicVector₂ (g + g) → ℂ) => characteristicInnerProduct q.1 q.2) := by
  unfold characteristicInnerProduct
  exact continuous_finsetSum _ fun β _ =>
    (Complex.continuous_conj.comp ((continuous_apply β).comp continuous_fst)).mul
      ((continuous_apply β).comp continuous_snd)

lemma continuousAt_thetaCoordinate {Ω₀ : Mat ℂ g} {H : ℝ} (hH : 0 ≤ H) (hr : Reg H Ω₀) (β : CharacteristicVector₂ (g + g))
    (x₀ : Fin (g + g) → ℝ) :
    ContinuousAt (fun q : Mat ℂ g × (Fin (g + g) → ℝ) => X0 q.1 β q.2) (Ω₀, x₀) := by
  have h1 : ContinuousAt (fun q : Mat ℂ g × (Fin (g + g) → ℝ) => thetaConstantWithChar q.1 (q.2 + ch β)) (Ω₀, x₀) := by
    have hv := thetaSeries_continuousAt hH hr (x₀ + ch β)
    have hf : ContinuousAt (fun q : Mat ℂ g × (Fin (g + g) → ℝ) => (q.1, q.2 + ch β)) (Ω₀, x₀) := by
      fun_prop
    have := hv.comp_of_eq hf rfl
    exact this
  have h3 : Continuous (fun y : Fin (g + g) → ℝ => RealAlternatingForm (ch β) y) := by
    unfold RealAlternatingForm; simp only [dotProduct, mulVec]; fun_prop
  have h2 : Continuous (fun q : Mat ℂ g × (Fin (g + g) → ℝ) => ee (RealAlternatingForm (ch β) q.2 / 2)) := by
    unfold ee
    exact Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp ((h3.comp continuous_snd).div_const 2)))
  exact h2.continuousAt.mul h1

lemma uniformity_of_continuousAt_prod {Z Y : Type*} [TopologicalSpace Z] [TopologicalSpace Y] {z₀ : Z} {K : Set Y}
    (hK : IsCompact K) {F : Z → Y → ℝ}
    (hc : ∀ y ∈ K, ContinuousAt (fun q : Z × Y => F q.1 q.2) (z₀, y)) (hp : ∀ y ∈ K, 0 < F z₀ y) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ z in 𝓝 z₀, ∀ y ∈ K, c < F z y := by
  rcases K.eq_empty_or_nonempty with hE | hne
  · exact ⟨1, one_pos, Eventually.of_forall fun z y hy => by simp [hE] at hy⟩
  · have hco : ContinuousOn (fun y => F z₀ y) K := fun y hy =>
      ((hc y hy).comp (f := fun y => (z₀, y)) (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
    obtain ⟨y₀, hy₀, hmin⟩ := hK.exists_isMinOn hne hco
    have h0 := hp y₀ hy₀
    refine ⟨F z₀ y₀ / 2, by linarith, ?_⟩
    apply hK.eventually_forall_of_forall_eventually
    intro y hy
    have hle : F z₀ y₀ ≤ F z₀ y := hmin hy
    have : F z₀ y₀ / 2 < F z₀ y := by linarith
    exact continuousAt_const.eventually_lt (hc y hy) this

lemma exists_radius_of_eventually_matrix_pair {P : Mat ℂ g → Mat ℂ g → Prop} {Ω₀ : Mat ℂ g}
    (h : ∀ᶠ z in 𝓝 ((Ω₀, Ω₀) : Mat ℂ g × Mat ℂ g), P z.1 z.2) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ Ω Ω', nm (Ω - Ω₀) ≤ ε → nm (Ω' - Ω₀) ≤ ε → P Ω Ω' := by
  letI : NormedAddCommGroup (Mat ℂ g) := Matrix.normedAddCommGroup
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨ε / 2, by linarith, fun Ω Ω' h1 h2 => @hb (Ω, Ω') ?_⟩
  have k : ∀ M : Mat ℂ g, dist M Ω₀ ≤ nm (M - Ω₀) := by
    intro M; rw [dist_eq_norm]
    exact (Matrix.norm_le_iff (matrixNorm_nonneg₅ _)).2 (fun i j => norm_entry_le_matrixNorm₂ _ i j)
  rw [Prod.dist_eq]
  exact lt_of_le_of_lt (max_le ((k Ω).trans h1) ((k Ω').trans h2)) (by linarith)

lemma intCast_eight_smul_apply (a : Fin (g + g) → ℤ) (i : Fin (g + g)) : zr (8 • a) i = 8 * (a i : ℝ) := by
  show (((8 • a i : ℤ)) : ℝ) = 8 * (a i : ℝ)
  rw [nsmul_eq_mul]; push_cast; ring

lemma exists_eight_translate_mem_cube (x : Fin (g + g) → ℝ) :
    ∃ a : Fin (g + g) → ℤ, x + zr (8 • a) ∈ Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 8) := by
  refine ⟨fun i => -⌊x i / 8⌋, fun i _ => ?_⟩
  simp only [Set.mem_Icc, Pi.add_apply, intCast_eight_smul_apply]
  push_cast
  have h1 := Int.floor_le (x i / 8)
  have h2 := Int.lt_floor_add_one (x i / 8)
  constructor <;> linarith

lemma theta_coordinates_shift_unimodular (hF : Facts g) {Ω : Mat ℂ g} (h : Sieg Ω) (x : Fin (g + g) → ℝ)
    (a : Fin (g + g) → ℤ) : ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ β, X0 Ω β x = u * X0 Ω β (x + zr (8 • a)) := by
  refine ⟨ee (RealAlternatingForm (zr (8 • a)) x / 2), norm_expTwoPiI_real _, fun β => ?_⟩
  have := congrFun (quasiperiodic_thetaCoordinate hF h β a) x
  rw [← this]; rfl

lemma theta_normSq_sum_eq_of_unimodular {Ω : Mat ℂ g} {x y : Fin (g + g) → ℝ} {u : ℂ} (hu : ‖u‖ = 1)
    (hf : ∀ β, X0 Ω β x = u * X0 Ω β y) : ∑ β, ‖X0 Ω β x‖ ^ 2 = ∑ β, ‖X0 Ω β y‖ ^ 2 := by
  simp only [hf, norm_mul, hu, one_mul]

lemma theta_inner_norm_eq_of_unimodular {Ω Ω' : Mat ℂ g} {x y x' y' : Fin (g + g) → ℝ} {u v : ℂ} (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) (hf : ∀ β, X0 Ω β x = u * X0 Ω β y) (hk : ∀ β, X0 Ω' β x' = v * X0 Ω' β y') :
    ‖∑ β, (starRingEnd ℂ) (X0 Ω β x) * X0 Ω' β x'‖ = ‖∑ β, (starRingEnd ℂ) (X0 Ω β y) * X0 Ω' β y'‖ := by
  have : ∑ β, (starRingEnd ℂ) (X0 Ω β x) * X0 Ω' β x' =
      ((starRingEnd ℂ) u * v) * ∑ β, (starRingEnd ℂ) (X0 Ω β y) * X0 Ω' β y' := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro β _
    rw [hf, hk, map_mul]; ring
  rw [this, norm_mul, norm_mul, Complex.norm_conj, hu, hv, one_mul, one_mul]

lemma strict_cauchy_schwarz_sum {ι : Type*} [Fintype ι] (a b : ι → ℂ) (ha : a ≠ 0) (hne : ∀ r : ℂ, b ≠ r • a) :
    ‖∑ i, (starRingEnd ℂ) (a i) * b i‖ ^ 2 < (∑ i, ‖a i‖ ^ 2) * ∑ i, ‖b i‖ ^ 2 := by
  have hin : inner ℂ (WithLp.toLp 2 a : EuclideanSpace ℂ ι) (WithLp.toLp 2 b) =
      ∑ i, (starRingEnd ℂ) (a i) * b i := by
    rw [EuclideanSpace.inner_toLp_toLp]; simp [dotProduct, mul_comm]
  have hx : ‖(WithLp.toLp 2 a : EuclideanSpace ℂ ι)‖ ^ 2 = ∑ i, ‖a i‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
  have hy : ‖(WithLp.toLp 2 b : EuclideanSpace ℂ ι)‖ ^ 2 = ∑ i, ‖b i‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
  have hx0 : (WithLp.toLp 2 a : EuclideanSpace ℂ ι) ≠ 0 := by
    intro h0; apply ha; have := congrArg WithLp.ofLp h0; simpa using this
  have hy0 : (WithLp.toLp 2 b : EuclideanSpace ℂ ι) ≠ 0 := by
    intro h0; apply hne 0; have := congrArg WithLp.ofLp h0; simp at this; simp [this]
  have hle := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 a : EuclideanSpace ℂ ι) (WithLp.toLp 2 b)
  have hne' : ‖inner ℂ (WithLp.toLp 2 a : EuclideanSpace ℂ ι) (WithLp.toLp 2 b)‖ ≠
      ‖(WithLp.toLp 2 a : EuclideanSpace ℂ ι)‖ * ‖(WithLp.toLp 2 b : EuclideanSpace ℂ ι)‖ := by
    intro h1
    obtain ⟨r, -, hr⟩ := (norm_inner_eq_norm_iff hx0 hy0).1 h1
    apply hne r
    have := congrArg WithLp.ofLp hr; simpa using this
  have hlt := lt_of_le_of_ne hle hne'
  rw [← hin, ← hx, ← hy, ← mul_pow]
  exact pow_lt_pow_left₀ hlt (norm_nonneg _) two_ne_zero

lemma thetaCoordinateVector_normSq_pos (hF : Facts g) {Ω : Mat ℂ g} (h : Sieg Ω) (y : Fin (g + g) → ℝ) :
    0 < characteristicNormSqSum (thetaCoordinateVector Ω y) := by
  obtain ⟨β, hβ⟩ := hF.nz Ω h y
  have hne : thetaCoordinateVector Ω y β ≠ 0 := by
    show ee (RealAlternatingForm (ch β) y / 2) * thetaConstantWithChar Ω (y + ch β) ≠ 0
    exact mul_ne_zero (by unfold ee; exact Complex.exp_ne_zero _) hβ
  unfold characteristicNormSqSum
  exact Finset.sum_pos' (fun _ _ => by positivity) ⟨β, Finset.mem_univ _, pow_pos (norm_pos_iff.2 hne) 2⟩

lemma theta_strict_cauchy_schwarz (hF : Facts g) {Ω : Mat ℂ g} (h : Sieg Ω) (y e : Fin (g + g) → ℝ)
    (he : ¬ ∃ l, e = zr l) :
    ‖characteristicInnerProduct (thetaCoordinateVector Ω y) (thetaCoordinateVector Ω (y + e))‖ ^ 2 <
      characteristicNormSqSum (thetaCoordinateVector Ω y) * characteristicNormSqSum (thetaCoordinateVector Ω (y + e)) := by
  apply strict_cauchy_schwarz_sum
  · intro h0; have := thetaCoordinateVector_normSq_pos hF h y; rw [h0] at this; simp [characteristicNormSqSum] at this
  · intro r hr
    obtain ⟨l, hl⟩ := hF.inj Ω h (y + e) y r (fun β => congrFun hr β)
    exact he ⟨l, by rw [← hl, add_sub_cancel_left]⟩

end MumfordTateTateForms
