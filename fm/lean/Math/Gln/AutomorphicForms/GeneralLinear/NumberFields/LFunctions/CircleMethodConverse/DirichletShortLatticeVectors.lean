import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.Steps

noncomputable section
namespace GeneralLinearForms.Arcs
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology Grand.Cusp
open MeasureTheory hiding integral
open Grand.Edge (Mat IsBruhat hat power)
open Grand.Jacquet (RealMat realMat cellTest Fits)
open scoped Classical ENNReal NNReal ComplexConjugate ContDiff Pointwise
variable {E : Type} [Field E] [NumberField E] {r : ℕ}

open RamanujanBound.Change.Constant
namespace AdelicDirichletApproximation
variable {n : ℕ}

theorem vol_cube {M : ℝ} (hM : 0 ≤ M) : volume (cube E M) = .ofReal (M ^ Module.finrank ℚ E * volume.real (cube E 1)) := by
  rw [← volume_cube hM, ofReal_measureReal isCompact_cube.measure_ne_top]

theorem vol_arc : ∃ C : ℝ, ∀ M ≥ (1 : ℝ), volume (arc M : Set (Fin n → Adele E)) ≤ .ofReal (C * M ^ (Module.finrank ℚ E * (n + 1))) := by
  obtain ⟨ρ, hρ, hd⟩ := exists_domain_subset E
  have hV := (volume_cube_pos E one_pos).le
  refine ⟨(1 + ρ) ^ Module.finrank ℚ E * volume.real (cube E 1) ^ (n + 1), fun M hM => ?_⟩
  have : Countable E := (Module.finBasis ℚ E).repr.injective.countable
  have h : (arc M : Set (Fin n → Adele E)) = ⋃ c : E, {y | c ≠ 0 ∧ algebraMap E _ c ∈ cube E M ∧ ∀ i, algebraMap E _ c * y i ∈ cube E M} := by
    ext y; simp [arc]
  have h2 : ∀ c : E, volume {y : Fin n → Adele E | c ≠ 0 ∧ algebraMap E _ c ∈ cube E M ∧ ∀ i, algebraMap E _ c * y i ∈ cube E M} ≤
      (∫⁻ x in domain E, (cube E ((1 + ρ) * M)).indicator 1 (algebraMap E _ c + x)) * volume (cube E M) ^ n := by
    intro c
    by_cases hc : c ≠ 0 ∧ algebraMap E (Adele E) c ∈ cube E M
    · have e : {y : Fin n → Adele E | c ≠ 0 ∧ algebraMap E _ c ∈ cube E M ∧ ∀ i, algebraMap E _ c * y i ∈ cube E M} =
          Set.univ.pi fun _ => (fun x => algebraMap E (Adele E) c * x + 0) ⁻¹' cube E M := by
        ext y; simp [hc.1, hc.2]
      rw [e, volume_pi_pi, (affine hc.1 0).1.measure_preimage measurableSet_cube.nullMeasurableSet,
        setLIntegral_congr_fun measurableSet_domain (g := fun _ => 1), setLIntegral_one, volume_domain]
      · simp
      · intro x hx
        refine Set.indicator_of_mem (s := cube E ((1 + ρ) * M)) (a := algebraMap E _ c + x) ⟨?_, add_mem hc.2.2 (hd hx).2⟩ (1 : Adele E → ℝ≥0∞)
        rw [map_add]
        refine (norm_add_le_of_le hc.2.1 (hd hx).1).trans ?_
        nlinarith
    · have e : {y : Fin n → Adele E | c ≠ 0 ∧ algebraMap E _ c ∈ cube E M ∧ ∀ i, algebraMap E _ c * y i ∈ cube E M} = ∅ :=
        Set.eq_empty_of_forall_notMem fun y hy => hc ⟨hy.1, hy.2.1⟩
      simp [e]
  rw [h]
  refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum h2).trans (le_of_eq ?_))
  rw [ENNReal.tsum_mul_right, Automorphic.Tate.lintegral_unfold, lintegral_indicator_one measurableSet_cube, vol_cube (M := _ * M) (by positivity),
    vol_cube (M := M) (by positivity),
    ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  simp only [mul_pow, mul_add, pow_add, pow_mul, mul_one, pow_one]
  ring

theorem minkowski (G : GA n E) {M : ℝ} (hM : 0 ≤ M) (h : detNorm G < (M ^ Module.finrank ℚ E * volume.real (cube E 1)) ^ n) :
    ∃ ξ : Fin n → E, ξ ≠ 0 ∧ ∀ i, (G.1 *ᵥ rat ξ) i ∈ cube E (M + M) := by
  have hV := (volume_cube_pos E one_pos).le
  let : MeasurableSpace (Fin n → E) := ⊤
  have : MeasurableVAdd (Fin n → E) (Fin n → Adele E) := ⟨fun _ => measurable_from_top⟩
  have hm : MeasurableSet (Set.univ.pi fun _ : Fin n => cube E M) := MeasurableSet.univ_pi fun _ => measurableSet_cube
  obtain ⟨x, y, hxy, hd⟩ := exists_pair_mem_lattice_not_disjoint_vadd (fundamental_cell (E := E) (ι := Fin n))
    (s := (fun x => G.1 *ᵥ x) ⁻¹' Set.univ.pi fun _ => cube E M)
    ((continuous_const.matrix_mulVec continuous_id).measurable hm).nullMeasurableSet (by
      rw [volume_preimage_mulVec G hm, volume_pi_pi, volume_pi_pi, volume_domain, vol_cube hM, Finset.prod_const_one, Finset.prod_const,
        Finset.card_fin, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (inv_nonneg.2 (detNorm_pos G).le),
        ENNReal.one_lt_ofReal, one_lt_inv_mul₀ (detNorm_pos G)]
      exact h)
  obtain ⟨_, ⟨a, ha, rfl⟩, b, hb, e⟩ := Set.not_disjoint_iff.1 hd
  have e' : rat y + b = rat x + a := e
  refine ⟨x - y, sub_ne_zero.2 hxy, fun i => ?_⟩
  have : rat (x - y) = b - a := by rw [map_sub]; linear_combination -e'
  rw [this, mulVec_sub]
  exact sub_mem_cube (hb i trivial) (ha i trivial)

theorem pair (h : GA n E) (y : Fin n → Adele E) {M : ℝ} (hM : 0 ≤ M)
    (H : detNorm h < (M ^ Module.finrank ℚ E * volume.real (cube E 1)) ^ (n + 1)) : ∃ (c : E) (t : Fin n → E), (c = 0 → t ≠ 0) ∧
    algebraMap E _ c ∈ cube E (M + M) ∧ ∀ i, (h.1 *ᵥ (algebraMap E (Adele E) c • y + rat t)) i ∈ cube E (M + M) := by
  let G : GA (n + 1) E := levi (h, 1) * radical fun p => y p.1
  have e : G.1 = blocks h.1 (h.1 * of fun i _ => y i) 0 1 := by
    simp only [G, Units.val_mul, coe_levi, coe_radical, blocks_mul]
    simp
    rfl
  obtain ⟨ξ, h0, hξ⟩ := minkowski G hM (by
    rw [detNorm_apply, map_mul, det_levi, det_radical, map_one, mul_one, mul_one, ← detNorm_apply]; exact H)
  refine ⟨ξ (Fin.natAdd n 0), fun i => ξ (Fin.castAdd 1 i), fun a b => h0 (funext fun i => ?_), ?_, fun i => ?_⟩
  · refine Fin.addCases (fun i => congrFun b i) (fun i => ?_) i
    rw [Subsingleton.elim i 0]; exact a
  · have := hξ (Fin.natAdd n 0)
    simp only [e, mulVec, dotProduct, Fin.sum_univ_add, blocks_apply] at this
    simpa [rat_apply] using this
  · have := hξ (Fin.castAdd 1 i)
    simp only [e, mulVec, dotProduct, Fin.sum_univ_add, blocks_apply] at this
    convert this using 1
    simp only [mulVec, dotProduct, rat_apply, Matrix.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
      Fin.sum_univ_one, of_apply, Finset.sum_mul]
    rw [add_comm]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring

end AdelicDirichletApproximation
open AdelicDirichletApproximation

theorem s_dirichlet : St_dirichlet E := by
  refine fun n hn => ⟨vol_arc, fun v Ω hΩ => ?_⟩
  set d := Module.finrank ℚ E
  have hd : d ≠ 0 := degree_ne_zero E
  have hV := volume_cube_pos E one_pos
  set V := volume.real (cube E 1)
  have hq : (1 : ℝ) < pnorm v := one_lt_pnorm' v
  obtain ⟨B, hB⟩ := hΩ.bddAbove_image (continuous_detNorm.comp continuous_inv).continuousOn
  obtain ⟨a, ha, R, hR, hZ⟩ := exists_cube (isCompact_iUnion fun i => isCompact_iUnion fun j =>
    hΩ.image (Units.continuous_val.matrix_elem i j))
  have h1 : Tendsto (fun C : ℝ => (C ^ d * V) ^ (n + 1)) atTop atTop :=
    (tendsto_pow_atTop n.succ_ne_zero).comp ((tendsto_pow_atTop hd).atTop_mul_const hV)
  obtain ⟨C, hC, hC1⟩ := ((h1.eventually_gt_atTop B).and (eventually_ge_atTop 1)).exists
  refine ⟨C + C, by linarith, ?_⟩
  have hw : 1 < (pnorm v : ℝ) ^ (((n + 1 : ℕ) : ℝ)⁻¹) := Real.one_lt_rpow hq (by positivity)
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt hw).eventually_gt_atTop ((n * (R * (C + C))) ^ d)] with k hk g hg y
  set u := ((pnorm v : ℝ) ^ (((n + 1 : ℕ) : ℝ)⁻¹)) ^ k with hu
  set w := (pnorm v : ℝ) ^ ((k * n : ℝ) / ((n + 1) * d)) with hw'
  have u0 : 0 < u := by positivity
  have w0 : 0 < w := by positivity
  have e1 : u ^ (n + 1) = (pnorm v : ℝ) ^ k := by
    rw [hu, ← pow_mul, mul_comm, pow_mul, Real.rpow_inv_natCast_pow (by positivity) n.succ_ne_zero]
  have e2 : w ^ d = u ^ n := by
    rw [hu, hw', ← pow_mul, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
    congr 1
    push_cast
    field_simp
  have e3 : inorm (primeIdele v ^ k)⁻¹ = u ^ (n + 1) := by rw [map_inv, map_pow, inorm_primeIdele, inv_pow, inv_inv, e1]
  have e4 : detNorm (deep v k : GA n E)⁻¹ = (u ^ (n + 1)) ^ n := by
    rw [deep, ← map_inv, detNorm_apply, Spectrum.centre, GeneralLinearGroup.det_scalar, map_pow, e3, Fintype.card_fin]
  obtain ⟨c, t, h0, hc, ht⟩ := pair (deep v k * g)⁻¹ y (M := C * w) (by positivity) (by
    rw [_root_.mul_inv_rev, map_mul, e4, mul_pow C, e2, mul_right_comm, mul_pow, ← pow_mul u, ← pow_mul u, mul_comm n]
    exact mul_lt_mul_of_pos_right ((hB ⟨g, hg, rfl⟩).trans_lt hC) (by positivity))
  rw [← add_mul] at hc ht
  have c0 : c ≠ 0 := by
    intro e
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (h0 e)
    rw [e, map_zero, zero_smul, zero_add] at ht
    have h2 := Volume.dot_mem_cube (fun j => hZ _ (Set.mem_iUnion₂.2 ⟨i, j, g, hg, rfl⟩)) ht
    have h3 : (fun j => algebraMap E (Adele E) a * g.1 i j) ⬝ᵥ ((deep v k * g)⁻¹.1 *ᵥ rat t) =
        (diag (Units.mk0 (a * t i) (mul_ne_zero ha hi)) * (primeIdele v ^ k)⁻¹ : Idele E).1 := by
      have : g.1 *ᵥ ((deep v k * g)⁻¹.1 *ᵥ rat t) = (primeIdele v ^ k)⁻¹.1 • rat t := by
        rw [mulVec_mulVec, ← Units.val_mul, _root_.mul_inv_rev, mul_inv_cancel_left, deep, ← map_inv, Spectrum.centre,
          GeneralLinearGroup.coe_scalar, scalar_apply]
        funext j
        rw [mulVec_diagonal]; rfl
      have := congrFun this i
      rw [Units.val_mul, diag_val, Units.val_mk0, map_mul, mul_assoc, mul_comm (algebraMap E _ (t i)), ← rat_apply]
      refine Eq.trans ?_ (congrArg (algebraMap E (Adele E) a * ·) this)
      exact smul_dotProduct (algebraMap E (Adele E) a) (g.1 i) _
    rw [h3] at h2
    have h4 := inorm_le h2 ∅
    rw [map_mul, inorm_diag, one_mul, e3, Finset.prod_empty, mul_one, ← mul_assoc R, ← mul_assoc, mul_pow, e2, pow_succ'] at h4
    exact absurd (le_of_mul_le_mul_right h4 (by positivity)) (not_le.2 hk)
  refine ⟨c⁻¹ • t, c, c0, hc, fun i => ?_⟩
  convert ht i using 1
  rw [← smul_eq_mul, ← Pi.smul_apply, ← mulVec_smul, smul_add]
  congr 3
  funext j
  simp only [Pi.smul_apply, rat_apply, smul_eq_mul, ← map_mul, mul_inv_cancel_left₀ c0]

end GeneralLinearForms.Arcs
