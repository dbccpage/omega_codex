import Gln.ArtinConjecture.GaloisFields.Statements.LocalZetaIntegrals.GodementJacquet
import Gln.Functoriality.SmallRank.AutomorphicForms.GeneralLinearGroups.ZelevinskyTheorems
set_option autoImplicit false
open MeasureTheory Matrix Complex LocalCorrespondence ArtinGalois.AutZ SymplecticTransfer AdelicSymplecticBasics
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.GodementJacquetCases
variable {x : LocalCorrespondence.LF}

instance borelG {n : ℕ} : BorelSpace (x.G n) := ⟨rfl⟩

theorem integralGL_eq (m : ℕ) : RamanujanSelberg.KO x.v m = IntegralGLSubgroup x.v (Fin m) := by
  ext g
  rw [mem_integralGLSubgroup]
  constructor
  · rintro ⟨h, rfl⟩
    refine ⟨fun i j => (mem_int_iff _).1 (h.val i j).2, fun i j => ?_⟩
    rw [← map_inv]
    exact (mem_int_iff _).1 ((h⁻¹).val i j).2
  · rintro ⟨a, b⟩
    let A : Matrix (Fin m) (Fin m) (x.v.adicCompletionIntegers x.F) :=
      of fun i j => ⟨g.val i j, (mem_int_iff _).2 (a i j)⟩
    let B : Matrix (Fin m) (Fin m) (x.v.adicCompletionIntegers x.F) :=
      of fun i j => ⟨(g⁻¹).val i j, (mem_int_iff _).2 (b i j)⟩
    have hA : A.map (x.v.adicCompletionIntegers x.F).subtype = g.val := rfl
    have hB : B.map (x.v.adicCompletionIntegers x.F).subtype = (g⁻¹).val := rfl
    have inj : Function.Injective fun M : Matrix (Fin m) (Fin m) (x.v.adicCompletionIntegers x.F) =>
        M.map (x.v.adicCompletionIntegers x.F).subtype := Matrix.map_injective Subtype.val_injective
    refine ⟨⟨A, B, inj ?_, inj ?_⟩, Units.ext rfl⟩
    · show (A * B).map _ = (1 : Matrix _ _ _).map _
      rw [Matrix.map_mul, hA, hB, Units.mul_inv, Matrix.map_one _ (map_zero _) (map_one _)]
    · show (B * A).map _ = (1 : Matrix _ _ _).map _
      rw [Matrix.map_mul, hA, hB, Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _)]

theorem integralGL_isCompact₂ (m : ℕ) : IsCompact ((RamanujanSelberg.KO x.v m : Subgroup (x.G m)) : Set (x.G m)) := by
  rw [integralGL_eq]
  exact integralGLSubgroup_compact

theorem ev_val {n : ℕ} (W : x.G n → ℂ) (g : x.G n) : ev W g.val = W g := by
  have d : g.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero
  rw [ev, dif_pos d]; congr 1; exact Units.ext rfl

theorem norm_pi (D : Ms x) : ‖D.ϖ.val‖ = (qv x.v)⁻¹ := by
  have := norm_of_val x.v D.unif
  simpa using this

def dg1 (D : Ms x) (a : ℤ) : x.G 1 := RamanujanSelberg.blockScalarDiagonal 1 (D.ϖ ^ a)

theorem det_dg1_eq_zpow (D : Ms x) (a : ℤ) : (dg1 D a).val.det = D.ϖ.val ^ a := by
  simp [dg1, RamanujanSelberg.blockScalarDiagonal, det_fin_one]

theorem pi_pos (D : Ms x) : 0 < ‖D.ϖ.val‖ := norm_pos_iff.2 D.ϖ.ne_zero

theorem pi_lt (D : Ms x) : ‖D.ϖ.val‖ < 1 := by
  rw [norm_pi D]; exact inv_lt_one_of_one_lt₀ (one_lt_residueCard₇ x.v)

theorem mem_integralGL_one_iff {g : x.G 1} : g ∈ RamanujanSelberg.KO x.v 1 ↔ ‖g.val.det‖ = 1 := by
  rw [integralGL_eq, mem_integralGL_iff_norm_det]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨fun i j => ?_, h⟩
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    rw [det_fin_one] at h
    exact h.le

theorem continuous_det_one : Continuous fun g : x.G 1 => g.val.det :=
  Units.continuous_val.matrix_det

theorem isOpen_integralGL_one : IsOpen ((RamanujanSelberg.KO x.v 1 : Subgroup (x.G 1)) : Set (x.G 1)) := by
  have e : ((RamanujanSelberg.KO x.v 1 : Subgroup (x.G 1)) : Set (x.G 1)) = (fun g : x.G 1 => g.val.det) ⁻¹' Metric.sphere 0 1 := by
    ext g; simp [mem_integralGL_one_iff]
  rw [e]
  exact (IsUltrametricDist.isOpen_sphere (0 : x.K) one_ne_zero).preimage continuous_det_one

theorem isCompact_KO_one : IsCompact ((RamanujanSelberg.KO x.v 1 : Subgroup (x.G 1)) : Set (x.G 1)) := by
  have : CompactSpace (RamanujanSelberg.KO x.v 1) := isCompact_iff_compactSpace.1 (integralGL_isCompact₂ 1)
  exact isCompact_iff_compactSpace.2 this

theorem exists_haar_integral_eq_mul_intN (D : Ms x) (μ : Measure (x.G 1)) [μ.IsHaarMeasure] : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ h : x.G 1 → ℂ, Continuous h →
    (∃ c : ℤ → ℝ, Summable c ∧ ∀ a, ∀ k ∈ RamanujanSelberg.KO x.v 1, ‖h (dg1 D a * k)‖ ≤ c a) → ∫ g, h g ∂μ = κ * iwasawaIntegral₂ D h := by
  have : BorelSpace (RamanujanSelberg.KO x.v 1) := ⟨rfl⟩
  have : CompactSpace (RamanujanSelberg.KO x.v 1) := isCompact_iff_compactSpace.1 (integralGL_isCompact₂ 1)
  have : SecondCountableTopology (x.G 1) := by
    have : SecondCountableTopology (Fv x.F x.v) := inferInstance
    exact glSecondCountable
  have : SecondCountableTopology (RamanujanSelberg.KO x.v 1) := secondCountable_subgroup _
  have := D.haarK 1
  have oe : Topology.IsOpenEmbedding (Subtype.val : RamanujanSelberg.KO x.v 1 → x.G 1) := isOpen_integralGL_one.isOpenEmbedding_subtypeVal
  have hν : (μ.comap (Subtype.val : RamanujanSelberg.KO x.v 1 → x.G 1)).IsHaarMeasure :=
    Measure.IsHaarMeasure.comap (mH := inferInstance) μ (f := (RamanujanSelberg.KO x.v 1).subtype) oe
  obtain ⟨c, c0, hc⟩ := haar_eq_smul (D.dk 1) (μ.comap (Subtype.val : RamanujanSelberg.KO x.v 1 → x.G 1))
  have hdk : ∀ f : x.G 1 → ℂ, ∫ k, f k.1 ∂D.dk 1 = (c : ℂ) * ∫ g in (RamanujanSelberg.KO x.v 1 : Set (x.G 1)), f g ∂μ := by
    intro f
    rw [hc, integral_smul_nnreal_measure, ← oe.measurableEmbedding.integral_map, oe.measurableEmbedding.map_comap,
      Subtype.range_coe_subtype]
    exact NNReal.smul_def c _
  refine ⟨(c : ℂ)⁻¹, inv_ne_zero (by exact_mod_cast c0), fun h hh ⟨b, hb, hbd⟩ => ?_⟩
  let T : ℤ → Set (x.G 1) := fun a => ((dg1 D a)⁻¹ * ·) ⁻¹' (RamanujanSelberg.KO x.v 1 : Set (x.G 1))
  have hT : ∀ a g, g ∈ T a ↔ ‖g.val.det‖ = ‖D.ϖ.val‖ ^ a := by
    intro a g
    show (dg1 D a)⁻¹ * g ∈ RamanujanSelberg.KO x.v 1 ↔ _
    have e : ((dg1 D a)⁻¹).val.det * (dg1 D a).val.det = 1 := by rw [← det_mul, Units.inv_mul, det_one]
    rw [mem_integralGL_one_iff, Units.val_mul, det_mul, norm_mul, eq_inv_of_mul_eq_one_left e, norm_inv, det_dg1_eq_zpow, norm_zpow,
      inv_mul_eq_one₀ (zpow_pos (pi_pos D) a).ne', eq_comm]
  have hm : ∀ a, MeasurableSet (T a) := fun a => ((isOpen_integralGL_one).preimage (continuous_const_mul _)).measurableSet
  have hd : Pairwise (Function.onFun Disjoint T) := fun a a' ne => Set.disjoint_left.2 fun g g1 g2 =>
    ne (zpow_right_injective₀ (pi_pos D) (pi_lt D).ne (((hT a g).1 g1).symm.trans ((hT a' g).1 g2)))
  have hU : (⋃ a, T a) = Set.univ := Set.eq_univ_of_forall fun g => Set.mem_iUnion.2 (by
    obtain ⟨k, hk⟩ := exists_norm_zpow (v := x.v) (x := g.val.det)
      ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero
    exact ⟨-k, (hT _ g).2 (by rw [hk, norm_pi D, _root_.inv_zpow', neg_neg])⟩)
  have hpc : ∀ a, IsCompact (T a) := fun a =>
    (Homeomorph.mulLeft (dg1 D a)⁻¹).isCompact_preimage.2 isCompact_KO_one
  have hμ : ∀ a, μ.real (T a) = μ.real (RamanujanSelberg.KO x.v 1 : Set (x.G 1)) := fun a => by
    simp only [measureReal_def, T, measure_preimage_mul]
  have hb' : ∀ a, ∀ g ∈ T a, ‖h g‖ ≤ b a := fun a g hg => by
    simpa using hbd a _ hg
  have hI : ∀ a, IntegrableOn h (T a) μ := fun a => hh.continuousOn.integrableOn_compact (hpc a)
  have hint : Integrable h μ := by
    rw [← integrableOn_univ, ← hU]
    refine integrableOn_iUnion_of_summable_integral_norm hI ?_
    refine Summable.of_nonneg_of_le (fun a => integral_nonneg fun _ => norm_nonneg _) (fun a => ?_)
      (hb.mul_right (μ.real (RamanujanSelberg.KO x.v 1 : Set (x.G 1))))
    rw [← hμ a]
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    exact norm_setIntegral_le_of_norm_le_const (hpc a).measure_lt_top fun g hg => by
      rw [norm_norm]; exact hb' a g hg
  rw [← setIntegral_univ, ← hU, integral_iUnion hm hd hint.integrableOn]
  unfold iwasawaIntegral₂
  rw [← tsum_mul_left, ← (Equiv.funUnique (Fin 1) ℤ).tsum_eq]
  refine tsum_congr fun a => ?_
  have e : ∀ k : RamanujanSelberg.KO x.v 1, ev h (diagonal (fun i => (D.ϖ ^ a i).val) * k.1.val) = h (dg1 D (a 0) * k.1) := by
    intro k
    rw [← ev_val h (dg1 D (a 0) * k.1), Units.val_mul]
    congr 2
    ext i j
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    simp [dg1, RamanujanSelberg.blockScalarDiagonal]
  simp_rw [e]
  rw [hdk (fun g => h (dg1 D (a 0) * g))]
  have mp := (measurePreserving_mul_left μ (dg1 D (a 0))⁻¹).setIntegral_preimage_emb
    (Homeomorph.mulLeft (dg1 D (a 0))⁻¹).measurableEmbedding (fun g => h (dg1 D (a 0) * g))
    (RamanujanSelberg.KO x.v 1 : Set (x.G 1))
  simp only [mul_inv_cancel_left] at mp
  have cc : (c : ℂ) ≠ 0 := by exact_mod_cast c0
  simp [← mp, T, cc]

theorem summable_truncated_geometric_int {r K : ℝ} (r0 : 0 < r) (r1 : r < 1) (N : ℕ) :
    Summable fun a : ℤ => if -(N : ℤ) ≤ a then K * r ^ a else 0 := by
  refine ((show Function.Injective fun k : ℕ => (k : ℤ) - N from fun i j h => by simpa using h).summable_iff ?_).1 ?_
  · intro a ha
    rw [if_neg]
    exact fun h => ha ⟨(a + N).toNat, by simp only; omega⟩
  · refine ((summable_geometric_of_lt_one r0.le r1).mul_left (K * r ^ (-(N : ℤ)))).congr fun k => ?_
    simp only [Function.comp_apply]
    rw [if_pos (by omega), mul_assoc, ← zpow_natCast r k, ← zpow_add₀ r0.ne']
    congr 2; ring

def Nice (F : Matrix (Fin 1) (Fin 1) x.K → ℂ) : Prop :=
  Continuous F ∧ (∃ M, ∀ l, ‖F l‖ ≤ M) ∧ ∃ R, ∀ l, F l ≠ 0 → ‖l.det‖ ≤ R

theorem exists_zetaIntegral_eq_mul_intN (D : Ms x) (μ : Measure (x.G 1)) [μ.IsHaarMeasure] : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ (χ : x.Kˣ →* ℂˣ),
    Continuous χ → ∀ (F : Matrix (Fin 1) (Fin 1) x.K → ℂ), Nice F → ∃ c : ℝ, ∀ s : ℂ, c < s.re →
      ∫ g, F g.val * (χ (GeneralLinearGroup.det g) : ℂ) * (‖g.val.det‖ : ℂ) ^ s ∂μ =
        κ * iwasawaIntegral₂ D fun g : x.G 1 => F g.val * (χ (GeneralLinearGroup.det g) : ℂ) * (‖g.val.det‖ : ℂ) ^ s := by
  obtain ⟨κ, κ0, hκ⟩ := exists_haar_integral_eq_mul_intN D μ
  refine ⟨κ, κ0, fun χ hχ F ⟨hF, ⟨M, hM⟩, R, hR⟩ => ?_⟩
  have hc : Continuous fun g : x.G 1 => (χ (GeneralLinearGroup.det g) : ℂ) :=
    Units.continuous_val.comp (hχ.comp GeneralLinearGroup.continuous_det)
  obtain ⟨C, hC⟩ := isCompact_KO_one.exists_bound_of_continuousOn hc.continuousOn
  have hp0 := pi_pos D
  have hp1 := pi_lt D
  set ρ := ‖D.ϖ.val‖ with hρ
  set t := ‖(χ D.ϖ : ℂ)‖ with ht
  have t0 : 0 < t := norm_pos_iff.2 (Units.ne_zero _)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (inv_pos.2 t0) hp1
  refine ⟨N, fun s hs => hκ _ ?_ ?_⟩
  · refine ((hF.comp Units.continuous_val).mul hc).mul
      (Continuous.cpow (continuous_ofReal.comp continuous_det_one.norm) continuous_const fun g => ?_)
    exact ofReal_mem_slitPlane.2 (norm_pos_iff.2 ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero)
  · obtain ⟨N', hN'⟩ := pow_unbounded_of_one_lt R (show 1 < ρ⁻¹ from one_lt_inv₀ hp0 |>.2 hp1)
    set r := t * ρ ^ s.re with hr
    have r0 : 0 < r := mul_pos t0 (Real.rpow_pos_of_pos hp0 _)
    have r1 : r < 1 := by
      have h1 : ρ ^ s.re ≤ ρ ^ N := by
        rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_ge hp0 hp1.le hs.le
      calc r ≤ t * ρ ^ N := mul_le_mul_of_nonneg_left h1 t0.le
        _ < t * t⁻¹ := mul_lt_mul_of_pos_left hN t0
        _ = 1 := mul_inv_cancel₀ t0.ne'
    refine ⟨_, summable_truncated_geometric_int (K := M * C) r0 r1 N', fun a k hk => ?_⟩
    have hd : ‖(dg1 D a * k).val.det‖ = ρ ^ a := by
      rw [Units.val_mul, det_mul, norm_mul, mem_integralGL_one_iff.1 hk, mul_one, det_dg1_eq_zpow, norm_zpow]
    split_ifs with ha
    · have hdet : GeneralLinearGroup.det (dg1 D a) = D.ϖ ^ a := Units.ext (by simpa using det_dg1_eq_zpow D a)
      rw [norm_mul, norm_mul, hd, map_mul, hdet, map_mul, map_zpow, Units.val_mul, Units.val_mul, norm_mul,
        Units.val_zpow_eq_zpow_val, norm_zpow, ← ht, norm_cpow_eq_rpow_re_of_pos (zpow_pos hp0 a),
        ← Real.rpow_intCast ρ a, ← Real.rpow_mul hp0.le, mul_comm (a : ℝ) s.re, Real.rpow_mul hp0.le,
        Real.rpow_intCast]
      have e : r ^ a = t ^ a * (ρ ^ s.re) ^ a := mul_zpow _ _ _
      rw [e]
      calc _ ≤ M * (t ^ a * C) * (ρ ^ s.re) ^ a := by
            gcongr
            · exact (norm_nonneg _).trans (hM 0)
            · exact hM _
            · exact hC k hk
        _ = _ := by ring
    · have h0 : F (dg1 D a * k).val = 0 := by
        by_contra hne
        refine absurd (hR _ hne) (not_le.2 (hN'.trans_le ?_))
        rw [hd, ← zpow_natCast, _root_.inv_zpow']
        exact (zpow_le_zpow_iff_right_of_lt_one₀ hp0 hp1).2 (by omega)
      rw [norm_mul, norm_mul, h0]; simp

end ArtinGaloisProofs.GodementJacquetCases
