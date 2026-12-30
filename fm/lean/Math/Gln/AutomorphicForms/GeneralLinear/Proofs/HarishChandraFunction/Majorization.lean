import Gln.AutomorphicForms.GeneralLinear.Proofs.HarishChandraFunction.TorusBound

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal NNReal Topology Pointwise

noncomputable section
namespace GeneralLinearForms.Proofs₂.HarishChandraFunction_xi
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.GodementJacquet.MatrixIwasawaIntegration GeneralLinearForms.ReductionTheory Metric

section
variable {K : Type} [NormedField K] {n m d : ℕ}

theorem sz1 (g : GL (Fin n) K) : 1 ≤ AdaptedFunctions.sz g := le_add_of_nonneg_right (by positivity)
theorem entryBound_size₂ (g : GL (Fin n) K) : HasEntriesBoundedBy (AdaptedFunctions.sz g) g := fun a b => by
  have h1 : ‖g.val a b‖ + ‖g.inv a b‖ ≤ ∑ a, ∑ b, (‖g.val a b‖ + ‖g.inv a b‖) :=
    (Finset.single_le_sum (f := fun b => ‖g.val a b‖ + ‖g.inv a b‖) (fun _ _ => by positivity) (Finset.mem_univ b)).trans
      (Finset.single_le_sum (f := fun a => ∑ b, (‖g.val a b‖ + ‖g.inv a b‖)) (fun _ _ => by positivity) (Finset.mem_univ a))
  have := norm_nonneg (g.val a b)
  have := norm_nonneg (g.inv a b)
  unfold AdaptedFunctions.sz
  constructor <;> linarith
theorem mat_mul (x y : Matrix (Fin n) (Fin n) K) {A B : ℝ} (hx : ∀ a b, ‖x a b‖ ≤ A) (hy : ∀ a b, ‖y a b‖ ≤ B) (a b : Fin n) : ‖(x * y) a b‖ ≤ n * A * B := by
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => A * B) fun c _ => ?_).trans (by simp [mul_assoc]))
  rw [norm_mul]
  exact mul_le_mul (hx a c) (hy c b) (norm_nonneg _) ((norm_nonneg _).trans (hx a c))
theorem entryBound_mul₅ {z g : GL (Fin n) K} {A B : ℝ} (hz : HasEntriesBoundedBy A z) (hg : HasEntriesBoundedBy B g) : HasEntriesBoundedBy (n * A * B) (z * g) := fun a b =>
  ⟨mat_mul _ _ (fun a b => (hz a b).1) (fun a b => (hg a b).1) a b, by
    have := mat_mul g.inv z.inv (fun a b => (hg a b).2) (fun a b => (hz a b).2) a b
    rw [mul_right_comm] at this; exact this⟩
theorem sz_le {g : GL (Fin n) K} {C : ℝ} (h : HasEntriesBoundedBy C g) : AdaptedFunctions.sz g ≤ 1 + n * (n * (2 * C)) := by
  unfold AdaptedFunctions.sz
  refine add_le_add_right ((Finset.sum_le_sum (g := fun _ => n * (2 * C)) fun a _ => ?_).trans (by simp)) 1
  exact (Finset.sum_le_sum (g := fun _ => 2 * C) fun b _ => by linarith [(h a b).1, (h a b).2]).trans (by simp)
theorem sz_cont : Continuous (AdaptedFunctions.sz : GL (Fin n) K → ℝ) := by
  unfold AdaptedFunctions.sz
  refine continuous_const.add (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => Continuous.add ?_ ?_)
  · exact (Units.continuous_val.matrix_elem a b).norm
  · exact (Units.continuous_coe_inv.matrix_elem a b).norm

theorem diagonal_eq_scalar_mul_blockEmbedding_diagonal (hm : MatApi K (m + 1)) (t : Fin (m + 1) → Kˣ) :
    dg t = blockScalarDiagonal (m + 1) (t (Fin.last m)) * up m.le_succ (dg fun i => t i.castSucc * (t (Fin.last m))⁻¹) := by
  apply Units.ext
  ext a b
  rw [hm.dg.2.2.1, Units.val_mul, ModulusCharacterTriangular.diagonalUnit_val₉, ModulusCharacterTriangular.diagonalUnit_val₉, diagonal_mul, (hm.up m m.le_succ _).2.2.2.2, if_pos a.2, ModulusCharacterTriangular.diagonalUnit_val₉]
  by_cases h : a = b
  · subst h
    rw [diagonal_apply_eq]
    induction a using Fin.lastCases with
    | last => simp
    | cast a => simp [mul_left_comm]
  · rw [diagonal_apply_ne _ h, if_neg h]
    split_ifs with e
    · rw [diagonal_apply_ne _ fun h' => h (Fin.ext (by simpa using congrArg Fin.val h')), mul_zero]
    · simp

theorem bd_le (t : Fin (m + 1) → Kˣ) (σ Y : ℝ) (hσ : 0 ≤ σ) (h : ∀ j, max ‖(t j).val‖ ‖(t j).val‖⁻¹ ≤ Y) :
    bd d σ (fun i => t i.castSucc * (t (Fin.last m))⁻¹) ≤ dh t ^ (d : ℝ) * Y ^ (2 * m * d * σ) := by
  have e1 : dh t = ∏ i : Fin m, ‖(t i.castSucc * (t (Fin.last m))⁻¹).val‖ ^ ((m : ℝ) / 2 - i.val) := by
    have : t = (fun _ => t (Fin.last m)) * fun i => t i * (t (Fin.last m))⁻¹ := by funext i; simp
    conv_lhs => rw [this, ModulusCharacterTriangular.torusModulus_mul, dh_const_eq_one, one_mul, dh, Fin.prod_univ_castSucc]
    simp
  have Y0 : 0 < Y := lt_of_lt_of_le (BruhatCellMinorBound.npos t 0) ((le_max_left _ _).trans (h 0))
  have e2 : Y ^ (2 * m * d * σ) = ∏ _i : Fin m, (Y * Y) ^ (d * σ) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← sq, ← Real.rpow_natCast Y 2, ← Real.rpow_mul Y0.le, ← Real.rpow_natCast,
      ← Real.rpow_mul Y0.le]
    congr 1; push_cast; ring
  rw [e1, e2, ← Real.finsetProd_rpow _ _ (fun _ _ => by positivity), ← Finset.prod_mul_distrib, bd]
  refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_
  have p : 0 < ‖(t i.castSucc * (t (Fin.last m))⁻¹).val‖ := norm_pos_iff.2 (Units.ne_zero _)
  rw [← Real.rpow_mul p.le, show (d : ℝ) * ((m : ℝ) / 2 - i.val - σ) = ((m : ℝ) / 2 - i.val) * d + -(d * σ) by ring, Real.rpow_add p]
  refine mul_le_mul_of_nonneg_left (rpow_le_rpow_of_max_inv_le p ?_ (by rw [abs_neg, abs_of_nonneg (by positivity)])) (by positivity)
  have a1 := max_le_iff.1 (h i.castSucc)
  have a2 := max_le_iff.1 (h (Fin.last m))
  simp only [Units.val_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv, mul_inv, inv_inv, max_le_iff]
  exact ⟨mul_le_mul a1.1 a2.2 (by positivity) Y0.le, mul_le_mul a1.2 a2.1 (by positivity) Y0.le⟩
end

variable {K : Type} [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K] {n d : ℕ}
variable {μ : Measure K} {Kp : ∀ n, Subgroup (GL (Fin n) K)}

theorem right_inv (L : LF μ d Kp) (ν : Measure (GL (Fin n) K)) [ν.IsHaarMeasure] : ν.IsMulRightInvariant := by
  have := nuH L n
  have := nuR L n
  rw [Measure.isMulLeftInvariant_eq_smul ν (nu d μ)]
  infer_instance

theorem X_shift {D : GL (Fin n) K → ℝ} {ν} (hm : MatApi K n) (L : LF μ d Kp) (hD : IsIwasawaHalfModulus (Kp n) D) (hν : IsHaarProbabilityOn (Kp n) ν) (x g : GL (Fin n) K) :
    ∫⁻ κ, ENNReal.ofReal (D (x * κ * g) ^ (d : ℝ)) ∂ν = ENNReal.ofReal (D x ^ (d : ℝ)) * X d D ν g := by
  obtain ⟨y, t, κ', hy, hκ', rfl⟩ := dec L x
  have R := ModulusCharacterTriangular.rules hm _ (dec L) D hD
  have hf : Measurable fun x => ENNReal.ofReal (D (x * g) ^ (d : ℝ)) := (measurable_ofReal_rpow_of_isD hD).comp (measurable_mul_const g)
  rw [hD.2 y t κ' hκ' hy, X]
  conv_rhs => rw [← (hν.inv κ' hκ').1]
  rw [lintegral_map hf (measurable_const_mul κ'), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun κ => ?_
  rw [mul_assoc (y * dg t), mul_assoc (y * dg t), (R _).2.2 y t hy, Real.mul_rpow (ModulusCharacterTriangular.torusModulus_pos t).le (R _).1.le,
    ENNReal.ofReal_mul (Real.rpow_nonneg (ModulusCharacterTriangular.torusModulus_pos t).le _)]

theorem maj {m : ℕ} {D : GL (Fin (m + 1)) K → ℝ} {ν} (hm : MatApi K (m + 1)) (L : LF μ d Kp) (hD : IsIwasawaHalfModulus (Kp (m + 1)) D) (hν : IsHaarProbabilityOn (Kp (m + 1)) ν)
    (hX : ∀ g, X d D ν g ≠ ⊤) (ν' : Measure (GL (Fin (m + 1)) K)) (σ : ℝ) (Y : Type) (W : Y → GL (Fin (m + 1)) K → ℂ) (Ω : Set (GL (Fin (m + 1)) K))
    (h1 : ν'.IsHaarMeasure) (hσ : 0 ≤ σ) (hZ : ∀ y, NormInvariantUnipotentCentre (W y)) (hP : UniformTorusBound d σ W) (hΩ : IsCompact Ω) :
    ∃ C : ℝ, ∀ y g, ∫⁻ z in Ω, ‖W y (z * g)‖ₑ ∂ν' ≤ ENNReal.ofReal (C * ((X d D ν g).toReal * AdaptedFunctions.sz g ^ (2 * m * d * σ))) := by
  have := right_inv L ν'
  obtain ⟨C, hC⟩ := hP _ (L.cpt (m + 1)).1
  obtain ⟨r, r0, hr⟩ := exists_entryBound_of_isCompact Ω hΩ
  have hS : IsCompact (Ω * (Kp (m + 1) : Set _)) := hΩ.mul (L.cpt _).1
  have R := ModulusCharacterTriangular.rules hm _ (dec L) D hD
  obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn (f := fun x => D x ^ (d : ℝ)) (hD.1.rpow_const fun x => Or.inl (R x).1.ne').continuousOn
  set s := 2 * (m : ℝ) * d * σ with hs
  set a : ℝ := ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) * r) with ha
  have a0 : 0 < a := by positivity
  refine ⟨|C| * a ^ s * (|B| * (ν' (Ω * (Kp (m + 1) : Set _))).toReal), fun y g => ?_⟩
  have z0 : 0 < AdaptedFunctions.sz g := one_pos.trans_le (sz1 g)
  have p1 : ∀ z ∈ Ω, ‖W y (z * g)‖ₑ ≤ ENNReal.ofReal (|C| * a ^ s * AdaptedFunctions.sz g ^ s) * ENNReal.ofReal (D (z * g) ^ (d : ℝ)) := by
    intro z hz
    obtain ⟨u, t, κ, hu, hκ, hg, ht⟩ := L.iw _ _ _ (entryBound_mul₅ (hr z hz) (entryBound_size₂ g))
    rw [← ofReal_norm_eq_enorm, ← ENNReal.ofReal_mul (by positivity), hg, hD.2 u t κ hκ hu]
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 := (hZ y).1 u (dg t * κ) hu
    beta_reduce at e1
    rw [mul_assoc u, e1, diagonal_eq_scalar_mul_blockEmbedding_diagonal hm t, mul_assoc, (hZ y).2]
    have e2 := bd_le (d := d) t σ _ hσ ht
    rw [← mul_assoc _ (_ * r), ← ha, Real.mul_rpow a0.le z0.le] at e2
    refine (hC y _ κ hκ).trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (Finset.prod_nonneg fun _ _ => by positivity)).trans ?_)
    refine (mul_le_mul_of_nonneg_left e2 (abs_nonneg C)).trans (le_of_eq ?_)
    ring
  have hf : Measurable fun x => ENNReal.ofReal (D (x * g) ^ (d : ℝ)) := (measurable_ofReal_rpow_of_isD hD).comp (measurable_mul_const g)
  have p2 : ∫⁻ z in Ω * (Kp (m + 1) : Set _), ENNReal.ofReal (D (z * g) ^ (d : ℝ)) ∂ν' ≤
      ENNReal.ofReal |B| * X d D ν g * ν' (Ω * (Kp (m + 1) : Set _)) := by
    rw [avg hν _ _ hS.measurableSet (mul_mem_set_mul_subgroup_iff _ _) _ hf, ← setLIntegral_const]
    refine setLIntegral_mono' hS.measurableSet fun x hx => ?_
    rw [X_shift hm L hD hν]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal ((le_abs_self _).trans ((hB x hx).trans (le_abs_self B)))) _
  refine (setLIntegral_mono' hΩ.measurableSet p1).trans ?_
  rw [lintegral_const_mul _ hf]
  refine (mul_le_mul_right ((lintegral_mono_set (Set.subset_mul_left _ (Kp (m + 1)).one_mem)).trans p2) _).trans (le_of_eq ?_)
  conv_lhs => rw [← ENNReal.ofReal_toReal (hX g), ← ENNReal.ofReal_toReal (hS.measure_lt_top (μ := ν')).ne]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

end GeneralLinearForms.Proofs₂.HarishChandraFunction_xi
